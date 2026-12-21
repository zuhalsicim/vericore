// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Side-by-side Naive-vs-VeriCore demonstrations for systems domains
//! (`crypto`, `gpu-alloc`, `virtio`, `storage`, `automata`).

use vericore_automata::{
    audit_elementary_ring_landauer, audit_margolus_4x4_landauer, canonicalize_grid_prog,
    gas_coarse_entropy, D4Op, GridStep, HppGas, MargolusRule, DEFAULT_TEMPERATURE_K, RULE_30,
};
use vericore_crypto::{barrett_reduce, barrett_reduce_checked, ct_is_all_zero_slice};
use vericore_gpu_alloc::{checked_align_up, is_on_same_page, ResourceKind, SubAllocator};
use vericore_storage::{
    batch_commit_unchecked, clear_all_dirty, commit_batch_safe, replay_saga_node, stage_entry,
    EventKind, JournalState, RejectionReason, WritebackEntry, WritebackOp, WritebackStatus,
};
use vericore_virtio::{
    walk_descriptor_chain, ChainError, CheckedMmioRegion, DescFlags, Descriptor, DmaRegion,
};

use super::DemoRecord;

pub(super) fn demo_crypto() -> DemoRecord {
    let mut secret_nonzero = [0u8; 32];
    secret_nonzero[0] = 0x80;
    let secret_zeros = [0u8; 32];

    // Naive early-return secret comparison leaks prefix length via step count
    let mut naive_steps_nonzero = 0usize;
    let mut naive_zero_a = true;
    for &b in &secret_nonzero {
        naive_steps_nonzero += 1;
        if b != 0 {
            naive_zero_a = false;
            break;
        }
    }
    let mut naive_steps_zeros = 0usize;
    for &b in &secret_zeros {
        naive_steps_zeros += 1;
        if b != 0 {
            break;
        }
    }
    assert!(!naive_zero_a && naive_steps_nonzero == 1 && naive_steps_zeros == 32);

    // Naive i16 multiplication at x = 29,000 overflows i16, and checked q * 3329 at x = 32,000 overflows i16
    let x_29k: i16 = 29_000;
    let naive_i16_mul = x_29k.checked_mul(20_159);
    assert!(naive_i16_mul.is_none());
    let checked_32k = barrett_reduce_checked(32_000);
    assert!(checked_32k.is_none());

    // VeriCore constant-time slice check and wrapping Barrett reduction across all 65,536 i16
    let ct_nonzero = ct_is_all_zero_slice(&secret_nonzero);
    let ct_zeros = ct_is_all_zero_slice(&secret_zeros);
    let r_29k = barrett_reduce(x_29k);
    let r_32k = barrett_reduce(32_000);
    assert_eq!((ct_nonzero, ct_zeros), (0, 1));
    assert_eq!(
        i32::from(r_29k).rem_euclid(3329),
        i32::from(x_29k).rem_euclid(3329)
    );
    assert_eq!(
        i32::from(r_32k).rem_euclid(3329),
        32_000i32.rem_euclid(3329)
    );

    DemoRecord {
        domain_id: "crypto",
        rule_id: "VC101",
        rust_module: "vericore::crypto",
        scenario: "32-byte secret zero check ([0x80, 0, ..] vs [0; 32]) and ML-KEM (q = 3329) i16 Barrett reduction at x = 29000 and 32000".into(),
        naive_behavior: format!(
            "Early-return stops at byte {naive_steps_nonzero}/32 vs {naive_steps_zeros}/32 (timing leak); i16 mul at 29000 = {naive_i16_mul:?} and checked Barrett at 32000 = {checked_32k:?} (overflow)"
        ),
        verified_guard: format!(
            "ct_is_all_zero_slice folds all 32/32 bytes -> ({ct_nonzero}, {ct_zeros}); barrett_reduce(29000) = {r_29k}, barrett_reduce(32000) = {r_32k} (valid across all 65,536 i16)"
        ),
        guarded: true,
    }
}

pub(super) fn demo_gpu_alloc() -> DemoRecord {
    let arena_bytes = 65_536u64;
    let granularity = 4096u64;

    // Naive 256-byte alignment places Linear buffer [0..100) and Optimal image [256..384) on page 0
    let naive_lin_off = 0u64;
    let naive_opt_off = checked_align_up(100, 256).expect("align 256");
    let naive_same_page =
        is_on_same_page(naive_lin_off, 100, naive_opt_off, granularity).expect("page check");
    assert_eq!(naive_opt_off, 256);
    assert!(naive_same_page);

    // VeriCore SubAllocator separates conflicting tiling kinds across 4096-byte pages and coalesces on drain
    let mut sub = SubAllocator::new(arena_bytes, granularity).expect("valid arena");
    let lin = sub
        .alloc(100, 16, ResourceKind::Linear)
        .expect("linear alloc");
    let opt = sub
        .alloc(128, 256, ResourceKind::Optimal)
        .expect("optimal alloc");
    let guarded_same_page =
        is_on_same_page(lin.offset, lin.size, opt.offset, granularity).expect("page check");
    assert_eq!(
        (lin.offset, opt.offset, guarded_same_page),
        (0, 4096, false)
    );

    sub.free(lin.handle).expect("free linear");
    sub.free(opt.handle).expect("free optimal");
    assert_eq!(sub.free_block_count(), 1);
    assert_eq!(sub.free_bytes(), arena_bytes);

    DemoRecord {
        domain_id: "gpu-alloc",
        rule_id: "VC102",
        rust_module: "vericore::gpu_alloc",
        scenario: "100 B Linear buffer + 128 B Optimal image (256 B align) in a 64 KiB arena with 4096 B Vulkan bufferImageGranularity".into(),
        naive_behavior: format!(
            "256 B alignment places Linear@{naive_lin_off} and Optimal@{naive_opt_off} on Vulkan page 0 (same_page = {naive_same_page}, aliasing hazard)"
        ),
        verified_guard: format!(
            "SubAllocator places Linear@{} (page 0) and Optimal@{} (page 1, same_page = {guarded_same_page}), then coalesces to {} free block ({} B) on drain",
            lin.offset,
            opt.offset,
            sub.free_block_count(),
            sub.free_bytes()
        ),
        guarded: true,
    }
}

pub(super) fn demo_virtio() -> DemoRecord {
    let region_base = 0x10_0000u64;
    let region_size = 4096u64;
    let region_end = region_base + region_size;
    let attack_addr = u64::MAX - 15;
    let attack_len = 64u32;

    // Naive wrapping addition `addr + len <= region_end` wraps around u64::MAX to 48 <= 0x101000
    let naive_wrapped_end = attack_addr.wrapping_add(u64::from(attack_len));
    let naive_dma_ok = naive_wrapped_end <= region_end;
    assert!(naive_dma_ok);

    // Cyclic 2-descriptor loop inside a 4-slot virtqueue: 0 -> 1 -> 0
    let idle_desc = Descriptor {
        addr: region_base,
        len: 64,
        flags: DescFlags::from_raw(0),
        next: 0,
    };
    let cyclic_ring = [
        Descriptor {
            addr: region_base,
            len: 64,
            flags: DescFlags::from_raw(1),
            next: 1,
        },
        Descriptor {
            addr: region_base + 64,
            len: 64,
            flags: DescFlags::from_raw(1),
            next: 0,
        },
        idle_desc,
        idle_desc,
    ];
    let mut naive_hops = 0usize;
    let mut cur = 0usize;
    while naive_hops < 32 {
        naive_hops += 1;
        cur = usize::from(cyclic_ring[cur].next);
    }
    assert_eq!(naive_hops, 32);

    // VeriCore overflow-safe DMA/MMIO containment and fuel-bounded cycle detector
    let region = DmaRegion::new(region_base, 0x80_0000, region_size, false).expect("dma");
    let mmio = CheckedMmioRegion::new(0x1000, 256, false).expect("mmio");
    let guarded_dma_ok = region.contains_slice(attack_addr, attack_len);
    let guarded_mmio_ok = mmio.contains_access(u64::MAX - 3, 8, false);
    let guarded_walk = walk_descriptor_chain(&cyclic_ring, 0);
    assert!(!guarded_dma_ok && !guarded_mmio_ok);
    assert_eq!(guarded_walk, Err(ChainError::CycleDetected));

    DemoRecord {
        domain_id: "virtio",
        rule_id: "VC103",
        rust_module: "vericore::virtio",
        scenario: "Guest DMA/MMIO request near u64::MAX (addr = u64::MAX - 15, len = 64) and cyclic descriptor ring (0 -> 1 -> 0)".into(),
        naive_behavior: format!(
            "Wrapping addr + len = {naive_wrapped_end} <= 0x{region_end:x} accepts OOB DMA/MMIO (accept = {naive_dma_ok}); unguarded walker spins {naive_hops}+ hops"
        ),
        verified_guard: format!(
            "DmaRegion::contains_slice = {guarded_dma_ok}, CheckedMmioRegion::contains_access = {guarded_mmio_ok}; walk_descriptor_chain = {guarded_walk:?}"
        ),
        guarded: true,
    }
}

pub(super) fn demo_storage() -> DemoRecord {
    let raw_e1 = WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10);
    let raw_e2 = WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11);

    // Naive validate-all + commit_unchecked + clear_all_dirty clobbers version and loses rejected dirty bit
    let mut naive_st = JournalState::new();
    naive_st.set_committed_version(0, 1);
    let n1 = stage_entry(&mut naive_st, raw_e1.clone());
    let n2 = stage_entry(&mut naive_st, raw_e2.clone());
    let naive_out = batch_commit_unchecked(&mut naive_st, &[n1, n2]);
    clear_all_dirty(&mut naive_st, &[10, 11]);
    assert_eq!(naive_st.committed_version(0), 3);
    assert!(!naive_st.is_dirty(11));
    assert!(naive_out
        .iter()
        .all(|e| e.status == WritebackStatus::Committed));

    // VeriCore 3-phase commit_batch_safe + Steno monotonic saga unwinding
    let mut safe_st = JournalState::new();
    safe_st.set_committed_version(0, 1);
    let s1 = stage_entry(&mut safe_st, raw_e1);
    let s2 = stage_entry(&mut safe_st, raw_e2);
    let safe_out = commit_batch_safe(&mut safe_st, &[s1, s2]);
    assert_eq!(safe_out[0].entry.status, WritebackStatus::Committed);
    assert_eq!(
        safe_out[1].entry.reason,
        Some(RejectionReason::DestructiveOp)
    );
    assert!(!safe_st.is_dirty(10) && safe_st.is_dirty(11));

    let saga = replay_saga_node(&[
        EventKind::Started,
        EventKind::Succeeded,
        EventKind::UndoStarted,
        EventKind::UndoFailed,
    ])
    .expect("valid steno trace");
    assert!(saga.1);

    DemoRecord {
        domain_id: "storage",
        rule_id: "VC105",
        rust_module: "vericore::storage",
        scenario: "Two concurrent SetWithVersion(v=1) writes on key 0 (pages 10, 11) and Steno saga UndoFailed crash log".into(),
        naive_behavior: format!(
            "batch_commit_unchecked commits both stale writes (version 1 -> {}) and clear_all_dirty sets page 11 dirty = {} (write lost)",
            naive_st.committed_version(0),
            naive_st.is_dirty(11)
        ),
        verified_guard: format!(
            "commit_batch_safe commits page 10 (v=2, dirty={}), rejects stale page 11 ({:?}, dirty={}); Steno replay_saga_node -> ({:?}, unwinding={})",
            safe_st.is_dirty(10),
            safe_out[1].entry.reason.unwrap(),
            safe_st.is_dirty(11),
            saga.0,
            saga.1
        ),
        guarded: true,
    }
}

pub(super) fn demo_automata() -> DemoRecord {
    // Irreversible 10-cell Rule 30 Landauer collision audit vs reversible 2D HPP lattice gas
    let irr = audit_elementary_ring_landauer(RULE_30, 10, DEFAULT_TEMPERATURE_K);
    let rev_hpp = audit_margolus_4x4_landauer(MargolusRule::HppGas, DEFAULT_TEMPERATURE_K);
    assert!(!irr.is_bijective && irr.in_degree_collisions > 0);
    assert!(rev_hpp.is_bijective && rev_hpp.bits_erased_per_step == 0.0);

    // Evolve 32x32 2D HPP droplet forward 40 steps (entropy rises) and backward 40 steps (0 bit errors)
    let init_gas = HppGas::chamber_expansion(32, 32, 0x9988);
    let s_init = gas_coarse_entropy(&init_gas, 8, 8).shannon_bits_per_macrocell;
    let mut gas = init_gas.clone();
    gas.evolve_forward(40);
    let s_mid = gas_coarse_entropy(&gas, 8, 8).shannon_bits_per_macrocell;
    let mid_diff = gas.hamming_distance(&init_gas);
    assert!(s_mid > s_init && mid_diff > 100);

    for _ in 0..40 {
        gas.step_backward();
    }
    let bit_errors = gas.hamming_distance(&init_gas);
    assert_eq!(bit_errors, 0);

    // D4 algebraic canonicalization collapses [Rot90 x 4] to Id (0 MDL cost)
    let canon = canonicalize_grid_prog(&[GridStep::Spatial(D4Op::Rot90); 4]);
    assert_eq!((canon.spatial, canon.mdl_cost()), (D4Op::Id, 0));

    DemoRecord {
        domain_id: "automata",
        rule_id: "VC107",
        rust_module: "vericore::automata",
        scenario: "32x32 2D HPP lattice-gas time reversal (40 steps), 300 K Landauer bit-erasure audit, and D4 2D grid canonicalization".into(),
        naive_behavior: format!(
            "Irreversible 10-cell Rule 30 has {} state collisions ({:.3} bits erased/step, >= {:.2e} J/step Landauer heat); unpruned grid search keeps 4-step Rot90^4",
            irr.in_degree_collisions, irr.bits_erased_per_step, irr.landauer_min_joules_per_step
        ),
        verified_guard: format!(
            "HPP entropy rises {s_init:.2} -> {s_mid:.2} bits ({mid_diff} cells moved), step_backward x40 recovers {bit_errors} bit errors; canonicalize_grid_prog collapses Rot90^4 -> {:?}",
            canon.spatial
        ),
        guarded: true,
    }
}

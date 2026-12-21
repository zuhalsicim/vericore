// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Runnable end-to-end tour of all 10 verified engines through the `vericore` crate.
//!
//! Run with: `cargo run -p vericore --example quickstart`

use vericore::automata::{gas_coarse_entropy, HppGas};
use vericore::circuit::{cancel_self_inverse_pass, circuits_truth_table_equivalent, Gate};
use vericore::cps::{
    check_whitney_jamming_margin, parse_gram_matrix, verify_psd_ldlt, LdltOutcome, QRat,
};
use vericore::crypto::{barrett_reduce, ct_is_all_zero_slice};
use vericore::gpu_alloc::{ResourceKind, SubAllocator};
use vericore::ifc::{
    standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
    DeniedReason, Event, HumanResponse, MonitorState, ToolCall, Verdict,
};
use vericore::prob::{frechet_conjunction, ProbInterval, Rational};
use vericore::sql::{
    check_not_in_to_not_exists_soundness, enforce_rls_conjunction, sql_not_in, TenantRow, Val3,
};
use vericore::storage::{
    commit_batch_safe, replay_saga_node, stage_entry, EventKind, JournalState, WritebackEntry,
    WritebackOp, WritebackStatus,
};
use vericore::virtio::{
    walk_descriptor_chain, ChainError, CheckedMmioRegion, DescFlags, Descriptor, DmaRegion,
};

fn main() {
    // 1. Constant-time cryptography and ML-KEM (q = 3329) modular reduction
    assert_eq!(ct_is_all_zero_slice(&[0u8; 32]), 1);
    let reduced = barrett_reduce(32_000);
    assert!((-1664..=1664).contains(&reduced));
    println!(
        "1.  crypto    : ct_is_all_zero_slice([0; 32]) = 1, barrett_reduce(32000) = {reduced}"
    );

    // 2. Vulkan GPU sub-allocator with bufferImageGranularity page separation
    let mut gpu = SubAllocator::new(65_536, 4096).expect("valid arena");
    let buf = gpu.alloc(100, 16, ResourceKind::Linear).expect("linear");
    let img = gpu.alloc(128, 64, ResourceKind::Optimal).expect("optimal");
    assert_eq!((buf.offset, img.offset), (0, 4096));
    gpu.free(buf.handle).expect("free linear");
    gpu.free(img.handle).expect("free optimal");
    assert_eq!(gpu.free_block_count(), 1);
    println!("2.  gpu-alloc : Linear@0, Optimal@4096, drained back to 1 free block");

    // 3. Split-virtqueue descriptor cycle guard, DMA bounds, and MMIO subtraction check
    let dma = DmaRegion::new(0x10_0000, 0x80_0000, 4096, false).expect("dma region");
    let mmio = CheckedMmioRegion::new(0x1000, 256, false).expect("mmio region");
    assert!(!dma.contains_slice(u64::MAX - 15, 64));
    assert!(!mmio.contains_access(u64::MAX - 3, 8, false));
    let loop_ring = [Descriptor {
        addr: 0x10_0000,
        len: 64,
        flags: DescFlags::from_raw(1),
        next: 0,
    }; 4];
    assert_eq!(
        walk_descriptor_chain(&loop_ring, 0),
        Err(ChainError::CycleDetected)
    );
    println!(
        "3.  virtio    : u64::MAX DMA/MMIO wraparound blocked, cyclic descriptor ring rejected"
    );

    // 4. Exact i128 rational Frechet-Boole probability interval bounds
    let p_a = ProbInterval::new(Rational::parse("0.85").unwrap(), Rational::ONE).unwrap();
    let p_b = ProbInterval::new(Rational::parse("0.85").unwrap(), Rational::ONE).unwrap();
    let joint = frechet_conjunction(p_a, p_b).unwrap();
    assert_eq!(joint.lo(), Rational::parse("0.70").unwrap());
    println!("4.  prob      : P(A), P(B) in [17/20, 1] => exact P(A and B) in {joint}");

    // 5. ClawVM 3-phase transactional writeback and Steno saga unwinding
    let mut journal = JournalState::new();
    journal.set_committed_version(0, 1);
    let e1 = stage_entry(
        &mut journal,
        WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10),
    );
    let e2 = stage_entry(
        &mut journal,
        WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11),
    );
    let obs = commit_batch_safe(&mut journal, &[e1, e2]);
    assert_eq!(obs[0].entry.status, WritebackStatus::Committed);
    assert!(journal.is_dirty(11));
    let saga = replay_saga_node(&[
        EventKind::Started,
        EventKind::Succeeded,
        EventKind::UndoStarted,
        EventKind::UndoFailed,
    ]);
    assert_eq!(saga.map(|(_, unwinding)| unwinding), Some(true));
    println!(
        "5.  storage   : rejected page 11 kept dirty, Steno UndoFailed keeps unwinding = true"
    );

    // 6. SQL three-valued logic rewrite gate and PostgreSQL RLS tenant isolation
    assert!(!check_not_in_to_not_exists_soundness(false, true));
    assert_eq!(sql_not_in(Some(1), &[Some(2), None]), Val3::Unknown);
    let rows = [
        TenantRow {
            row_id: 1,
            tenant_id: 7,
            payload: 10,
        },
        TenantRow {
            row_id: 2,
            tenant_id: 8,
            payload: 20,
        },
    ];
    let kept = enforce_rls_conjunction(7, &rows, |_| Val3::True);
    assert_eq!(kept.len(), 1);
    println!(
        "6.  sql       : nullable NOT IN rewrite blocked, RLS kept {}/2 tenant rows under OR 1=1",
        kept.len()
    );

    // 7. Time-reversible 2D HPP Margolus lattice gas
    let init_gas = HppGas::chamber_expansion(32, 32, 0x2026);
    let s0 = gas_coarse_entropy(&init_gas, 8, 8).shannon_bits_per_macrocell;
    let mut gas = init_gas.clone();
    gas.evolve_forward(40);
    let s40 = gas_coarse_entropy(&gas, 8, 8).shannon_bits_per_macrocell;
    gas.evolve_backward(40);
    assert_eq!(gas.hamming_distance(&init_gas), 0);
    println!(
        "7.  automata  : HPP entropy {s0:.1} -> {s40:.1} bits, 40-step time reversal error = 0 bits"
    );

    // 8. Pre-unroll 3-qubit Toffoli self-inverse cancellation
    let raw = [Gate::Ccx(0, 1, 2), Gate::Ccx(1, 0, 2)];
    let opt = cancel_self_inverse_pass(&raw);
    assert!(opt.is_empty() && circuits_truth_table_equivalent(&raw, &opt, 8));
    println!("8.  circuit   : [CCX(0,1,2), CCX(1,0,2)] cancelled to 0 gates before 3q unrolling");

    // 9. Multi-agent MCP information-flow control and archive symlink hardening
    let policy = standard_mcp_policy();
    let mut mon = MonitorState::init(0, ConfLabel::Secret, false, CapSet::of_cap(Cap::OpenIssue));
    let leak = Event::ToolCall {
        session_id: 0,
        call: ToolCall::new("github", "open_issue", "public/leak"),
    };
    assert_eq!(
        mon.step(&policy, &leak, HumanResponse::Approve),
        Verdict::Denied(DeniedReason::LatticeViolation)
    );
    assert_eq!(
        validate_archive_entry_path("sub/link", Some("../../etc/passwd")),
        Err(ArchivePathError::SymlinkTargetEscapesRoot)
    );
    println!(
        "9.  ifc       : Secret -> Public MCP exfiltration and escaping archive symlink blocked"
    );

    // 10. Exact rational LDLT SOS certificate check and Whitney peg-jamming margin
    let false_psd = parse_gram_matrix("1, 1; 1, 999999/1000000").expect("gram");
    assert!(matches!(
        verify_psd_ldlt(&false_psd).expect("ldlt"),
        LdltOutcome::Refuted { .. }
    ));
    let jam = check_whitney_jamming_margin(
        QRat::parse("1/5").unwrap(),
        QRat::from_int(10),
        QRat::from_int(5),
        QRat::from_int(2),
        QRat::from_int(6),
    )
    .expect("whitney");
    assert!(jam.no_jamming);
    println!(
        "10. cps       : -1e-6 float false-PSD Gram matrix refuted in Q, Whitney margin = {}",
        jam.margin
    );
}

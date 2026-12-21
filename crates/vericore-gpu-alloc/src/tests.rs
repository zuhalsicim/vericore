// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

use super::*;

#[test]
fn granularity_separates_linear_and_optimal_and_coalesces_on_drain() {
    let mut sub = SubAllocator::new(65_536, 4096).expect("init");

    let buf = sub.alloc(100, 16, ResourceKind::Linear).expect("linear");
    assert_eq!(buf.offset, 0);

    let img = sub
        .alloc(128, 64, ResourceKind::Optimal)
        .expect("optimal on next page");
    assert_eq!(img.offset, 4096);

    let img2 = sub
        .alloc(128, 64, ResourceKind::Optimal)
        .expect("same-kind shares page");
    assert_eq!(img2.offset, 4096 + 128);

    let buf_hole = sub
        .alloc(64, 16, ResourceKind::Linear)
        .expect("reuses page 0 hole");
    assert_eq!(buf_hole.offset, 112);

    let buf2 = sub
        .alloc(4096, 16, ResourceKind::Linear)
        .expect("skips page 1");
    assert_eq!(buf2.offset, 8192);

    assert_eq!(sub.verify_invariants(), Ok(()));

    for h in [
        img.handle,
        buf2.handle,
        buf.handle,
        buf_hole.handle,
        img2.handle,
    ] {
        sub.free(h).expect("free");
        assert_eq!(sub.verify_invariants(), Ok(()));
    }

    assert_eq!(
        sub.free_blocks(),
        &[FreeBlock {
            offset: 0,
            size: 65_536
        }]
    );
}

#[test]
fn successor_granularity_conflict_skips_conflicting_hole() {
    let mut sub = SubAllocator::new(32_768, 4096).expect("init");
    let a = sub.alloc(256, 256, ResourceKind::Optimal).expect("opt a");
    let b = sub.alloc(256, 256, ResourceKind::Optimal).expect("opt b");
    assert_eq!(a.offset, 0);
    assert_eq!(b.offset, 256);

    sub.free(a.handle).expect("free a");
    assert_eq!(sub.verify_invariants(), Ok(()));

    let lin = sub
        .alloc(128, 64, ResourceKind::Linear)
        .expect("linear skips page 0 hole");
    assert_eq!(lin.offset, 4096);
    assert_eq!(sub.verify_invariants(), Ok(()));
}

#[test]
fn every_step_full_invariant_audit_across_800_ops() {
    let mut sub = SubAllocator::new(1024 * 1024, 4096).expect("init");
    let mut rng = DeterministicRng::new(0x517C_C1B7);
    let mut handles = Vec::new();

    for step in 0..800usize {
        if handles.is_empty() || (rng.gen_range(100) < 60 && handles.len() < 96) {
            let align = 1u64 << rng.gen_range(14);
            let size = 1 + rng.gen_range(16_384);
            let kind = if step.is_multiple_of(2) {
                ResourceKind::Linear
            } else {
                ResourceKind::Optimal
            };
            if let Ok(a) = sub.alloc(size, align, kind) {
                handles.push(a.handle);
            }
        } else {
            let idx = (rng.next_u64() as usize) % handles.len();
            let h = handles.swap_remove(idx);
            sub.free(h).expect("free");
        }
        assert_eq!(sub.verify_invariants(), Ok(()));
    }

    while let Some(h) = handles.pop() {
        sub.free(h).expect("drain free");
        assert_eq!(sub.verify_invariants(), Ok(()));
    }
    assert_eq!(sub.free_block_count(), 1);
}

#[test]
fn stress_campaign_5000_ops_preserves_all_invariants_and_full_drain() {
    let summary = run_stress_campaign(4 * 1024 * 1024, 4096, 5_000, 0x2026_1219);
    assert_eq!(summary.total_ops, 5_000);
    assert!(summary.alloc_successes > 1_000);
    assert_eq!(summary.final_free_blocks, 1);
    assert_eq!(summary.final_free_bytes, 4 * 1024 * 1024);
}

#[test]
fn align_up_overflow_zero_size_and_three_way_neighbor_coalescing() {
    assert_eq!(checked_align_up(0, 0), Err(AllocError::InvalidAlignment));
    assert_eq!(checked_align_up(8, 3), Err(AllocError::InvalidAlignment));
    assert_eq!(checked_align_up(u64::MAX - 31, 32), Ok(u64::MAX - 31));
    assert_eq!(
        checked_align_up(u64::MAX - 30, 32),
        Err(AllocError::ArithmeticOverflow)
    );
    assert_eq!(
        checked_align_up(u64::MAX, 2),
        Err(AllocError::ArithmeticOverflow)
    );

    assert_eq!(is_on_same_page(0, 0, 0, 4096), Err(AllocError::ZeroSize));
    assert_eq!(
        is_on_same_page(u64::MAX - 3, 8, u64::MAX, 4096),
        Err(AllocError::ArithmeticOverflow)
    );

    let mut sub = SubAllocator::new(4096, 1024).expect("init");
    assert_eq!(
        sub.alloc(0, 16, ResourceKind::Linear),
        Err(AllocError::ZeroSize)
    );

    // Allocate 4 contiguous 1024-byte blocks [0, 1024, 2048, 3072] leaving 0 free blocks.
    let b0 = sub.alloc(1024, 16, ResourceKind::Linear).expect("b0");
    let b1 = sub.alloc(1024, 16, ResourceKind::Linear).expect("b1");
    let b2 = sub.alloc(1024, 16, ResourceKind::Linear).expect("b2");
    let b3 = sub.alloc(1024, 16, ResourceKind::Linear).expect("b3");
    assert_eq!(sub.free_block_count(), 0);

    // 1. Isolated free (no touching free neighbors) + right-neighbor coalesce:
    //    free b2 [2048..3072), then free b1 [1024..2048) -> merges with right neighbor b2 into [1024..3072).
    sub.free(b2.handle).expect("free b2");
    assert_eq!(
        sub.free_blocks(),
        &[FreeBlock {
            offset: 2048,
            size: 1024
        }]
    );
    sub.free(b1.handle).expect("free b1 coalesces right");
    assert_eq!(
        sub.free_blocks(),
        &[FreeBlock {
            offset: 1024,
            size: 2048
        }]
    );
    assert_eq!(sub.verify_invariants(), Ok(()));

    // 2. Left-neighbor coalesce: free b3 [3072..4096) -> merges with left neighbor [1024..3072) into [1024..4096).
    sub.free(b3.handle).expect("free b3 coalesces left");
    assert_eq!(
        sub.free_blocks(),
        &[FreeBlock {
            offset: 1024,
            size: 3072
        }]
    );
    assert_eq!(sub.verify_invariants(), Ok(()));

    // 3. Simultaneous both-neighbor coalesce: re-split into [0..1024) free, [1024..2048) live, [2048..4096) free.
    let mid = sub.alloc(1024, 16, ResourceKind::Linear).expect("mid");
    assert_eq!(mid.offset, 1024);
    sub.free(b0.handle).expect("free b0");
    assert_eq!(
        sub.free_blocks(),
        &[
            FreeBlock {
                offset: 0,
                size: 1024
            },
            FreeBlock {
                offset: 2048,
                size: 2048
            }
        ]
    );
    sub.free(mid.handle)
        .expect("free mid coalesces both left and right");
    assert_eq!(
        sub.free_blocks(),
        &[FreeBlock {
            offset: 0,
            size: 4096
        }]
    );
    assert_eq!(sub.verify_invariants(), Ok(()));
}

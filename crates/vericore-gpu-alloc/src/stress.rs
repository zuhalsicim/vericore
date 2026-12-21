// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Deterministic randomized and adversarial sub-allocator stress campaign.

use std::num::NonZeroU64;

use crate::allocator::{AllocError, FreeBlock, ResourceKind, SubAllocator};

/// Deterministic `xorshift64*` PRNG for reproducible sub-allocator stress campaigns.
#[derive(Debug, Clone)]
pub struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        let init = if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        };
        Self { state: init }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn gen_range(&mut self, upper_exclusive: u64) -> u64 {
        self.next_u64() % upper_exclusive
    }
}

/// Summary statistics from a deterministic sub-allocator stress campaign.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StressSummary {
    pub total_ops: usize,
    pub alloc_attempts: usize,
    pub alloc_successes: usize,
    pub alloc_oom: usize,
    pub free_ops: usize,
    pub double_frees_rejected: usize,
    pub overflow_attacks_rejected: usize,
    pub peak_live_allocations: usize,
    pub final_free_blocks: usize,
    pub final_free_bytes: u64,
}

/// Run `stress_ops` deterministic randomized and adversarial sub-allocator operations,
/// checking fast `O(1)` postconditions at every step and full `O(N)`
/// [`SubAllocator::verify_invariants`] audits every 32 steps, at peak occupancy, and
/// upon full drain back to 1 block of `capacity` bytes.
#[must_use]
pub fn run_stress_campaign(
    capacity: u64,
    granularity: u64,
    stress_ops: usize,
    seed: u64,
) -> StressSummary {
    let mut sub = SubAllocator::new(capacity, granularity).expect("valid capacity and granularity");
    let mut rng = DeterministicRng::new(seed);
    let mut live_handles: Vec<NonZeroU64> = Vec::with_capacity(256);
    let mut retired_handles: Vec<NonZeroU64> = Vec::with_capacity(stress_ops / 2 + 16);

    let mut alloc_attempts = 0usize;
    let mut alloc_successes = 0usize;
    let mut alloc_oom = 0usize;
    let mut free_ops = 0usize;
    let mut double_frees_rejected = 0usize;
    let mut overflow_attacks_rejected = 0usize;
    let mut peak_live_allocations = 0usize;

    const MAX_ALIGN_SHIFT: u64 = 17;
    const FULL_AUDIT_STRIDE: usize = 32;
    let mut audited_cap_peak = false;

    for step in 0..stress_ops {
        let roll = rng.gen_range(100);
        let mut audit_now = step.is_multiple_of(FULL_AUDIT_STRIDE) || step + 1 == stress_ops;

        if roll < 4 {
            let res = match rng.gen_range(4) {
                0 => sub.alloc(u64::MAX, 4096, ResourceKind::Optimal),
                1 => sub.alloc(u64::MAX - 4095, 4096, ResourceKind::Linear),
                2 => sub.alloc(0, 256, ResourceKind::Linear),
                _ => sub.alloc(512, 300, ResourceKind::Optimal),
            };
            assert!(res.is_err(), "adversarial request must fail safely");
            overflow_attacks_rejected += 1;
        } else if roll < 8 && !retired_handles.is_empty() {
            let idx = (rng.next_u64() % (retired_handles.len() as u64)) as usize;
            let stale = retired_handles[idx];
            assert_eq!(sub.free(stale), Err(AllocError::DoubleFree));
            double_frees_rejected += 1;
        } else if (roll < 62 || live_handles.is_empty()) && live_handles.len() < 256 {
            let alignment = 1u64 << rng.gen_range(MAX_ALIGN_SHIFT);
            let req_size = match rng.gen_range(5) {
                0 => 1 + rng.gen_range(128),
                1 => 129 + rng.gen_range(4096),
                2 => 4097 + rng.gen_range(32_768),
                3 => 32_769 + rng.gen_range(131_072),
                _ => alignment,
            };
            let kind = if step.is_multiple_of(2) ^ (rng.gen_range(2) == 1) {
                ResourceKind::Linear
            } else {
                ResourceKind::Optimal
            };

            alloc_attempts += 1;
            match sub.alloc(req_size, alignment, kind) {
                Ok(a) => {
                    assert!(a.offset.is_multiple_of(alignment));
                    assert_eq!(a.size, req_size);
                    assert_eq!(a.kind, kind);
                    assert!(a
                        .offset
                        .checked_add(a.size)
                        .is_some_and(|end| end <= capacity));
                    live_handles.push(a.handle);
                    alloc_successes += 1;
                    peak_live_allocations = peak_live_allocations.max(live_handles.len());
                    if live_handles.len() == 256 && !audited_cap_peak {
                        audited_cap_peak = true;
                        audit_now = true;
                    }
                }
                Err(AllocError::OutOfMemory) => {
                    alloc_oom += 1;
                }
                Err(other) => panic!("unexpected allocation error: {other:?}"),
            }
        } else {
            let idx = (rng.next_u64() % (live_handles.len() as u64)) as usize;
            let handle = live_handles.swap_remove(idx);
            sub.free(handle).expect("live handle must free cleanly");
            retired_handles.push(handle);
            free_ops += 1;
        }

        // Fast O(1) per-operation conservation and live-index check
        assert_eq!(sub.live_count(), live_handles.len());
        assert_eq!(sub.live_bytes() + sub.free_bytes(), capacity);

        if audit_now {
            assert_eq!(sub.verify_invariants(), Ok(()));
        }
    }

    let mut drain_step = 0usize;
    while let Some(handle) = live_handles.pop() {
        sub.free(handle).expect("drain free must succeed");
        free_ops += 1;
        drain_step += 1;
        assert_eq!(sub.live_count(), live_handles.len());
        assert_eq!(sub.live_bytes() + sub.free_bytes(), capacity);
        if drain_step.is_multiple_of(FULL_AUDIT_STRIDE) || live_handles.is_empty() {
            assert_eq!(sub.verify_invariants(), Ok(()));
        }
    }

    assert_eq!(sub.verify_invariants(), Ok(()));
    assert_eq!(sub.live_count(), 0);
    assert_eq!(sub.live_bytes(), 0);
    assert_eq!(sub.free_bytes(), capacity);
    assert_eq!(sub.free_block_count(), 1);
    assert_eq!(
        sub.free_blocks(),
        &[FreeBlock {
            offset: 0,
            size: capacity
        }]
    );

    StressSummary {
        total_ops: stress_ops,
        alloc_attempts,
        alloc_successes,
        alloc_oom,
        free_ops,
        double_frees_rejected,
        overflow_attacks_rejected,
        peak_live_allocations,
        final_free_blocks: sub.free_block_count(),
        final_free_bytes: sub.free_bytes(),
    }
}

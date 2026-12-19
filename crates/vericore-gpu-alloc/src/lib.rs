#![forbid(unsafe_code)]

//! Sorted free-list GPU memory sub-allocator enforcing Vulkan `bufferImageGranularity`
//! page isolation, checked 64-bit alignment, pairwise disjointness, gap-separated free
//! lists, and single-block coalescing upon full drain (`GpuSuballocVerify`).

use std::collections::BTreeMap;
use std::num::NonZeroU64;

/// Vulkan resource tiling kind (`VK_IMAGE_TILING_LINEAR` vs `VK_IMAGE_TILING_OPTIMAL`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResourceKind {
    /// Linear buffer or linear-tiled image.
    Linear,
    /// Optimal-tiled device image.
    Optimal,
}

impl ResourceKind {
    /// Returns `true` when two resources require `bufferImageGranularity` page separation.
    #[must_use]
    pub const fn conflicts_with(self, other: Self) -> bool {
        !matches!(
            (self, other),
            (Self::Linear, Self::Linear) | (Self::Optimal, Self::Optimal)
        )
    }
}

/// Typed allocation and deallocation errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocError {
    ZeroSize,
    InvalidAlignment,
    InvalidGranularity,
    ArithmeticOverflow,
    OutOfMemory,
    InvalidHandle,
    DoubleFree,
}

/// Formal invariant violation reported by [`SubAllocator::verify_invariants`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvariantViolation {
    LiveKeyMismatch,
    ZeroSizedBlock,
    MisalignedAllocation,
    OutOfBoundsBlock,
    HandleIndexMismatch,
    OverlappingLiveBlocks,
    GranularityPageConflict,
    UncoalescedOrOverlappingFreeBlocks,
    LiveFreeOverlap,
    ByteConservationMismatch,
}

/// Live allocation record returned by [`SubAllocator::alloc`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Allocation {
    pub handle: NonZeroU64,
    pub offset: u64,
    pub size: u64,
    pub alignment: u64,
    pub kind: ResourceKind,
}

/// Disjoint free byte range `[offset, offset + size)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FreeBlock {
    pub offset: u64,
    pub size: u64,
}

impl FreeBlock {
    #[must_use]
    pub const fn end_addr(self) -> Option<u64> {
        self.offset.checked_add(self.size)
    }
}

/// Checked power-of-two upward alignment without `u64` wraparound.
pub const fn checked_align_up(addr: u64, align: u64) -> Result<u64, AllocError> {
    if align == 0 || !align.is_power_of_two() {
        return Err(AllocError::InvalidAlignment);
    }
    let mask = align - 1;
    let Some(bumped) = addr.checked_add(mask) else {
        return Err(AllocError::ArithmeticOverflow);
    };
    Ok(bumped & !mask)
}

/// Granularity page index `addr / granularity`.
#[must_use]
pub const fn page_index(addr: u64, granularity: u64) -> u64 {
    addr / granularity
}

/// Checked test for whether `[offset_a, offset_a + size_a - 1]` ends on the same
/// `granularity` page where `offset_b` begins.
pub const fn is_on_same_page(
    offset_a: u64,
    size_a: u64,
    offset_b: u64,
    granularity: u64,
) -> Result<bool, AllocError> {
    if size_a == 0 {
        return Err(AllocError::ZeroSize);
    }
    if granularity == 0 || !granularity.is_power_of_two() {
        return Err(AllocError::InvalidGranularity);
    }
    let Some(end_a) = offset_a.checked_add(size_a - 1) else {
        return Err(AllocError::ArithmeticOverflow);
    };
    Ok(page_index(end_a, granularity) == page_index(offset_b, granularity))
}

/// Sorted free-list Vulkan GPU memory sub-allocator matching `GpuSuballocVerify`.
#[derive(Debug, Clone)]
pub struct SubAllocator {
    capacity: u64,
    buffer_image_granularity: u64,
    next_handle: u64,
    live_by_offset: BTreeMap<u64, Allocation>,
    offset_by_handle: BTreeMap<NonZeroU64, u64>,
    free_blocks: Vec<FreeBlock>,
    freed_handles: BTreeMap<NonZeroU64, ()>,
}

impl SubAllocator {
    /// Construct a new sub-allocator over `[0, capacity)` with power-of-two
    /// `buffer_image_granularity`.
    pub fn new(capacity: u64, buffer_image_granularity: u64) -> Result<Self, AllocError> {
        if buffer_image_granularity == 0 || !buffer_image_granularity.is_power_of_two() {
            return Err(AllocError::InvalidGranularity);
        }
        let free_blocks = if capacity == 0 {
            Vec::new()
        } else {
            vec![FreeBlock {
                offset: 0,
                size: capacity,
            }]
        };
        Ok(Self {
            capacity,
            buffer_image_granularity,
            next_handle: 1,
            live_by_offset: BTreeMap::new(),
            offset_by_handle: BTreeMap::new(),
            free_blocks,
            freed_handles: BTreeMap::new(),
        })
    }

    #[must_use]
    pub const fn capacity(&self) -> u64 {
        self.capacity
    }

    #[must_use]
    pub const fn buffer_image_granularity(&self) -> u64 {
        self.buffer_image_granularity
    }

    #[must_use]
    pub fn live_count(&self) -> usize {
        self.live_by_offset.len()
    }

    #[must_use]
    pub fn free_block_count(&self) -> usize {
        self.free_blocks.len()
    }

    #[must_use]
    pub fn free_blocks(&self) -> &[FreeBlock] {
        &self.free_blocks
    }

    #[must_use]
    pub fn live_bytes(&self) -> u64 {
        self.live_by_offset.values().map(|a| a.size).sum()
    }

    #[must_use]
    pub fn free_bytes(&self) -> u64 {
        self.free_blocks.iter().map(|b| b.size).sum()
    }

    /// Allocate `req_size` bytes aligned to power-of-two `alignment` with Vulkan
    /// `bufferImageGranularity` isolation against neighboring allocations of conflicting
    /// [`ResourceKind`].
    pub fn alloc(
        &mut self,
        req_size: u64,
        alignment: u64,
        kind: ResourceKind,
    ) -> Result<Allocation, AllocError> {
        if req_size == 0 {
            return Err(AllocError::ZeroSize);
        }
        if alignment == 0 || !alignment.is_power_of_two() {
            return Err(AllocError::InvalidAlignment);
        }
        if req_size > self.capacity || self.next_handle == u64::MAX {
            return Err(AllocError::OutOfMemory);
        }

        let mut chosen: Option<(usize, u64)> = None;

        for (idx, block) in self.free_blocks.iter().enumerate() {
            if block.size < req_size {
                continue;
            }
            let block_end = block.end_addr().ok_or(AllocError::ArithmeticOverflow)?;
            let mut candidate = match checked_align_up(block.offset, alignment) {
                Ok(off) => off,
                Err(AllocError::ArithmeticOverflow) => continue,
                Err(e) => return Err(e),
            };

            if let Some((_, prev)) = self.live_by_offset.range(..=block.offset).next_back() {
                if prev.kind.conflicts_with(kind)
                    && is_on_same_page(
                        prev.offset,
                        prev.size,
                        candidate,
                        self.buffer_image_granularity,
                    )?
                {
                    let next_page_start = match checked_align_up(
                        prev.offset + prev.size,
                        self.buffer_image_granularity,
                    ) {
                        Ok(p) => p.max(candidate),
                        Err(AllocError::ArithmeticOverflow) => continue,
                        Err(e) => return Err(e),
                    };
                    candidate = match checked_align_up(next_page_start, alignment) {
                        Ok(off) => off,
                        Err(AllocError::ArithmeticOverflow) => continue,
                        Err(e) => return Err(e),
                    };
                }
            }

            let Some(candidate_end) = candidate.checked_add(req_size) else {
                continue;
            };
            if candidate_end > block_end {
                continue;
            }

            if let Some((_, next)) = self.live_by_offset.range(candidate_end..).next() {
                if kind.conflicts_with(next.kind)
                    && is_on_same_page(
                        candidate,
                        req_size,
                        next.offset,
                        self.buffer_image_granularity,
                    )?
                {
                    continue;
                }
            }

            chosen = Some((idx, candidate));
            break;
        }

        let (free_idx, aligned_offset) = chosen.ok_or(AllocError::OutOfMemory)?;
        let free_blk = self.free_blocks[free_idx];
        let free_end = free_blk.end_addr().ok_or(AllocError::ArithmeticOverflow)?;
        let alloc_end = aligned_offset
            .checked_add(req_size)
            .ok_or(AllocError::ArithmeticOverflow)?;

        let mut replacements = Vec::with_capacity(2);
        if free_blk.offset < aligned_offset {
            replacements.push(FreeBlock {
                offset: free_blk.offset,
                size: aligned_offset - free_blk.offset,
            });
        }
        if alloc_end < free_end {
            replacements.push(FreeBlock {
                offset: alloc_end,
                size: free_end - alloc_end,
            });
        }
        self.free_blocks.splice(free_idx..=free_idx, replacements);

        let handle = NonZeroU64::new(self.next_handle).ok_or(AllocError::ArithmeticOverflow)?;
        self.next_handle = self
            .next_handle
            .checked_add(1)
            .ok_or(AllocError::ArithmeticOverflow)?;

        let allocation = Allocation {
            handle,
            offset: aligned_offset,
            size: req_size,
            alignment,
            kind,
        };
        self.live_by_offset.insert(aligned_offset, allocation);
        self.offset_by_handle.insert(handle, aligned_offset);

        Ok(allocation)
    }

    /// Free a live allocation handle and immediately coalesce touching free blocks.
    pub fn free(&mut self, handle: NonZeroU64) -> Result<(), AllocError> {
        let Some(offset) = self.offset_by_handle.remove(&handle) else {
            if self.freed_handles.contains_key(&handle) {
                return Err(AllocError::DoubleFree);
            }
            return Err(AllocError::InvalidHandle);
        };

        let alloc = self
            .live_by_offset
            .remove(&offset)
            .ok_or(AllocError::InvalidHandle)?;
        self.freed_handles.insert(handle, ());

        let returned = FreeBlock {
            offset: alloc.offset,
            size: alloc.size,
        };
        let insert_pos = self
            .free_blocks
            .partition_point(|blk| blk.offset < returned.offset);
        self.free_blocks.insert(insert_pos, returned);
        self.coalesce_free_blocks();
        Ok(())
    }

    fn coalesce_free_blocks(&mut self) {
        if self.free_blocks.len() < 2 {
            return;
        }
        let mut merged: Vec<FreeBlock> = Vec::with_capacity(self.free_blocks.len());
        for blk in self.free_blocks.drain(..) {
            if let Some(last) = merged.last_mut() {
                if last.offset.checked_add(last.size) == Some(blk.offset) {
                    last.size += blk.size;
                    continue;
                }
            }
            merged.push(blk);
        }
        self.free_blocks = merged;
    }

    /// Verify pairwise disjointness, strict free-list gap-separation (`prev_end < next.offset`),
    /// `bufferImageGranularity` page-conflict freedom, alignment, bounds, and byte conservation.
    pub fn verify_invariants(&self) -> Result<(), InvariantViolation> {
        if self.live_by_offset.len() != self.offset_by_handle.len() {
            return Err(InvariantViolation::HandleIndexMismatch);
        }

        let mut live_total: u64 = 0;
        let mut prev_live: Option<Allocation> = None;

        for (&offset_key, &alloc) in &self.live_by_offset {
            if offset_key != alloc.offset {
                return Err(InvariantViolation::LiveKeyMismatch);
            }
            if alloc.size == 0 {
                return Err(InvariantViolation::ZeroSizedBlock);
            }
            if !alloc.offset.is_multiple_of(alloc.alignment) {
                return Err(InvariantViolation::MisalignedAllocation);
            }
            let Some(end) = alloc.offset.checked_add(alloc.size) else {
                return Err(InvariantViolation::OutOfBoundsBlock);
            };
            if end > self.capacity {
                return Err(InvariantViolation::OutOfBoundsBlock);
            }
            if self.offset_by_handle.get(&alloc.handle).copied() != Some(alloc.offset) {
                return Err(InvariantViolation::HandleIndexMismatch);
            }

            if let Some(prev) = prev_live {
                let prev_end = prev.offset + prev.size;
                if prev_end > alloc.offset {
                    return Err(InvariantViolation::OverlappingLiveBlocks);
                }
                if prev.kind.conflicts_with(alloc.kind) {
                    let prev_page = page_index(prev_end - 1, self.buffer_image_granularity);
                    let cur_page = page_index(alloc.offset, self.buffer_image_granularity);
                    if prev_page >= cur_page {
                        return Err(InvariantViolation::GranularityPageConflict);
                    }
                }
            }

            prev_live = Some(alloc);
            live_total = live_total
                .checked_add(alloc.size)
                .ok_or(InvariantViolation::ByteConservationMismatch)?;
        }

        let mut free_total: u64 = 0;
        let mut prev_free_end: Option<u64> = None;
        for &blk in &self.free_blocks {
            if blk.size == 0 {
                return Err(InvariantViolation::ZeroSizedBlock);
            }
            let Some(end) = blk.offset.checked_add(blk.size) else {
                return Err(InvariantViolation::OutOfBoundsBlock);
            };
            if end > self.capacity {
                return Err(InvariantViolation::OutOfBoundsBlock);
            }
            if let Some(p_end) = prev_free_end {
                if p_end >= blk.offset {
                    return Err(InvariantViolation::UncoalescedOrOverlappingFreeBlocks);
                }
            }
            prev_free_end = Some(end);

            if let Some((_, prev_live_blk)) = self.live_by_offset.range(..=blk.offset).next_back() {
                if prev_live_blk.offset + prev_live_blk.size > blk.offset {
                    return Err(InvariantViolation::LiveFreeOverlap);
                }
            }
            if let Some((_, next_live_blk)) = self.live_by_offset.range(blk.offset..).next() {
                if end > next_live_blk.offset {
                    return Err(InvariantViolation::LiveFreeOverlap);
                }
            }

            free_total = free_total
                .checked_add(blk.size)
                .ok_or(InvariantViolation::ByteConservationMismatch)?;
        }

        if live_total.checked_add(free_total) != Some(self.capacity) {
            return Err(InvariantViolation::ByteConservationMismatch);
        }

        Ok(())
    }
}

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
/// checking [`SubAllocator::verify_invariants`] at every step, then draining all live
/// handles and verifying 1-block coalescing back to `capacity`.
#[must_use]
pub fn run_stress_campaign(
    capacity: u64,
    granularity: u64,
    stress_ops: usize,
    seed: u64,
) -> StressSummary {
    let mut sub = SubAllocator::new(capacity, granularity).expect("valid capacity and granularity");
    let mut rng = DeterministicRng::new(seed);
    let mut live_handles: Vec<NonZeroU64> = Vec::new();
    let mut retired_handles: Vec<NonZeroU64> = Vec::new();

    let mut alloc_attempts = 0usize;
    let mut alloc_successes = 0usize;
    let mut alloc_oom = 0usize;
    let mut free_ops = 0usize;
    let mut double_frees_rejected = 0usize;
    let mut overflow_attacks_rejected = 0usize;
    let mut peak_live_allocations = 0usize;

    const MAX_ALIGN_SHIFT: u64 = 17;

    for step in 0..stress_ops {
        let roll = rng.gen_range(100);

        if roll < 4 {
            let res = match rng.gen_range(4) {
                0 => sub.alloc(u64::MAX, 4096, ResourceKind::Optimal),
                1 => sub.alloc(u64::MAX - 4095, 4096, ResourceKind::Linear),
                2 => sub.alloc(0, 256, ResourceKind::Linear),
                _ => sub.alloc(512, 300, ResourceKind::Optimal),
            };
            assert!(res.is_err(), "adversarial request must fail safely");
            overflow_attacks_rejected += 1;
            assert_eq!(sub.verify_invariants(), Ok(()));
        } else if roll < 8 && !retired_handles.is_empty() {
            let idx = (rng.next_u64() as usize) % retired_handles.len();
            let stale = retired_handles[idx];
            assert_eq!(sub.free(stale), Err(AllocError::DoubleFree));
            double_frees_rejected += 1;
            assert_eq!(sub.verify_invariants(), Ok(()));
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
                    live_handles.push(a.handle);
                    alloc_successes += 1;
                    peak_live_allocations = peak_live_allocations.max(live_handles.len());
                }
                Err(AllocError::OutOfMemory) => {
                    alloc_oom += 1;
                }
                Err(other) => panic!("unexpected allocation error: {other:?}"),
            }
            assert_eq!(sub.verify_invariants(), Ok(()));
        } else {
            let idx = (rng.next_u64() as usize) % live_handles.len();
            let handle = live_handles.swap_remove(idx);
            sub.free(handle).expect("live handle must free cleanly");
            retired_handles.push(handle);
            free_ops += 1;
            assert_eq!(sub.verify_invariants(), Ok(()));
        }
    }

    while let Some(handle) = live_handles.pop() {
        sub.free(handle).expect("drain free must succeed");
        free_ops += 1;
        assert_eq!(sub.verify_invariants(), Ok(()));
    }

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

#[cfg(test)]
mod tests {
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
    fn stress_campaign_5000_ops_preserves_all_invariants_and_full_drain() {
        let summary = run_stress_campaign(4 * 1024 * 1024, 4096, 5_000, 0x2026_1219);
        assert_eq!(summary.total_ops, 5_000);
        assert!(summary.alloc_successes > 1_000);
        assert_eq!(summary.final_free_blocks, 1);
        assert_eq!(summary.final_free_bytes, 4 * 1024 * 1024);
    }
}

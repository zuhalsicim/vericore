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
    live_bytes_total: u64,
    free_bytes_total: u64,
    live_by_offset: BTreeMap<u64, Allocation>,
    offset_by_handle: BTreeMap<NonZeroU64, u64>,
    free_blocks: Vec<FreeBlock>,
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
            live_bytes_total: 0,
            free_bytes_total: capacity,
            live_by_offset: BTreeMap::new(),
            offset_by_handle: BTreeMap::new(),
            free_blocks,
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
    pub const fn live_bytes(&self) -> u64 {
        self.live_bytes_total
    }

    #[must_use]
    pub const fn free_bytes(&self) -> u64 {
        self.free_bytes_total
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

            if let Some((_, next)) = self.live_by_offset.range(block.offset..).next() {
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

        let has_prefix = free_blk.offset < aligned_offset;
        let has_suffix = alloc_end < free_end;
        match (has_prefix, has_suffix) {
            (false, false) => {
                self.free_blocks.remove(free_idx);
            }
            (true, false) => {
                self.free_blocks[free_idx] = FreeBlock {
                    offset: free_blk.offset,
                    size: aligned_offset - free_blk.offset,
                };
            }
            (false, true) => {
                self.free_blocks[free_idx] = FreeBlock {
                    offset: alloc_end,
                    size: free_end - alloc_end,
                };
            }
            (true, true) => {
                self.free_blocks[free_idx] = FreeBlock {
                    offset: free_blk.offset,
                    size: aligned_offset - free_blk.offset,
                };
                self.free_blocks.insert(
                    free_idx + 1,
                    FreeBlock {
                        offset: alloc_end,
                        size: free_end - alloc_end,
                    },
                );
            }
        }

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
        self.live_bytes_total += req_size;
        self.free_bytes_total -= req_size;

        Ok(allocation)
    }

    /// Free a live allocation handle and immediately coalesce touching free blocks.
    pub fn free(&mut self, handle: NonZeroU64) -> Result<(), AllocError> {
        let Some(offset) = self.offset_by_handle.remove(&handle) else {
            if handle.get() < self.next_handle {
                return Err(AllocError::DoubleFree);
            }
            return Err(AllocError::InvalidHandle);
        };

        let alloc = self
            .live_by_offset
            .remove(&offset)
            .ok_or(AllocError::InvalidHandle)?;

        let returned = FreeBlock {
            offset: alloc.offset,
            size: alloc.size,
        };
        let insert_pos = match self
            .free_blocks
            .binary_search_by_key(&returned.offset, |blk| blk.offset)
        {
            Ok(pos) | Err(pos) => pos,
        };

        let touches_left = insert_pos > 0
            && self.free_blocks[insert_pos - 1]
                .offset
                .checked_add(self.free_blocks[insert_pos - 1].size)
                == Some(returned.offset);
        let touches_right = insert_pos < self.free_blocks.len()
            && returned.offset.checked_add(returned.size)
                == Some(self.free_blocks[insert_pos].offset);

        match (touches_left, touches_right) {
            (true, true) => {
                let right_size = self.free_blocks[insert_pos].size;
                self.free_blocks[insert_pos - 1].size += returned.size + right_size;
                self.free_blocks.remove(insert_pos);
            }
            (true, false) => {
                self.free_blocks[insert_pos - 1].size += returned.size;
            }
            (false, true) => {
                self.free_blocks[insert_pos].offset = returned.offset;
                self.free_blocks[insert_pos].size += returned.size;
            }
            (false, false) => {
                self.free_blocks.insert(insert_pos, returned);
            }
        }
        self.live_bytes_total -= alloc.size;
        self.free_bytes_total += alloc.size;
        Ok(())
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
        let mut live_iter = self.live_by_offset.values().peekable();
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

            while let Some(&&live) = live_iter.peek() {
                let live_end = live.offset + live.size;
                if live_end <= blk.offset {
                    live_iter.next();
                } else {
                    if live.offset < end {
                        return Err(InvariantViolation::LiveFreeOverlap);
                    }
                    break;
                }
            }

            free_total = free_total
                .checked_add(blk.size)
                .ok_or(InvariantViolation::ByteConservationMismatch)?;
        }

        if live_total != self.live_bytes_total
            || free_total != self.free_bytes_total
            || live_total.checked_add(free_total) != Some(self.capacity)
        {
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
}

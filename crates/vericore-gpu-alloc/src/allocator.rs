// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Sorted free-list Vulkan GPU memory sub-allocator and page-granularity helpers.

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

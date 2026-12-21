// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Sorted free-list GPU memory sub-allocator enforcing Vulkan `bufferImageGranularity`
//! page isolation, checked 64-bit alignment, pairwise disjointness, gap-separated free
//! lists, and single-block coalescing upon full drain (`GpuSuballocVerify`).

pub mod allocator;
pub mod stress;

pub use allocator::{
    checked_align_up, is_on_same_page, page_index, AllocError, Allocation, FreeBlock,
    InvariantViolation, ResourceKind, SubAllocator,
};
pub use stress::{run_stress_campaign, DeterministicRng, StressSummary};

#[cfg(test)]
mod tests;

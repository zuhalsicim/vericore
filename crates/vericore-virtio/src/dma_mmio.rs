// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Overflow-safe guest-physical DMA dataspace translation and subtraction-form MMIO BAR checks.

use crate::ring::{walk_descriptor_chain, Descriptor};

/// Validated host virtual slice resulting from translating one guest descriptor buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostSlice {
    pub host_start: u64,
    pub len: u32,
}

/// Registered guest-physical to host-virtual DMA dataspace (`Driver_mem_region_t`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DmaRegion {
    pub guest_base: u64,
    pub host_base: u64,
    pub size: u64,
    pub writable: bool,
}

impl DmaRegion {
    /// Construct a well-formed non-empty DMA region whose guest and host spans never overflow `u64`.
    #[must_use]
    pub const fn new(guest_base: u64, host_base: u64, size: u64, writable: bool) -> Option<Self> {
        if size == 0 {
            return None;
        }
        if guest_base.checked_add(size).is_none() || host_base.checked_add(size).is_none() {
            return None;
        }
        Some(Self {
            guest_base,
            host_base,
            size,
            writable,
        })
    }

    /// Overflow-safe guest physical address containment check mirroring
    /// `L4VirtioVerify.DmaIsolation.checkedDmaRegion`.
    #[must_use]
    pub const fn contains_slice(&self, guest_addr: u64, len: u32) -> bool {
        let len64 = len as u64;
        self.size > 0
            && guest_addr >= self.guest_base
            && len64 <= self.size
            && (guest_addr - self.guest_base) <= (self.size - len64)
    }

    /// Check whether a host byte address lies strictly inside `[host_base, host_base + size)`.
    #[must_use]
    pub const fn contains_host_byte(&self, host_addr: u64) -> bool {
        host_addr >= self.host_base && (host_addr - self.host_base) < self.size
    }

    /// Translate a guest physical slice `[guest_addr, guest_addr + len)` into a [`HostSlice`],
    /// enforcing write permission when `need_write` is `true`.
    #[must_use]
    pub const fn translate_slice(
        &self,
        guest_addr: u64,
        len: u32,
        need_write: bool,
    ) -> Option<HostSlice> {
        if self.contains_slice(guest_addr, len) && (!need_write || self.writable) {
            Some(HostSlice {
                host_start: self.host_base + (guest_addr - self.guest_base),
                len,
            })
        } else {
            None
        }
    }
}

/// Search a client's registered DMA region list for a valid descriptor mapping.
#[must_use]
pub fn translate_client_desc(d: &Descriptor, mem: &[DmaRegion]) -> Option<HostSlice> {
    for region in mem {
        if let Some(slice) = region.translate_slice(d.addr, d.len, d.flags.write) {
            return Some(slice);
        }
    }
    None
}

/// Snapshot-once request validation pipeline combining [`walk_descriptor_chain`] and DMA checks.
#[must_use]
pub fn validate_request(
    table: &[Descriptor],
    head: u16,
    mem: &[DmaRegion],
) -> Option<Vec<HostSlice>> {
    let chain = walk_descriptor_chain(table, head).ok()?;
    let mut slices = Vec::with_capacity(chain.len());
    for entry in &chain {
        slices.push(translate_client_desc(&entry.desc, mem)?);
    }
    Some(slices)
}

/// Check whether two host DMA dataspaces are disjoint.
#[must_use]
pub const fn regions_disjoint(a: &DmaRegion, b: &DmaRegion) -> bool {
    match (
        a.host_base.checked_add(a.size),
        b.host_base.checked_add(b.size),
    ) {
        (Some(a_end), Some(b_end)) => a_end <= b.host_base || b_end <= a.host_base,
        _ => false,
    }
}

/// Check whether every byte of `slice` lies strictly inside `region`'s host dataspace.
#[must_use]
pub const fn slice_in_host_dataspace(slice: &HostSlice, region: &DmaRegion) -> bool {
    let len64 = slice.len as u64;
    let Some(end) = slice.host_start.checked_add(len64) else {
        return false;
    };
    let Some(r_end) = region.host_base.checked_add(region.size) else {
        return false;
    };
    slice.host_start >= region.host_base && end <= r_end
}

/// Registered MMIO BAR register window with subtraction-form bounds checking (`usbvfiod#381`).
///
/// Prevents `offset + u64::from(access_len)` wraparound past `u64::MAX` on untrusted guest
/// MMIO reads and writes while enforcing write permission gates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedMmioRegion {
    pub base_offset: u64,
    pub size: u64,
    pub writable: bool,
}

impl CheckedMmioRegion {
    /// Construct a non-empty MMIO register window `[base_offset, base_offset + size)`
    /// whose upper bound never overflows `u64`.
    #[must_use]
    pub const fn new(base_offset: u64, size: u64, writable: bool) -> Option<Self> {
        if size == 0 || base_offset.checked_add(size).is_none() {
            return None;
        }
        Some(Self {
            base_offset,
            size,
            writable,
        })
    }

    /// Construct a zero-based MMIO register window `[0, size)`.
    #[must_use]
    pub const fn from_size(size: u64, writable: bool) -> Option<Self> {
        Self::new(0, size, writable)
    }

    /// Subtraction-form MMIO register slice check immune to `offset + access_len` `u64::MAX`
    /// wraparound (`usbvfiod#381`).
    ///
    /// Rejects zero-length accesses, writes to read-only windows, offsets below `base_offset`,
    /// accesses wider than `size`, and any `[offset, offset + access_len)` straddling or wrapping
    /// the window end.
    #[must_use]
    pub const fn contains_access(&self, offset: u64, access_len: u32, is_write: bool) -> bool {
        let len64 = access_len as u64;
        self.size > 0
            && len64 > 0
            && (!is_write || self.writable)
            && offset >= self.base_offset
            && len64 <= self.size
            && (offset - self.base_offset) <= (self.size - len64)
    }
}

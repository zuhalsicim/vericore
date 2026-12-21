// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Split-virtqueue 16-bit wrapping ring indices and fuel-bounded descriptor chain walker.

/// Bit 0 (`VRING_DESC_F_NEXT`): buffer continues via the `next` field.
pub const VRING_DESC_F_NEXT: u16 = 1 << 0;
/// Bit 1 (`VRING_DESC_F_WRITE`): buffer is device-writable (otherwise device-readable).
pub const VRING_DESC_F_WRITE: u16 = 1 << 1;
/// Bit 2 (`VRING_DESC_F_INDIRECT`): buffer contains an indirect descriptor table.
pub const VRING_DESC_F_INDIRECT: u16 = 1 << 2;

/// Descriptor flags mirroring `L4virtio::Virtqueue::Desc::Flags`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DescFlags {
    pub next: bool,
    pub write: bool,
    pub indirect: bool,
}

impl DescFlags {
    #[must_use]
    pub const fn from_raw(raw: u16) -> Self {
        Self {
            next: (raw & VRING_DESC_F_NEXT) != 0,
            write: (raw & VRING_DESC_F_WRITE) != 0,
            indirect: (raw & VRING_DESC_F_INDIRECT) != 0,
        }
    }

    #[must_use]
    pub const fn to_raw(self) -> u16 {
        let mut raw = 0u16;
        if self.next {
            raw |= VRING_DESC_F_NEXT;
        }
        if self.write {
            raw |= VRING_DESC_F_WRITE;
        }
        if self.indirect {
            raw |= VRING_DESC_F_INDIRECT;
        }
        raw
    }
}

/// Snapshot of a single split-virtqueue descriptor (`L4virtio::Virtqueue::Desc`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Descriptor {
    pub addr: u64,
    pub len: u32,
    pub flags: DescFlags,
    pub next: u16,
}

/// Validated descriptor paired with its in-bounds table index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatedDesc {
    pub index: usize,
    pub desc: Descriptor,
}

/// Descriptor-chain validation error mirroring `L4VirtioVerify.DescriptorChain.ChainError`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChainError {
    HeadOutOfBounds,
    NextOutOfBounds,
    CycleDetected,
    ChainTooLong,
    IndirectUnsupported,
}

/// Split-virtqueue wrapping 16-bit ring indices mirroring `L4VirtioVerify.RingMath`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirtQueueRing {
    pub queue_size: usize,
    pub avail_idx: u16,
    pub last_avail_idx: u16,
    pub used_idx: u16,
}

impl VirtQueueRing {
    /// Construct a ring for power-of-two `queue_size` in `[1, 65536]`.
    #[must_use]
    pub const fn new(queue_size: usize) -> Option<Self> {
        if queue_size == 0 || queue_size > 65_536 || (queue_size & (queue_size - 1)) != 0 {
            return None;
        }
        Some(Self {
            queue_size,
            avail_idx: 0,
            last_avail_idx: 0,
            used_idx: 0,
        })
    }

    /// Wrapping 16-bit pending descriptor count (`avail_idx - last_avail_idx mod 2^16`).
    #[must_use]
    pub const fn pending_count(&self) -> u16 {
        self.avail_idx.wrapping_sub(self.last_avail_idx)
    }

    /// Returns `true` when `pending_count() <= queue_size` (no ring overrun by untrusted guest).
    #[must_use]
    pub const fn pending_within_capacity(&self) -> bool {
        (self.pending_count() as usize) <= self.queue_size
    }

    /// Power-of-two bitwise masked slot index (`idx & (queue_size - 1)`).
    #[must_use]
    pub const fn slot_mask(&self, idx: u16) -> usize {
        (idx as usize) & (self.queue_size - 1)
    }

    /// Modulo slot index (`idx % queue_size`), proved equal to `slot_mask` for powers of two.
    #[must_use]
    pub const fn slot_index(&self, idx: u16) -> usize {
        (idx as usize) % self.queue_size
    }

    /// Driver publishes `count` descriptors into the available ring.
    pub fn driver_enqueue(&mut self, count: u16) {
        self.avail_idx = self.avail_idx.wrapping_add(count);
    }

    /// Host consumes one available descriptor slot if pending count is within `[1, queue_size]`.
    pub fn host_consume_one(&mut self) -> Option<usize> {
        if self.avail_idx == self.last_avail_idx || !self.pending_within_capacity() {
            return None;
        }
        let slot = self.slot_mask(self.last_avail_idx);
        self.last_avail_idx = self.last_avail_idx.wrapping_add(1);
        Some(slot)
    }

    /// Host records one completed descriptor chain in the used ring.
    pub fn host_finish_one(&mut self) -> usize {
        let slot = self.slot_mask(self.used_idx);
        self.used_idx = self.used_idx.wrapping_add(1);
        slot
    }
}

/// Fuel-bounded descriptor-chain walker mirroring `L4VirtioVerify.DescriptorChain.walkChain`.
///
/// Snapshots each descriptor once by value, bounds traversal length to `table.len()`,
/// and rejects self-loops, lasso cycles, indirect tables, and out-of-bounds indices.
pub fn walk_descriptor_chain(
    table: &[Descriptor],
    head: u16,
) -> Result<Vec<ValidatedDesc>, ChainError> {
    let qsize = table.len();
    let mut fuel = qsize;
    let mut cur = usize::from(head);
    let mut visited = vec![false; qsize];
    let mut chain = Vec::new();

    loop {
        if fuel == 0 {
            return Err(ChainError::ChainTooLong);
        }
        fuel -= 1;

        let Some(&desc) = table.get(cur) else {
            return if chain.is_empty() {
                Err(ChainError::HeadOutOfBounds)
            } else {
                Err(ChainError::NextOutOfBounds)
            };
        };

        if visited[cur] {
            return Err(ChainError::CycleDetected);
        }
        visited[cur] = true;

        if desc.flags.indirect {
            return Err(ChainError::IndirectUnsupported);
        }

        chain.push(ValidatedDesc { index: cur, desc });

        if !desc.flags.next {
            return Ok(chain);
        }

        let next_idx = usize::from(desc.next);
        if next_idx >= qsize {
            return Err(ChainError::NextOutOfBounds);
        }
        cur = next_idx;
    }
}

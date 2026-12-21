#![forbid(unsafe_code)]

//! Split-virtqueue wrapping 16-bit ring arithmetic, fuel-bounded descriptor-chain
//! cycle/OOB validator, and overflow-safe guest-physical DMA isolation mirroring
//! `L4VirtioVerify` and `kernkonzept/l4virtio`.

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

/// Deterministic `SplitMix64` PRNG for reproducible adversarial virtio trials.
#[derive(Clone, Copy, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_u32(&mut self) -> u32 {
        (self.next_u64() >> 32) as u32
    }

    pub fn next_u16(&mut self) -> u16 {
        (self.next_u64() >> 48) as u16
    }

    pub fn range_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            return 0;
        }
        (self.next_u64() % (upper as u64)) as usize
    }
}

/// Summary of a deterministic adversarial virtio validation campaign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CampaignReport {
    pub ring_wraparound_trials: usize,
    pub descriptor_chain_trials: usize,
    pub dma_overflow_trials: usize,
    pub chains_accepted: usize,
    pub chains_rejected: usize,
    pub dma_accepted: usize,
    pub dma_rejected: usize,
}

/// Run a deterministic adversarial validation campaign across ring wraparound, cyclic/OOB
/// descriptor chains, and `u64::MAX` DMA wraparound boundaries.
#[must_use]
pub fn run_adversarial_campaign(seed: u64, trials_per_category: usize) -> CampaignReport {
    let mut rng = SplitMix64::new(seed);
    let mut report = CampaignReport {
        ring_wraparound_trials: 0,
        descriptor_chain_trials: 0,
        dma_overflow_trials: 0,
        chains_accepted: 0,
        chains_rejected: 0,
        dma_accepted: 0,
        dma_rejected: 0,
    };

    for trial in 0..trials_per_category {
        let exp = (trial % 17) as u32;
        let qsize = 1usize << exp;
        let mut ring = VirtQueueRing::new(qsize).expect("power-of-two queue size");

        let base = if trial.is_multiple_of(2) {
            u16::MAX.wrapping_sub(rng.next_u16() % 32)
        } else {
            rng.next_u16()
        };
        ring.avail_idx = base;
        ring.last_avail_idx = base;
        ring.used_idx = base;

        let max_batch = qsize.min(64) as u16;
        let batch = (rng.next_u16() % max_batch).saturating_add(1);
        ring.driver_enqueue(batch);
        assert_eq!(ring.pending_count(), batch);
        assert!(ring.pending_within_capacity());

        for expected_rem in (0..batch).rev() {
            let expected_slot = ring.slot_index(ring.last_avail_idx);
            assert_eq!(ring.slot_mask(ring.last_avail_idx), expected_slot);
            let consumed = ring.host_consume_one().expect("pending descriptor");
            assert_eq!(consumed, expected_slot);
            assert_eq!(ring.pending_count(), expected_rem);
            let used_slot = ring.host_finish_one();
            assert!(used_slot < qsize);
        }
        assert_eq!(ring.pending_count(), 0);
        assert!(ring.host_consume_one().is_none());
        report.ring_wraparound_trials += 1;
    }

    for trial in 0..trials_per_category {
        let qsize = 1usize << ((trial % 6) + 2);
        let mut table = vec![
            Descriptor {
                addr: 0x1000,
                len: 64,
                flags: DescFlags::from_raw(0),
                next: 0,
            };
            qsize
        ];

        let mode = trial % 6;
        let head: u16 = match mode {
            0 => {
                let h = rng.range_usize(qsize) as u16;
                table[usize::from(h)].flags.next = true;
                table[usize::from(h)].next = h;
                h
            }
            1 => {
                let cycle_len = (rng.range_usize(qsize - 1) + 2).min(qsize);
                for (i, desc) in table.iter_mut().enumerate().take(cycle_len) {
                    desc.flags.next = true;
                    desc.next = ((i + 1) % cycle_len) as u16;
                }
                0
            }
            2 => (qsize + rng.range_usize(128)) as u16,
            3 => {
                let prefix = rng.range_usize(qsize.min(8));
                for (i, desc) in table.iter_mut().enumerate().take(prefix + 1) {
                    desc.flags.next = true;
                    desc.next = if i == prefix {
                        (qsize + rng.range_usize(64)) as u16
                    } else {
                        (i + 1) as u16
                    };
                }
                0
            }
            4 => {
                let h = rng.range_usize(qsize) as u16;
                table[usize::from(h)].flags.indirect = true;
                h
            }
            _ => {
                for desc in &mut table {
                    desc.flags = DescFlags::from_raw(rng.next_u16() & 0x0003);
                    desc.next = (rng.next_u16() as usize % (qsize + 2)) as u16;
                }
                (rng.next_u16() as usize % (qsize + 2)) as u16
            }
        };

        match walk_descriptor_chain(&table, head) {
            Ok(chain) => {
                assert_eq!(mode, 5);
                assert!(!chain.is_empty() && chain.len() <= qsize);
                let mut seen = vec![false; qsize];
                for entry in &chain {
                    assert!(entry.index < qsize && !seen[entry.index]);
                    seen[entry.index] = true;
                }
                report.chains_accepted += 1;
            }
            Err(err) => {
                match mode {
                    0 => assert_eq!(err, ChainError::CycleDetected),
                    1 => assert!(matches!(
                        err,
                        ChainError::CycleDetected | ChainError::ChainTooLong
                    )),
                    2 => assert_eq!(err, ChainError::HeadOutOfBounds),
                    3 => assert_eq!(err, ChainError::NextOutOfBounds),
                    4 => assert_eq!(err, ChainError::IndirectUnsupported),
                    _ => {}
                }
                report.chains_rejected += 1;
            }
        }
        report.descriptor_chain_trials += 1;
    }

    for trial in 0..trials_per_category {
        let writable = !trial.is_multiple_of(3);
        let ds_size = u64::from(rng.next_u32() % 0x10_0000) + 4096;
        let guest_base = (rng.next_u64() & 0x0000_FFFF_FFFF_F000).max(0x1000);
        let host_base = (rng.next_u64() & 0x0000_FFFF_FFFF_F000).max(0x1000);
        let region =
            DmaRegion::new(guest_base, host_base, ds_size, writable).expect("well-formed region");

        let (addr, len, need_write, expect_accept) = match trial % 6 {
            0 => (u64::MAX - 15, 64u32, false, false),
            1 => {
                let len = (rng.next_u32() % 4096).saturating_add(16);
                (u64::MAX - u64::from(len / 2), len, false, false)
            }
            2 => (guest_base - 1, 16u32, false, false),
            3 => {
                let len = 64u32;
                (guest_base + ds_size - u64::from(len) + 1, len, false, false)
            }
            4 => {
                let len = (rng.next_u32() % 2048).saturating_add(1);
                let off = rng.next_u64() % (ds_size - u64::from(len) + 1);
                (guest_base + off, len, true, writable)
            }
            _ => {
                let len = (rng.next_u32() % 2048).saturating_add(1);
                let off = rng.next_u64() % (ds_size - u64::from(len) + 1);
                (guest_base + off, len, false, true)
            }
        };

        let translated = region.translate_slice(addr, len, need_write);
        assert_eq!(translated.is_some(), expect_accept);
        if let Some(slice) = translated {
            assert!(region.contains_slice(addr, len));
            assert!(slice_in_host_dataspace(&slice, &region));
            report.dma_accepted += 1;
        } else {
            report.dma_rejected += 1;
        }
        report.dma_overflow_trials += 1;
    }

    report
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ring_rejects_non_power_of_two_and_overruns_and_wraps_u16() {
        assert!(VirtQueueRing::new(0).is_none());
        assert!(VirtQueueRing::new(3).is_none());
        assert!(VirtQueueRing::new(65_537).is_none());

        let mut ring = VirtQueueRing::new(256).expect("power of two");
        ring.avail_idx = 65_534;
        ring.last_avail_idx = 65_534;
        ring.driver_enqueue(5);
        assert_eq!(ring.avail_idx, 3);
        assert_eq!(ring.pending_count(), 5);
        assert!(ring.pending_within_capacity());

        assert_eq!(ring.host_consume_one(), Some(254));
        assert_eq!(ring.host_consume_one(), Some(255));
        assert_eq!(ring.host_consume_one(), Some(0));
        assert_eq!(ring.pending_count(), 2);

        // Untrusted guest advancing avail_idx by > queue_size is rejected on consume.
        ring.driver_enqueue(300);
        assert!(!ring.pending_within_capacity());
        assert_eq!(ring.host_consume_one(), None);
    }

    #[test]
    fn dma_region_contains_slice_blocks_u64_wraparound_and_straddling() {
        assert!(DmaRegion::new(u64::MAX - 15, 0x1000, 64, true).is_none());

        let r = DmaRegion::new(0x10_0000, 0x80_0000, 4096, false).expect("valid region");
        assert!(r.contains_slice(0x10_0000, 4096));
        assert!(r.contains_slice(0x10_0000 + 4096, 0));
        assert!(!r.contains_slice(0x10_0000 + 4096 - 15, 16));
        assert!(!r.contains_slice(u64::MAX - 7, 32));
        assert!(r.translate_slice(0x10_0000, 64, true).is_none());
        assert_eq!(
            r.translate_slice(0x10_0010, 64, false),
            Some(HostSlice {
                host_start: 0x80_0010,
                len: 64
            })
        );
    }

    #[test]
    fn adversarial_campaign_3000_trials_clean() {
        let rep = run_adversarial_campaign(0x517C_C1B7_2722_0A95, 1_000);
        assert_eq!(rep.ring_wraparound_trials, 1_000);
        assert_eq!(rep.descriptor_chain_trials, 1_000);
        assert_eq!(rep.dma_overflow_trials, 1_000);
        assert!(rep.chains_rejected > 800);
        assert!(rep.dma_rejected > 600);
    }

    #[test]
    fn explicit_two_cycle_and_lasso_cycle_detection() {
        let next_flag = DescFlags::from_raw(VRING_DESC_F_NEXT);
        let end_flag = DescFlags::from_raw(0);

        // 2-cycle: 0 -> 1 -> 0 inside an 8-descriptor ring
        let mut two_cycle = [Descriptor {
            addr: 0x1000,
            len: 64,
            flags: end_flag,
            next: 0,
        }; 8];
        two_cycle[0].flags = next_flag;
        two_cycle[0].next = 1;
        two_cycle[1].flags = next_flag;
        two_cycle[1].next = 0;
        assert_eq!(
            walk_descriptor_chain(&two_cycle, 0),
            Err(ChainError::CycleDetected)
        );

        // Lasso cycle: 0 -> 1 -> 2 -> 1 inside an 8-descriptor ring
        let mut lasso = two_cycle;
        lasso[1].next = 2;
        lasso[2].flags = next_flag;
        lasso[2].next = 1;
        assert_eq!(
            walk_descriptor_chain(&lasso, 0),
            Err(ChainError::CycleDetected)
        );
    }

    #[test]
    fn checked_mmio_region_blocks_u64_wraparound_oob_and_readonly_writes() {
        assert!(CheckedMmioRegion::new(0, 0, true).is_none());
        assert!(CheckedMmioRegion::new(u64::MAX - 7, 16, true).is_none());

        let ro_bar = CheckedMmioRegion::new(0x1000, 256, false).expect("valid ro BAR");
        assert!(ro_bar.contains_access(0x1000, 4, false));
        assert!(ro_bar.contains_access(0x10FC, 4, false));
        assert!(!ro_bar.contains_access(0x10FD, 4, false));
        assert!(!ro_bar.contains_access(0x1000, 0, false));
        assert!(!ro_bar.contains_access(0x0FFC, 8, false));
        assert!(!ro_bar.contains_access(0x1000, 4, true));
        assert!(!ro_bar.contains_access(u64::MAX - 3, 8, false));
        assert!(!ro_bar.contains_access(u64::MAX, 1, false));

        let rw_bar = CheckedMmioRegion::from_size(4096, true).expect("valid rw BAR");
        assert!(rw_bar.contains_access(0, 8, true));
        assert!(rw_bar.contains_access(4088, 8, true));
        assert!(!rw_bar.contains_access(4089, 8, true));
        assert!(!rw_bar.contains_access(u64::MAX - 1, 4, true));
    }
}

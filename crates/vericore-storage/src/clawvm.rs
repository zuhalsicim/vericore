// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! ClawVM 3-phase transactional writeback state machine and Phase-2 dirty-block selector
//! mirroring `ClawVMVerify.Writeback` and `ClawVMVerify.Selector`.

use std::collections::{BTreeMap, BTreeSet};

/// Transactional writeback operation kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WritebackOp {
    Append,
    Merge,
    SetWithVersion,
}

/// Lifecycle state of a staged writeback entry across the 3-phase protocol.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WritebackStatus {
    Staged,
    Validated,
    Rejected,
    Committed,
}

/// Structured rejection cause across validation and commit-time OCC re-checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RejectionReason {
    SchemaMismatch,
    ScopeDenied,
    ProvenanceMissing,
    DestructiveOp,
    PolicyDenied,
}

/// Memory page pinning class (`Hard` forbids `SetWithVersion` overwrites).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PinClass {
    Hard,
    Soft,
    None,
}

/// Single writeback entry tracked through staging, validation, and commit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WritebackEntry {
    pub entry_id: u64,
    pub key: u64,
    pub op: WritebackOp,
    pub staged_version: u64,
    pub page_id: u64,
    pub scope_allowed: bool,
    pub schema_valid: bool,
    pub provenance_valid: bool,
    pub status: WritebackStatus,
    pub reason: Option<RejectionReason>,
}

impl WritebackEntry {
    #[must_use]
    pub const fn new_staged(
        entry_id: u64,
        key: u64,
        op: WritebackOp,
        staged_version: u64,
        page_id: u64,
    ) -> Self {
        Self {
            entry_id,
            key,
            op,
            staged_version,
            page_id,
            scope_allowed: true,
            schema_valid: true,
            provenance_valid: true,
            status: WritebackStatus::Staged,
            reason: None,
        }
    }
}

/// Transactional journal state tracking per-key committed versions, synchronized
/// hard-pinned page IDs, and dirty page bits.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct JournalState {
    committed_versions: BTreeMap<u64, u64>,
    hard_pinned_pages: BTreeSet<u64>,
    dirty_pages: BTreeSet<u64>,
}

impl JournalState {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn committed_version(&self, key: u64) -> u64 {
        self.committed_versions.get(&key).copied().unwrap_or(0)
    }

    pub fn set_committed_version(&mut self, key: u64, version: u64) {
        self.committed_versions.insert(key, version);
    }

    /// Synchronize page registration so `PinClass::Hard` propagates directly into the journal
    /// (enforcing Paper Invariant 5).
    pub fn register_page(&mut self, page_id: u64, pin: PinClass) {
        if pin == PinClass::Hard {
            self.hard_pinned_pages.insert(page_id);
        } else {
            self.hard_pinned_pages.remove(&page_id);
        }
    }

    #[must_use]
    pub fn is_hard_pinned(&self, page_id: u64) -> bool {
        self.hard_pinned_pages.contains(&page_id)
    }

    pub fn mark_dirty(&mut self, page_id: u64) {
        self.dirty_pages.insert(page_id);
    }

    #[must_use]
    pub fn is_dirty(&self, page_id: u64) -> bool {
        self.dirty_pages.contains(&page_id)
    }

    #[must_use]
    pub fn dirty_pages(&self) -> &BTreeSet<u64> {
        &self.dirty_pages
    }
}

/// Commit-time observation pairing the version observed just prior to commit with the
/// resulting entry status.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommitObservation {
    pub version_at_commit: u64,
    pub entry: WritebackEntry,
}

/// Phase 1: stage a writeback entry and mark its backing page dirty.
#[must_use]
pub fn stage_entry(state: &mut JournalState, mut entry: WritebackEntry) -> WritebackEntry {
    state.mark_dirty(entry.page_id);
    entry.status = WritebackStatus::Staged;
    entry.reason = None;
    entry
}

const fn check_non_destructive(
    entry: &WritebackEntry,
    committed_v: u64,
) -> Option<RejectionReason> {
    match entry.op {
        WritebackOp::SetWithVersion => {
            if committed_v > 0 && entry.staged_version != committed_v {
                Some(RejectionReason::DestructiveOp)
            } else {
                None
            }
        }
        WritebackOp::Append | WritebackOp::Merge => None,
    }
}

const fn check_non_destructive_strict(
    entry: &WritebackEntry,
    committed_v: u64,
) -> Option<RejectionReason> {
    match entry.op {
        WritebackOp::SetWithVersion => {
            if entry.staged_version != committed_v {
                Some(RejectionReason::DestructiveOp)
            } else {
                None
            }
        }
        WritebackOp::Append | WritebackOp::Merge => None,
    }
}

fn check_policy_safety(state: &JournalState, entry: &WritebackEntry) -> Option<RejectionReason> {
    if state.is_hard_pinned(entry.page_id) && entry.op == WritebackOp::SetWithVersion {
        Some(RejectionReason::PolicyDenied)
    } else {
        None
    }
}

/// Phase 2: validate all 5 writeback invariants (`schema`, `non_destructive`, `provenance`,
/// `scope`, and `policy_safety`). Never transitions directly to `Committed`.
#[must_use]
pub fn validate_entry(state: &JournalState, mut entry: WritebackEntry) -> WritebackEntry {
    if !entry.schema_valid {
        entry.status = WritebackStatus::Rejected;
        entry.reason = Some(RejectionReason::SchemaMismatch);
        return entry;
    }
    if let Some(reason) = check_non_destructive(&entry, state.committed_version(entry.key)) {
        entry.status = WritebackStatus::Rejected;
        entry.reason = Some(reason);
        return entry;
    }
    if !entry.provenance_valid {
        entry.status = WritebackStatus::Rejected;
        entry.reason = Some(RejectionReason::ProvenanceMissing);
        return entry;
    }
    if !entry.scope_allowed {
        entry.status = WritebackStatus::Rejected;
        entry.reason = Some(RejectionReason::ScopeDenied);
        return entry;
    }
    if let Some(reason) = check_policy_safety(state, &entry) {
        entry.status = WritebackStatus::Rejected;
        entry.reason = Some(reason);
        return entry;
    }
    entry.status = WritebackStatus::Validated;
    entry.reason = None;
    entry
}

/// Unchecked commit model (omitting commit-time OCC re-validation), retained as an oracle
/// for the batch TOCTOU stale-version race counterexample (`ClawVMVerify.commitUnchecked`).
#[must_use]
pub fn commit_unchecked(state: &mut JournalState, mut entry: WritebackEntry) -> WritebackEntry {
    if entry.status == WritebackStatus::Validated {
        let next_v = state.committed_version(entry.key) + 1;
        state.set_committed_version(entry.key, next_v);
        entry.status = WritebackStatus::Committed;
    }
    entry
}

/// Batch validate-all followed by unchecked commit-all, reproducing Finding 1 TOCTOU race.
#[must_use]
pub fn batch_commit_unchecked(
    state: &mut JournalState,
    entries: &[WritebackEntry],
) -> Vec<WritebackEntry> {
    let validated: Vec<WritebackEntry> = entries
        .iter()
        .cloned()
        .map(|e| validate_entry(state, e))
        .collect();
    validated
        .into_iter()
        .map(|e| commit_unchecked(state, e))
        .collect()
}

/// Phase 3 safe commit: re-checks strict OCC version equality and synchronized hard-pin
/// safety at commit time (`ClawVMVerify.commitSafe`).
#[must_use]
pub fn commit_safe(state: &mut JournalState, mut entry: WritebackEntry) -> WritebackEntry {
    if entry.status == WritebackStatus::Validated {
        let cur_v = state.committed_version(entry.key);
        if let Some(reason) = check_non_destructive_strict(&entry, cur_v) {
            entry.status = WritebackStatus::Rejected;
            entry.reason = Some(reason);
            return entry;
        }
        if let Some(reason) = check_policy_safety(state, &entry) {
            entry.status = WritebackStatus::Rejected;
            entry.reason = Some(reason);
            return entry;
        }
        state.set_committed_version(entry.key, cur_v + 1);
        entry.status = WritebackStatus::Committed;
    }
    entry
}

/// Safe transactional batch pipeline: validates every staged entry, commits sequentially
/// with commit-time OCC re-validation, and clears dirty bits strictly for pages whose
/// entries all committed cleanly (preserving `dirty = true` on every rejected page).
#[must_use]
pub fn commit_batch_safe(
    state: &mut JournalState,
    entries: &[WritebackEntry],
) -> Vec<CommitObservation> {
    let validated: Vec<WritebackEntry> = entries
        .iter()
        .cloned()
        .map(|e| validate_entry(state, e))
        .collect();

    let mut out = Vec::with_capacity(validated.len());
    let mut committed_pages = BTreeSet::new();
    let mut rejected_or_uncommitted_pages = BTreeSet::new();

    for entry in validated {
        let v_at_commit = state.committed_version(entry.key);
        let after = commit_safe(state, entry);
        if after.status == WritebackStatus::Committed {
            committed_pages.insert(after.page_id);
        } else {
            rejected_or_uncommitted_pages.insert(after.page_id);
        }
        out.push(CommitObservation {
            version_at_commit: v_at_commit,
            entry: after,
        });
    }

    let safe_to_clear: Vec<u64> = committed_pages
        .difference(&rejected_or_uncommitted_pages)
        .copied()
        .collect();
    clear_committed_dirty(state, &safe_to_clear);

    out
}

/// Buggy indiscriminate dirty clear (`ClawVMVerify.clearAllDirty`), retained for regression testing.
pub fn clear_all_dirty(state: &mut JournalState, page_ids: &[u64]) {
    for &pid in page_ids {
        state.dirty_pages.remove(&pid);
    }
}

/// Selective dirty clear preserving `dirty = true` on every page not in `committed_pids`.
pub fn clear_committed_dirty(state: &mut JournalState, committed_pids: &[u64]) {
    for &pid in committed_pids {
        state.dirty_pages.remove(&pid);
    }
}

/// Phase-2 memory representation tier (`ClawVMVerify.RepLevel`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RepLevel {
    None,
    Pointer,
    Structured,
    Compressed,
    Full,
}

impl RepLevel {
    #[must_use]
    pub const fn rank(self) -> usize {
        match self {
            Self::None => 0,
            Self::Pointer => 1,
            Self::Structured => 2,
            Self::Compressed => 3,
            Self::Full => 4,
        }
    }

    #[must_use]
    pub const fn next(self) -> Option<Self> {
        match self {
            Self::None => Some(Self::Pointer),
            Self::Pointer => Some(Self::Structured),
            Self::Structured => Some(Self::Compressed),
            Self::Compressed => Some(Self::Full),
            Self::Full => None,
        }
    }
}

/// Monotone token cost ladder and utility weight for one dirty/candidate page.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PageCost {
    pub page_id: u64,
    pub dirty: bool,
    pub tokens_pointer: u64,
    pub tokens_structured: u64,
    pub tokens_compressed: u64,
    pub tokens_full: u64,
    pub utility: u64,
}

impl PageCost {
    #[must_use]
    pub const fn cost(self, level: RepLevel) -> u64 {
        match level {
            RepLevel::None => 0,
            RepLevel::Pointer => self.tokens_pointer,
            RepLevel::Structured => self.tokens_structured,
            RepLevel::Compressed => self.tokens_compressed,
            RepLevel::Full => self.tokens_full,
        }
    }
}

/// Pre-sorted single transition candidate (`ClawVMVerify.UpgradeStep`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UpgradeStep {
    pub target: RepLevel,
    pub delta: u64,
}

/// Pre-sorted single-pass loop (`ClawVMVerify.applyOnePass`) demonstrating dropped feasible upgrades.
#[must_use]
pub fn apply_one_pass(
    mut cur: RepLevel,
    mut budget_left: u64,
    steps: &[UpgradeStep],
) -> (RepLevel, u64) {
    for s in steps {
        if cur.next() == Some(s.target) && s.delta <= budget_left {
            cur = s.target;
            budget_left -= s.delta;
        }
    }
    (cur, budget_left)
}

/// Single-page frontier upgrade loop (`ClawVMVerify.applyFrontierSteps`), guaranteed never to
/// exceed `budget_left` and never to skip feasible intermediate tiers.
#[must_use]
pub const fn apply_frontier_steps(
    page: PageCost,
    mut fuel: usize,
    mut cur: RepLevel,
    mut budget_left: u64,
) -> (RepLevel, u64) {
    while fuel > 0 {
        fuel -= 1;
        let Some(nxt) = cur.next() else {
            break;
        };
        let delta = page.cost(nxt).saturating_sub(page.cost(cur));
        if delta <= budget_left {
            cur = nxt;
            budget_left -= delta;
        } else {
            break;
        }
    }
    (cur, budget_left)
}

/// Multi-page Phase-2 dirty-block frontier selector: prioritizes dirty blocks and highest
/// marginal `utility / max(1, delta_tokens)` using exact cross-multiplied `u128` comparisons
/// without floating-point drift, returning `(selected_levels, remaining_budget)`.
#[must_use]
pub fn select_dirty_blocks(pages: &[PageCost], mut budget_left: u64) -> (Vec<RepLevel>, u64) {
    let mut levels = vec![RepLevel::None; pages.len()];

    loop {
        let mut best: Option<(usize, RepLevel, u64)> = None;

        for (idx, page) in pages.iter().enumerate() {
            let cur = levels[idx];
            let Some(nxt) = cur.next() else {
                continue;
            };
            let delta = page.cost(nxt).saturating_sub(page.cost(cur));
            if delta > budget_left {
                continue;
            }

            let replace = match best {
                None => true,
                Some((best_idx, _, best_delta)) => {
                    let best_page = &pages[best_idx];
                    // Dirty blocks get strict priority at equal or positive utility;
                    // compare utility / max(1, delta) via cross-multiplication.
                    if page.dirty != best_page.dirty {
                        page.dirty
                    } else {
                        let lhs = u128::from(page.utility) * u128::from(best_delta.max(1));
                        let rhs = u128::from(best_page.utility) * u128::from(delta.max(1));
                        lhs > rhs || (lhs == rhs && page.page_id < best_page.page_id)
                    }
                }
            };

            if replace {
                best = Some((idx, nxt, delta));
            }
        }

        let Some((chosen_idx, target_level, delta)) = best else {
            break;
        };
        levels[chosen_idx] = target_level;
        budget_left -= delta;
    }

    (levels, budget_left)
}

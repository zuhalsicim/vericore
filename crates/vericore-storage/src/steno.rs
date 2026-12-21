// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Oxide `steno` distributed saga node event-log replay, monotonic unwinding invariants,
//! and DAG parent/child recovery validation mirroring `StenoAudit`.

/// Saga node event kind mirroring `SagaNodeEventKind` (`src/saga_log.rs:127-134`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EventKind {
    Started,
    Succeeded,
    Failed,
    UndoStarted,
    UndoFinished,
    UndoFailed,
}

impl EventKind {
    pub const ALL: [Self; 6] = [
        Self::Started,
        Self::Succeeded,
        Self::Failed,
        Self::UndoStarted,
        Self::UndoFinished,
        Self::UndoFailed,
    ];

    /// Declaration-order rank (`0..=5`) matching `#[derive(Ord)]`.
    #[must_use]
    pub const fn rank(self) -> usize {
        match self {
            Self::Started => 0,
            Self::Succeeded => 1,
            Self::Failed => 2,
            Self::UndoStarted => 3,
            Self::UndoFinished => 4,
            Self::UndoFailed => 5,
        }
    }
}

/// Saga node load status mirroring `SagaNodeLoadStatus` (`src/saga_log.rs:147-162`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoadStatus {
    NeverStarted,
    Started,
    Succeeded,
    Failed,
    UndoStarted,
    UndoFinished,
    UndoFailed,
}

impl LoadStatus {
    pub const ALL: [Self; 7] = [
        Self::NeverStarted,
        Self::Started,
        Self::Succeeded,
        Self::Failed,
        Self::UndoStarted,
        Self::UndoFinished,
        Self::UndoFailed,
    ];
}

/// Transition function mirroring `SagaNodeLoadStatus::next_status` (`src/saga_log.rs:166-198`).
#[must_use]
pub const fn next_status(status: LoadStatus, event: EventKind) -> Option<LoadStatus> {
    match (status, event) {
        (LoadStatus::NeverStarted, EventKind::Started) => Some(LoadStatus::Started),
        (LoadStatus::Started, EventKind::Succeeded) => Some(LoadStatus::Succeeded),
        (LoadStatus::Started, EventKind::Failed) => Some(LoadStatus::Failed),
        (LoadStatus::Succeeded, EventKind::UndoStarted) => Some(LoadStatus::UndoStarted),
        (LoadStatus::UndoStarted, EventKind::UndoFinished) => Some(LoadStatus::UndoFinished),
        (LoadStatus::UndoStarted, EventKind::UndoFailed) => Some(LoadStatus::UndoFailed),
        _ => None,
    }
}

/// Mirrors the `self.unwinding = true` match arm in `SagaLog::record` (`src/saga_log.rs:263-270`).
#[must_use]
pub const fn sets_unwinding(status: LoadStatus) -> bool {
    matches!(
        status,
        LoadStatus::Failed | LoadStatus::UndoStarted | LoadStatus::UndoFinished
    )
}

/// Returns `true` for every status belonging to the unwinding phase (including `UndoFailed`).
#[must_use]
pub const fn is_unwinding_status(status: LoadStatus) -> bool {
    matches!(
        status,
        LoadStatus::Failed
            | LoadStatus::UndoStarted
            | LoadStatus::UndoFinished
            | LoadStatus::UndoFailed
    )
}

/// Replay a sequence of events starting from `(status, unwinding)`.
#[must_use]
pub fn replay_from(
    mut status: LoadStatus,
    mut unwinding: bool,
    events: &[EventKind],
) -> Option<(LoadStatus, bool)> {
    for &ev in events {
        let next = next_status(status, ev)?;
        unwinding = unwinding || sets_unwinding(next);
        status = next;
    }
    Some((status, unwinding))
}

/// Replay a single saga node's event trace from `(NeverStarted, false)`.
#[must_use]
pub fn replay_saga_node(events: &[EventKind]) -> Option<(LoadStatus, bool)> {
    replay_from(LoadStatus::NeverStarted, false, events)
}

/// Sort events by `EventKind::rank`, mirroring `SagaLog::new_recover` (`events.sort_by_key(kind)`).
#[must_use]
pub fn sort_events_by_rank(events: &[EventKind]) -> Vec<EventKind> {
    let mut sorted = events.to_vec();
    sorted.sort_by_key(|e| e.rank());
    sorted
}

/// DAG parent/child recovery validation mirroring `recovery_validate_parent`
/// (`src/saga_exec.rs:2194-2262`).
#[must_use]
pub const fn recovery_validate_parent(parent_status: LoadStatus, child_status: LoadStatus) -> bool {
    match child_status {
        LoadStatus::Started
        | LoadStatus::Succeeded
        | LoadStatus::UndoStarted
        | LoadStatus::UndoFailed => matches!(parent_status, LoadStatus::Succeeded),
        LoadStatus::Failed | LoadStatus::UndoFinished => matches!(
            parent_status,
            LoadStatus::Succeeded
                | LoadStatus::UndoStarted
                | LoadStatus::UndoFinished
                | LoadStatus::UndoFailed
        ),
        LoadStatus::NeverStarted => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clawvm::*;

    #[test]
    fn exhaustive_steno_replay_up_to_length_5_and_dag_recovery_49_pairs() {
        let mut valid_count = 0usize;
        let mut trace = Vec::with_capacity(5);

        fn dfs(trace: &mut Vec<EventKind>, max_len: usize, valid_count: &mut usize) {
            if let Some((status, unwinding)) = replay_saga_node(trace) {
                *valid_count += 1;
                // Theorem 6: maximum valid trace length is 4.
                assert!(trace.len() <= 4, "valid trace exceeded length 4: {trace:?}");

                // Theorem 4 & 5: every valid trace is strictly sorted by rank, so sort preserves replay.
                for pair in trace.windows(2) {
                    assert!(pair[0].rank() < pair[1].rank());
                }
                let sorted = sort_events_by_rank(trace);
                assert_eq!(sorted, *trace);
                assert_eq!(replay_saga_node(&sorted), Some((status, unwinding)));

                // Theorem 7 & 8: unwinding monotonicity and UndoFailed -> unwinding == true.
                if is_unwinding_status(status) {
                    assert!(unwinding, "unwinding status {status:?} had unwinding=false");
                }
                if let Some((_, u_forced)) = replay_from(LoadStatus::NeverStarted, true, trace) {
                    assert!(u_forced);
                }
            }

            if trace.len() == max_len {
                return;
            }
            for ev in EventKind::ALL {
                trace.push(ev);
                dfs(trace, max_len, valid_count);
                trace.pop();
            }
        }

        dfs(&mut trace, 5, &mut valid_count);
        // Exact reachable valid traces of a single Steno node:
        // [] -> NeverStarted
        // [Started] -> Started
        // [Started, Succeeded] -> Succeeded
        // [Started, Failed] -> Failed
        // [Started, Succeeded, UndoStarted] -> UndoStarted
        // [Started, Succeeded, UndoStarted, UndoFinished] -> UndoFinished
        // [Started, Succeeded, UndoStarted, UndoFailed] -> UndoFailed
        assert_eq!(valid_count, 7);

        // Exhaustive check of all 7 x 7 = 49 (parent, child) DAG recovery combinations.
        for parent in LoadStatus::ALL {
            assert!(recovery_validate_parent(parent, LoadStatus::NeverStarted));
            for child in LoadStatus::ALL {
                let ok = recovery_validate_parent(parent, child);
                if matches!(
                    child,
                    LoadStatus::Started
                        | LoadStatus::Succeeded
                        | LoadStatus::UndoStarted
                        | LoadStatus::UndoFailed
                ) {
                    assert_eq!(ok, parent == LoadStatus::Succeeded);
                }
                if matches!(
                    parent,
                    LoadStatus::UndoStarted | LoadStatus::UndoFinished | LoadStatus::UndoFailed
                ) && ok
                {
                    assert!(matches!(
                        child,
                        LoadStatus::NeverStarted | LoadStatus::Failed | LoadStatus::UndoFinished
                    ));
                }
                if matches!(
                    parent,
                    LoadStatus::NeverStarted | LoadStatus::Started | LoadStatus::Failed
                ) && ok
                {
                    assert_eq!(child, LoadStatus::NeverStarted);
                }
            }
        }
    }

    #[test]
    fn clawvm_reproduces_counterexamples_and_verifies_safe_3_phase_fixes() {
        // Finding 1: batch TOCTOU stale-version race vs commit_batch_safe OCC re-check.
        let e1 = WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10);
        let e2 = WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11);

        let mut buggy = JournalState::new();
        buggy.set_committed_version(0, 1);
        let out_buggy = batch_commit_unchecked(&mut buggy, &[e1.clone(), e2.clone()]);
        assert_eq!(buggy.committed_version(0), 3);
        assert!(out_buggy
            .iter()
            .all(|e| e.status == WritebackStatus::Committed));

        let mut safe = JournalState::new();
        safe.set_committed_version(0, 1);
        let s1 = stage_entry(&mut safe, e1);
        let s2 = stage_entry(&mut safe, e2);
        let out_safe = commit_batch_safe(&mut safe, &[s1, s2]);
        assert_eq!(safe.committed_version(0), 2);
        assert_eq!(out_safe[0].entry.status, WritebackStatus::Committed);
        assert_eq!(out_safe[1].entry.status, WritebackStatus::Rejected);
        assert_eq!(
            out_safe[1].entry.reason,
            Some(RejectionReason::DestructiveOp)
        );
        // Page 10 committed cleanly -> dirty cleared; Page 11 rejected -> dirty preserved!
        assert!(!safe.is_dirty(10));
        assert!(safe.is_dirty(11));

        // Finding 2: Hard-pin synchronization enforces PolicyDenied.
        safe.register_page(42, PinClass::Hard);
        let pinned = stage_entry(
            &mut safe,
            WritebackEntry::new_staged(3, 9, WritebackOp::SetWithVersion, 0, 42),
        );
        let out_pin = commit_batch_safe(&mut safe, &[pinned]);
        assert_eq!(out_pin[0].entry.status, WritebackStatus::Rejected);
        assert_eq!(out_pin[0].entry.reason, Some(RejectionReason::PolicyDenied));
        assert!(safe.is_dirty(42));

        // Finding 4: Phase-2 selector frontier upgrade reaches Structured where pre-sort stalls at Pointer.
        let page = PageCost {
            page_id: 1,
            dirty: true,
            tokens_pointer: 50,
            tokens_structured: 60,
            tokens_compressed: 120,
            tokens_full: 200,
            utility: 10,
        };
        let buggy_steps = [
            UpgradeStep {
                target: RepLevel::Structured,
                delta: 10,
            },
            UpgradeStep {
                target: RepLevel::Pointer,
                delta: 50,
            },
            UpgradeStep {
                target: RepLevel::Compressed,
                delta: 60,
            },
            UpgradeStep {
                target: RepLevel::Full,
                delta: 80,
            },
        ];
        assert_eq!(
            apply_one_pass(RepLevel::None, 60, &buggy_steps),
            (RepLevel::Pointer, 10)
        );
        assert_eq!(
            apply_frontier_steps(page, 4, RepLevel::None, 60),
            (RepLevel::Structured, 0)
        );
        let (multi_levels, rem) = select_dirty_blocks(&[page], 60);
        assert_eq!(multi_levels, vec![RepLevel::Structured]);
        assert_eq!(rem, 0);
    }

    #[test]
    fn randomized_differential_clawvm_batches_and_selector_budget_safety() {
        let mut seed = 0x2026_1219_570A_9E01u64;
        let mut next_u64 = || {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };

        for trial in 0..400u64 {
            let mut st = JournalState::new();
            for k in 0..4 {
                st.set_committed_version(k, next_u64() % 3);
            }
            for p in 0..6 {
                if next_u64().is_multiple_of(4) {
                    st.register_page(p, PinClass::Hard);
                }
            }

            let batch_len = ((next_u64() % 8) + 1) as usize;
            let mut batch = Vec::with_capacity(batch_len);
            for i in 0..batch_len {
                let op = match next_u64() % 3 {
                    0 => WritebackOp::Append,
                    1 => WritebackOp::Merge,
                    _ => WritebackOp::SetWithVersion,
                };
                let mut e = WritebackEntry::new_staged(
                    trial * 16 + i as u64,
                    next_u64() % 4,
                    op,
                    next_u64() % 4,
                    next_u64() % 6,
                );
                e.schema_valid = !next_u64().is_multiple_of(7);
                e.provenance_valid = !next_u64().is_multiple_of(11);
                e.scope_allowed = !next_u64().is_multiple_of(13);
                batch.push(stage_entry(&mut st, e));
            }

            let obs = commit_batch_safe(&mut st, &batch);
            for item in &obs {
                if item.entry.status == WritebackStatus::Committed {
                    if item.entry.op == WritebackOp::SetWithVersion {
                        assert_eq!(item.entry.staged_version, item.version_at_commit);
                        assert!(!st.is_hard_pinned(item.entry.page_id));
                    }
                    assert!(
                        item.entry.schema_valid
                            && item.entry.provenance_valid
                            && item.entry.scope_allowed
                    );
                } else {
                    assert_eq!(item.entry.status, WritebackStatus::Rejected);
                    assert!(st.is_dirty(item.entry.page_id));
                }
            }

            // Selector budget conservation test
            let mut pages = Vec::with_capacity(5);
            for p in 0..5u64 {
                let c1 = (next_u64() % 30) + 5;
                let c2 = c1 + (next_u64() % 30) + 1;
                let c3 = c2 + (next_u64() % 40) + 1;
                let c4 = c3 + (next_u64() % 50) + 1;
                pages.push(PageCost {
                    page_id: p,
                    dirty: next_u64().is_multiple_of(2),
                    tokens_pointer: c1,
                    tokens_structured: c2,
                    tokens_compressed: c3,
                    tokens_full: c4,
                    utility: (next_u64() % 25) + 1,
                });
            }
            let budget = next_u64() % 250;
            let (selected, rem) = select_dirty_blocks(&pages, budget);
            let spent: u64 = pages
                .iter()
                .zip(&selected)
                .map(|(pg, &lvl)| pg.cost(lvl))
                .sum();
            assert_eq!(spent + rem, budget);
        }
    }
}

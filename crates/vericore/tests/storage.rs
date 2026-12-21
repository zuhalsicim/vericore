// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::storage::{
    commit_batch_safe, replay_saga_node, sort_events_by_rank, stage_entry, EventKind, JournalState,
    LoadStatus, WritebackEntry, WritebackOp, WritebackStatus,
};

#[test]
fn umbrella_storage_occ_writeback_and_steno_saga_convergence() {
    let mut journal = JournalState::new();
    journal.set_committed_version(0, 5);
    let first = stage_entry(
        &mut journal,
        WritebackEntry::new_staged(100, 0, WritebackOp::SetWithVersion, 5, 42),
    );
    let stale = stage_entry(
        &mut journal,
        WritebackEntry::new_staged(101, 0, WritebackOp::SetWithVersion, 5, 43),
    );
    let results = commit_batch_safe(&mut journal, &[first, stale]);
    assert_eq!(results[0].entry.status, WritebackStatus::Committed);
    assert_eq!(results[1].entry.status, WritebackStatus::Rejected);
    assert!(!journal.is_dirty(42));
    assert!(journal.is_dirty(43));

    let ordered = [
        EventKind::Started,
        EventKind::Succeeded,
        EventKind::UndoStarted,
        EventKind::UndoFailed,
    ];
    let shuffled = [ordered[3], ordered[1], ordered[0], ordered[2]];
    let s1 = replay_saga_node(&ordered);
    let s2 = replay_saga_node(&sort_events_by_rank(&shuffled));
    assert_eq!(s1, s2);
    assert_eq!(s1, Some((LoadStatus::UndoFailed, true)));
}

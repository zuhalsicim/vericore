// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Unified storage and distributed state-machine verification primitives combining:
//! - `ClawVMVerify`: 3-phase transactional OCC writeback protocol, selective dirty-bit
//!   clearing, and Phase-2 frontier representation selector.
//! - `StenoAudit`: Oxide `steno` saga node event-log replay, monotonic unwinding
//!   invariants, and DAG parent/child recovery validation.

pub mod clawvm;
pub mod steno;

pub use clawvm::{
    apply_frontier_steps, apply_one_pass, batch_commit_unchecked, clear_all_dirty,
    clear_committed_dirty, commit_batch_safe, commit_safe, commit_unchecked, select_dirty_blocks,
    stage_entry, validate_entry, CommitObservation, JournalState, PageCost, PinClass,
    RejectionReason, RepLevel, UpgradeStep, WritebackEntry, WritebackOp, WritebackStatus,
};
pub use steno::{
    is_unwinding_status, next_status, recovery_validate_parent, replay_from, replay_saga_node,
    sets_unwinding, sort_events_by_rank, EventKind, LoadStatus,
};

// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Multi-agent MCP information-flow control, monotone capability attenuation, and archive
//! path/symlink escape hardening mirroring `DelegatedMcpIfc` (`delegated-mcp-ifc-lean4`)
//! and `SonarSource/sonar-scanner-cargo#83`.

pub mod archive_path;
pub mod delegation;
pub mod lattice;

pub use archive_path::{validate_archive_entry_path, ArchivePathError};
pub use delegation::{
    standard_mcp_policy, DeniedReason, Event, HumanResponse, MonitorState, SessionState, Verdict,
};
pub use lattice::{
    glob_match, Cap, CapSet, ConfLabel, Impact, Policy, PolicyRule, ResourceLabelRule, RuleEffect,
    ToolCall,
};

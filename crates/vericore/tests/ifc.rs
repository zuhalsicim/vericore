// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::ifc::{
    standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
    DeniedReason, Event, HumanResponse, MonitorState, ToolCall, Verdict,
};

#[test]
fn umbrella_ifc_subagent_taint_propagation_and_archive_symlink_escape() {
    let policy = standard_mcp_policy();
    let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::OpenIssue]);
    let mut monitor = MonitorState::init(0, ConfLabel::Public, false, root_caps);

    assert_eq!(
        monitor.step(
            &policy,
            &Event::SpawnChild {
                parent_id: 0,
                child_id: 1,
                attenuated_caps: CapSet::ALL_STANDARD,
            },
            HumanResponse::NoApproval,
        ),
        Verdict::Allowed
    );
    assert_eq!(
        monitor.step(
            &policy,
            &Event::ToolCall {
                session_id: 1,
                call: ToolCall::new("vault", "read_token", "secrets/prod_key"),
            },
            HumanResponse::NoApproval,
        ),
        Verdict::Allowed
    );
    assert_eq!(
        monitor.step(
            &policy,
            &Event::ReturnChild { child_id: 1 },
            HumanResponse::NoApproval,
        ),
        Verdict::Allowed
    );

    let exfil = Event::ToolCall {
        session_id: 0,
        call: ToolCall::new("github", "open_issue", "public/exfil"),
    };
    assert_eq!(
        monitor.step(&policy, &exfil, HumanResponse::Approve),
        Verdict::Denied(DeniedReason::LatticeViolation)
    );

    assert_eq!(
        validate_archive_entry_path("nested/link", Some("../../etc/passwd")),
        Err(ArchivePathError::SymlinkTargetEscapesRoot)
    );
    assert!(validate_archive_entry_path("nested/link", Some("../readme.txt")).is_ok());
}

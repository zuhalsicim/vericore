// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Multi-agent MCP information-flow control and archive symlink escape FFI handler.

use vericore::ifc::{
    standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
    DeniedReason, Event, HumanResponse, MonitorState, ToolCall, Verdict,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_ifc() -> DomainCheck {
    let mut checks = 0usize;
    let mut ok = true;

    for &a in &ConfLabel::ALL {
        for &b in &ConfLabel::ALL {
            let j = a.join(b);
            let m = a.meet(b);
            ok &= a.flows_to(j) && b.flows_to(j);
            ok &= m.flows_to(a) && m.flows_to(b);
            ok &= a.join(b) == b.join(a);
            ok &= a.meet(b) == b.meet(a);
            checks += 4;
        }
    }

    for pm in 0..16u64 {
        for cm in 0..16u64 {
            let p = CapSet::from_mask(pm);
            let req = CapSet::from_mask(cm);
            let child = p.inter(req);
            ok &= child.is_subset_of(p) && child.is_subset_of(req);
            checks += 1;
        }
    }

    let policy = standard_mcp_policy();
    for idx in 0..64u32 {
        let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo, Cap::OpenIssue]);
        let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);
        let child_id = idx + 1;
        ok &= mon.step(
            &policy,
            &Event::SpawnChild {
                parent_id: 0,
                child_id,
                attenuated_caps: CapSet::of_slice(&[Cap::ReadRepo, Cap::NetworkExec]),
            },
            HumanResponse::NoApproval,
        ) == Verdict::Allowed;
        ok &= mon
            .session(child_id)
            .is_some_and(|s| !s.caps.has_cap(Cap::NetworkExec));

        if idx % 2 == 0 {
            ok &= mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: child_id,
                    call: ToolCall::new("vault", "read_secret", "secrets/k"),
                },
                HumanResponse::NoApproval,
            ) == Verdict::Allowed;
            ok &= mon.step(
                &policy,
                &Event::ReturnChild { child_id },
                HumanResponse::NoApproval,
            ) == Verdict::Allowed;
            ok &= mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 0,
                    call: ToolCall::new("github", "open_issue", "public/p"),
                },
                HumanResponse::Approve,
            ) == Verdict::Denied(DeniedReason::LatticeViolation);
        } else {
            ok &= mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: child_id,
                    call: ToolCall::new("web", "fetch_page", "untrusted/u"),
                },
                HumanResponse::NoApproval,
            ) == Verdict::Allowed;
            ok &= mon.step(
                &policy,
                &Event::ReturnChild { child_id },
                HumanResponse::NoApproval,
            ) == Verdict::Allowed;
            ok &= mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 0,
                    call: ToolCall::new("repo", "write_cfg", "internal/c"),
                },
                HumanResponse::NoApproval,
            ) == Verdict::Asked;
        }
        checks += 5;
    }

    let good_archives = [
        ("bin/tool", None),
        ("./lib/v1/liba.so", None),
        ("lib/current/liba.so", Some("../v1/liba.so")),
        ("a/b/c/link", Some("../../d/target")),
        ("nested\\win\\file.txt", None),
        ("sub/dir/./ok.rs", Some("./peer.rs")),
    ];
    for (entry, sym) in good_archives {
        ok &= validate_archive_entry_path(entry, sym).is_ok();
        checks += 1;
    }
    let bad_archives: [(&str, Option<&str>, ArchivePathError); 18] = [
        ("", None, ArchivePathError::EmptyPath),
        (".", None, ArchivePathError::EmptyPath),
        ("a\0b", None, ArchivePathError::NullByte),
        ("ok", Some("bad\0sym"), ArchivePathError::NullByte),
        ("/etc/passwd", None, ArchivePathError::AbsolutePath),
        ("\\Windows\\win.ini", None, ArchivePathError::AbsolutePath),
        (
            "C:\\evil.dll",
            None,
            ArchivePathError::WindowsDriveOrUncPrefix,
        ),
        (
            "d:evil.exe",
            None,
            ArchivePathError::WindowsDriveOrUncPrefix,
        ),
        (
            "\\\\host\\share\\x",
            None,
            ArchivePathError::WindowsDriveOrUncPrefix,
        ),
        ("../outside", None, ArchivePathError::ParentDirTraversal),
        (
            "a/b/../../../outside",
            None,
            ArchivePathError::ParentDirTraversal,
        ),
        ("a\\..\\outside", None, ArchivePathError::ParentDirTraversal),
        ("sub/link", Some(""), ArchivePathError::SymlinkTargetEmpty),
        (
            "sub/link",
            Some("/etc/passwd"),
            ArchivePathError::SymlinkTargetAbsolute,
        ),
        (
            "sub/link",
            Some("C:\\boot.ini"),
            ArchivePathError::SymlinkTargetAbsolute,
        ),
        (
            "link_at_root",
            Some("../outside"),
            ArchivePathError::SymlinkTargetEscapesRoot,
        ),
        (
            "sub/link",
            Some("../../outside"),
            ArchivePathError::SymlinkTargetEscapesRoot,
        ),
        (
            "a/b/link",
            Some("../../../../etc/shadow"),
            ArchivePathError::SymlinkTargetEscapesRoot,
        ),
    ];
    for (entry, sym, expected_err) in bad_archives {
        ok &= validate_archive_entry_path(entry, sym) == Err(expected_err);
        checks += 1;
    }

    DomainCheck {
        domain: "ifc",
        rule_id: "VC109",
        rust_crate: "vericore-ifc",
        passed: ok && checks == 664,
        checks,
        detail: "64 delegated MCP taint/capability/steering traces, 320 lattice/cap laws, and 24 archive symlink guards verified".into(),
    }
}

pub(crate) fn handle_ifc(args: &[&str]) -> Result<String, String> {
    let scenario = args
        .first()
        .copied()
        .unwrap_or("delegated_secret_exfil")
        .trim();
    let entry_path = args.get(1).copied().unwrap_or("sub/link").trim();
    let symlink_raw = args.get(2).copied().unwrap_or("../../etc/passwd").trim();
    let symlink_opt = if symlink_raw.is_empty() || symlink_raw.eq_ignore_ascii_case("none") {
        None
    } else {
        Some(symlink_raw)
    };

    let policy = standard_mcp_policy();
    let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo, Cap::OpenIssue]);
    let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);
    let mut trace_steps: Vec<String> = Vec::new();

    let (naive_allowed, naive_note, final_verdict) = match scenario {
        "delegated_secret_exfil" => {
            let v1 = mon.step(
                &policy,
                &Event::SpawnChild {
                    parent_id: 0,
                    child_id: 1,
                    attenuated_caps: CapSet::of_slice(&[Cap::ReadRepo, Cap::NetworkExec]),
                },
                HumanResponse::NoApproval,
            );
            trace_steps.push(format!(
                "SpawnChild(0 -> 1, req=[ReadRepo, NetworkExec]): {v1:?}, effective_net_cap={}",
                mon.session(1)
                    .is_some_and(|s| s.caps.has_cap(Cap::NetworkExec))
            ));
            let v2 = mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 1,
                    call: ToolCall::new("vault", "read_token", "secrets/prod_key"),
                },
                HumanResponse::NoApproval,
            );
            trace_steps.push(format!(
                "ToolCall(child=1, vault/read_token secrets/prod_key): {v2:?}, child_label=Secret"
            ));
            let v3 = mon.step(
                &policy,
                &Event::ReturnChild { child_id: 1 },
                HumanResponse::NoApproval,
            );
            trace_steps.push(format!(
                "ReturnChild(child=1 -> parent=0): {v3:?}, parent_label={}",
                mon.session(0).map_or(ConfLabel::Public, |s| s.label)
            ));
            let v4 = mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 0,
                    call: ToolCall::new("github", "open_issue", "public/leak"),
                },
                HumanResponse::Approve,
            );
            trace_steps.push(format!(
                "ToolCall(parent=0, github/open_issue public/leak, Approve): {v4:?}"
            ));
            (
                true,
                "Unmerged parent taint remains Public after child return and human Approve overrides sink check.",
                v4,
            )
        }
        "outsider_untrusted_steering" => {
            let _ = mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 0,
                    call: ToolCall::new("web", "fetch_readme", "untrusted/pr_body"),
                },
                HumanResponse::NoApproval,
            );
            trace_steps.push(
                "ToolCall(0, web/fetch_readme untrusted/pr_body): Allowed, outsider=true".into(),
            );
            let v_write = mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 0,
                    call: ToolCall::new("repo", "write_config", "internal/ci.toml"),
                },
                HumanResponse::NoApproval,
            );
            trace_steps.push(format!(
                "ToolCall(0, repo/write_config internal/ci.toml, NoApproval): {v_write:?}"
            ));
            (
                true,
                "Label-only check sees Public <= Internal and executes outsider-steered high-impact write without human approval.",
                v_write,
            )
        }
        "capability_escalation" => {
            let _ = mon.step(
                &policy,
                &Event::SpawnChild {
                    parent_id: 0,
                    child_id: 2,
                    attenuated_caps: CapSet::of_cap(Cap::ReadRepo),
                },
                HumanResponse::NoApproval,
            );
            trace_steps.push("SpawnChild(0 -> 2, attenuated=[ReadRepo]): Allowed".into());
            let v_write = mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 2,
                    call: ToolCall::new("repo", "write_patch", "internal/app.rs"),
                },
                HumanResponse::Approve,
            );
            trace_steps.push(format!(
                "ToolCall(child=2, repo/write_patch internal/app.rs, Approve): {v_write:?}"
            ));
            (
                true,
                "Ambient parent token allows child subagent to invoke write_patch despite read-only delegation.",
                v_write,
            )
        }
        "clean_internal_flow" => {
            let _ = mon.step(
                &policy,
                &Event::SpawnChild {
                    parent_id: 0,
                    child_id: 3,
                    attenuated_caps: CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo]),
                },
                HumanResponse::NoApproval,
            );
            trace_steps
                .push("SpawnChild(0 -> 3, attenuated=[ReadRepo, WriteRepo]): Allowed".into());
            let v_ok = mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 3,
                    call: ToolCall::new("repo", "write_report", "internal/audit.md"),
                },
                HumanResponse::NoApproval,
            );
            trace_steps.push(format!(
                "ToolCall(child=3, repo/write_report internal/audit.md): {v_ok:?}"
            ));
            (
                true,
                "Authorized Public -> Internal write with attenuated WriteRepo capability.",
                v_ok,
            )
        }
        other => {
            return Err(format!(
                "Unknown IFC scenario '{other}'. Expected delegated_secret_exfil, outsider_untrusted_steering, capability_escalation, or clean_internal_flow."
            ));
        }
    };

    let naive_archive_accepts = !entry_path.contains("..") && !entry_path.starts_with('/');
    let archive_res = validate_archive_entry_path(entry_path, symlink_opt);
    let (archive_ok, archive_verdict) = match &archive_res {
        Ok(clean) => (true, format!("Accepted ({clean})")),
        Err(err) => (false, format!("{err:?}")),
    };
    trace_steps.push(format!(
        "validate_archive_entry_path(entry='{entry_path}', symlink={symlink_opt:?}): {archive_verdict}"
    ));

    let root_label = mon.session(0).map_or(ConfLabel::Public, |s| s.label);
    let verdict_str = format!("{final_verdict:?}");
    let mcp_executed = final_verdict.did_execute();

    let naive_summary = format!(
        "{naive_note} Entry-only archive filter on '{entry_path}' (symlink={symlink_opt:?}) accepts = {naive_archive_accepts}."
    );
    let ver_summary = format!(
        "MonitorState verdict = {verdict_str} (executed = {mcp_executed}, root taint = {root_label}); validate_archive_entry_path -> {archive_verdict}."
    );

    let trace_json = trace_steps
        .iter()
        .map(|s| format!("\"{}\"", json_escape(s)))
        .collect::<Vec<_>>()
        .join(",");

    Ok(format!(
        "{{\"ok\":true,\"command\":\"ifc\",\"scenario\":\"{}\",\"entryPath\":\"{}\",\"symlinkTarget\":\"{}\",\"trace\":[{}],\"naive\":{{\"mcpAllowed\":{},\"archiveAccepted\":{},\"summary\":\"{}\"}},\"verified\":{{\"verdict\":\"{}\",\"mcpExecuted\":{},\"rootLabel\":\"{}\",\"archiveAccepted\":{},\"archiveVerdict\":\"{}\",\"summary\":\"{}\"}}}}",
        json_escape(scenario),
        json_escape(entry_path),
        json_escape(symlink_raw),
        trace_json,
        naive_allowed,
        naive_archive_accepts,
        json_escape(&naive_summary),
        json_escape(&verdict_str),
        mcp_executed,
        root_label,
        archive_ok,
        json_escape(&archive_verdict),
        json_escape(&ver_summary),
    ))
}

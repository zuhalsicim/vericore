// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Deterministic differential self-tests for formal and security domains
//! (`prob`, `sql`, `circuit`, `ifc`, `cps`).

use std::time::Instant;

use vericore_circuit::{
    cancel_self_inverse_pass, circuits_truth_table_equivalent, is_circuit_well_formed, wires_mask,
    Gate,
};
use vericore_cps::{
    check_whitney_jamming_margin, eval_quadratic_form, verify_pd_ldlt, verify_psd_ldlt,
    LdltOutcome, QRat, ShieldSpec, Wrench,
};
use vericore_ifc::{
    standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
    DeniedReason, Event, HumanResponse, MonitorState, ToolCall, Verdict,
};

use crate::self_test::SelfTestResult;

pub(crate) fn self_test_circuit() -> SelfTestResult {
    let start = Instant::now();
    let mut seed = 0x2026_1219_1775_3001u64;
    let mut next_u64 = || {
        seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    let mut checks = 0usize;
    for _ in 0..64 {
        let mut circuit = Vec::with_capacity(18);
        for _ in 0..10 {
            let a = (next_u64() % 8) as u8;
            let mut b = (next_u64() % 8) as u8;
            while b == a {
                b = (next_u64() % 8) as u8;
            }
            let mut c = (next_u64() % 8) as u8;
            while c == a || c == b {
                c = (next_u64() % 8) as u8;
            }
            let g = match next_u64() % 5 {
                0 => Gate::X(a),
                1 => Gate::Cx(a, b),
                2 => Gate::Swap(a, b),
                3 => Gate::Ccx(a, b, c),
                _ => Gate::Cswap(a, b, c),
            };
            circuit.push(g);
            if next_u64().is_multiple_of(2) {
                let mask = wires_mask(g);
                for w in 0..8u8 {
                    if (mask & (1u64 << w)) == 0 {
                        circuit.push(Gate::X(w));
                        break;
                    }
                }
                circuit.push(g);
            }
        }
        assert!(is_circuit_well_formed(&circuit, 8));
        let opt = cancel_self_inverse_pass(&circuit);
        assert!(opt.len() <= circuit.len());
        assert!(circuits_truth_table_equivalent(&circuit, &opt, 8));
        checks += 256;
    }

    SelfTestResult {
        domain_id: "circuit",
        rule_id: "VC108",
        rust_crate: "vericore-circuit",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "64 8-qubit Toffoli/Fredkin circuits verified across all 256 basis states after commuting cancellation".into(),
    }
}

pub(crate) fn self_test_ifc() -> SelfTestResult {
    let start = Instant::now();
    let mut checks = 0usize;

    // 1. Exhaustive 4x4 ConfLabel lattice join/meet/flows_to checks (64 checks)
    for &a in &ConfLabel::ALL {
        for &b in &ConfLabel::ALL {
            let j = a.join(b);
            let m = a.meet(b);
            assert!(a.flows_to(j) && b.flows_to(j));
            assert!(m.flows_to(a) && m.flows_to(b));
            assert_eq!(a.join(b), b.join(a));
            assert_eq!(a.meet(b), b.meet(a));
            checks += 4;
        }
    }

    // 2. 16x16 CapSet monotone attenuation intersection checks (256 checks)
    for pm in 0..16u64 {
        for cm in 0..16u64 {
            let p = CapSet::from_mask(pm);
            let req = CapSet::from_mask(cm);
            let child = p.inter(req);
            assert!(child.is_subset_of(p) && child.is_subset_of(req));
            checks += 1;
        }
    }

    // 3. 64 multi-agent delegation, taint-return, approval, and kill-switch traces (320 checks)
    let policy = standard_mcp_policy();
    for idx in 0..64u32 {
        let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo, Cap::OpenIssue]);
        let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);
        let child_id = idx + 1;
        assert_eq!(
            mon.step(
                &policy,
                &Event::SpawnChild {
                    parent_id: 0,
                    child_id,
                    attenuated_caps: CapSet::of_slice(&[Cap::ReadRepo, Cap::NetworkExec]),
                },
                HumanResponse::NoApproval
            ),
            Verdict::Allowed
        );
        assert!(!mon
            .session(child_id)
            .unwrap()
            .caps
            .has_cap(Cap::NetworkExec));

        if idx % 2 == 0 {
            assert_eq!(
                mon.step(
                    &policy,
                    &Event::ToolCall {
                        session_id: child_id,
                        call: ToolCall::new("vault", "read_secret", "secrets/k"),
                    },
                    HumanResponse::NoApproval
                ),
                Verdict::Allowed
            );
            assert_eq!(
                mon.step(
                    &policy,
                    &Event::ReturnChild { child_id },
                    HumanResponse::NoApproval
                ),
                Verdict::Allowed
            );
            assert_eq!(
                mon.step(
                    &policy,
                    &Event::ToolCall {
                        session_id: 0,
                        call: ToolCall::new("github", "open_issue", "public/p"),
                    },
                    HumanResponse::Approve
                ),
                Verdict::Denied(DeniedReason::LatticeViolation)
            );
        } else {
            assert_eq!(
                mon.step(
                    &policy,
                    &Event::ToolCall {
                        session_id: child_id,
                        call: ToolCall::new("web", "fetch_page", "untrusted/u"),
                    },
                    HumanResponse::NoApproval
                ),
                Verdict::Allowed
            );
            assert_eq!(
                mon.step(
                    &policy,
                    &Event::ReturnChild { child_id },
                    HumanResponse::NoApproval
                ),
                Verdict::Allowed
            );
            assert_eq!(
                mon.step(
                    &policy,
                    &Event::ToolCall {
                        session_id: 0,
                        call: ToolCall::new("repo", "write_cfg", "internal/c"),
                    },
                    HumanResponse::NoApproval
                ),
                Verdict::Asked
            );
        }
        checks += 5;
    }

    // 4. 24 archive entry path and symlink escape vectors (24 checks)
    let good_archives = [
        ("bin/tool", None),
        ("./lib/v1/liba.so", None),
        ("lib/current/liba.so", Some("../v1/liba.so")),
        ("a/b/c/link", Some("../../d/target")),
        ("nested\\win\\file.txt", None),
        ("sub/dir/./ok.rs", Some("./peer.rs")),
    ];
    for (entry, sym) in good_archives {
        assert!(validate_archive_entry_path(entry, sym).is_ok());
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
        assert_eq!(validate_archive_entry_path(entry, sym), Err(expected_err));
        checks += 1;
    }
    assert_eq!(checks, 664);

    SelfTestResult {
        domain_id: "ifc",
        rule_id: "VC109",
        rust_crate: "vericore-ifc",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "64 delegated MCP taint/capability/steering traces, 320 lattice/cap laws, and 24 archive symlink guards verified".into(),
    }
}

pub(crate) fn self_test_cps() -> SelfTestResult {
    let start = Instant::now();
    let mut checks = 0usize;
    let mut seed = 0x2026_1221_C950_1100u64;
    let mut next_i128 = |modulus: i128| -> i128 {
        seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        let v = ((z ^ (z >> 31)) % (modulus as u64)) as i128;
        v - (modulus / 2)
    };

    // 1. 128 randomized exact rational L * D * L^T Gram matrices (sizes 2, 3, 4)
    for idx in 0..128usize {
        let n = (idx % 3) + 2;
        let strict = idx % 4 != 0;
        let mut l_mat = vec![vec![QRat::ZERO; n]; n];
        let mut d_vec = vec![QRat::ZERO; n];
        for i in 0..n {
            l_mat[i][i] = QRat::ONE;
            let num = if !strict && i + 1 == n {
                0
            } else {
                (next_i128(7).abs() % 4) + 1
            };
            d_vec[i] = QRat::new(num, (i as i128) + 1).expect("d_i");
            for cell in l_mat[i].iter_mut().take(i) {
                *cell = QRat::new(next_i128(7), 2).expect("l_ij");
            }
        }
        let mut gram = vec![vec![QRat::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                let mut acc = QRat::ZERO;
                for k in 0..=i.min(j) {
                    let term = l_mat[i][k]
                        .checked_mul(d_vec[k])
                        .unwrap()
                        .checked_mul(l_mat[j][k])
                        .unwrap();
                    acc = acc.checked_add(term).unwrap();
                }
                gram[i][j] = acc;
            }
        }
        let res = if strict {
            verify_pd_ldlt(&gram).expect("pd")
        } else {
            verify_psd_ldlt(&gram).expect("psd")
        };
        assert!(matches!(res, LdltOutcome::Certified { .. }));
        checks += 1;
    }

    // 2. 64 adversarial near-singular indefinite rational Gram matrices with witness check
    for k in 1..=64i128 {
        let scale = k * 1_000;
        let diag2 = QRat::new(scale - 1, scale).expect("diag2");
        let false_psd = vec![vec![QRat::ONE, QRat::ONE], vec![QRat::ONE, diag2]];
        match verify_psd_ldlt(&false_psd).expect("refute") {
            LdltOutcome::Refuted {
                witness,
                quadratic_form_value,
                ..
            } => {
                assert!(quadratic_form_value.is_negative());
                assert_eq!(
                    eval_quadratic_form(&false_psd, &witness).unwrap(),
                    quadratic_form_value
                );
            }
            LdltOutcome::Certified { .. } => panic!("indefinite matrix must refute"),
        }
        checks += 1;
    }

    // 3. 128 Whitney peg-insertion jamming margin & ShieldSpec polytope projection trials (256 checks)
    let shield = ShieldSpec::new(
        QRat::parse("1/5").unwrap(),
        QRat::from_int(5),
        QRat::from_int(12),
        QRat::from_int(2),
        QRat::from_int(40),
        QRat::from_int(20),
        QRat::from_int(50),
    )
    .expect("shield");
    for _ in 0..128 {
        let raw_w = Wrench {
            fx: QRat::new(next_i128(91), 2).unwrap(),
            fz: QRat::new(next_i128(111), 2).unwrap(),
            m_theta: QRat::new(next_i128(151), 2).unwrap(),
        };
        let proj = shield.project_shield(raw_w).expect("project");
        assert!(shield.is_safe_wrench(proj).expect("safe"));
        assert_eq!(shield.project_shield(proj).expect("idempotent"), proj);

        let f1 = QRat::from_int(next_i128(41).abs() + 1);
        let f2 = QRat::from_int(next_i128(41).abs());
        let m_r = QRat::new(next_i128(31), 2).unwrap();
        let jam = check_whitney_jamming_margin(QRat::parse("1/5").unwrap(), f1, f2, m_r, proj.fz)
            .expect("jam");
        assert_eq!(jam.no_jamming, jam.margin.is_positive());
        checks += 2;
    }
    assert_eq!(checks, 448);

    SelfTestResult {
        domain_id: "cps",
        rule_id: "VC110",
        rust_crate: "vericore-cps",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "192 exact 128-bit rational LDLT Gram factorizations/refutations and 256 Whitney peg-shield checks verified".into(),
    }
}

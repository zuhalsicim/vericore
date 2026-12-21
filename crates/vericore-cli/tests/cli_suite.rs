// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use std::fs;

use vericore_cli::*;

#[test]
fn cli_list_domains_covers_all_10_domains_without_privatized_repos() {
    let cmd_table = parse_args(&["list-domains".into()]).expect("parse table");
    let table = execute_command(cmd_table).expect("exec table");
    for d in &DOMAINS {
        assert!(table.contains(d.id));
        assert!(table.contains(d.rust_crate));
    }
    assert!(!table.contains(concat!("lean4-sql-", "rewrite-guard")));

    let cmd_json =
        parse_args(&["list-domains".into(), "--format".into(), "json".into()]).expect("parse");
    let json = execute_command(cmd_json).expect("exec json");
    assert!(json.starts_with("[\n"));
    assert!(json.contains("\"vericore-crypto\""));
    assert!(json.contains("\"vericore-ifc\""));
    assert!(json.contains("\"vericore-cps\""));
    assert!(json.contains("\"DelegatedMcpIfc\""));
    assert!(json.contains("\"LyapunovLean4\""));
    assert!(json.contains("\"CadPegSafety\""));
    assert!(json.contains("\"CompositionalGridSynth\""));
    assert!(!json.contains(concat!("lean4-sql-", "rewrite-guard")));
}

#[test]
fn cli_self_test_passes_all_10_domains() {
    let cmd = parse_args(&["self-test".into()]).expect("parse self-test");
    let out = execute_command(cmd).expect("all 10 domain self-tests must pass");
    assert!(out.contains("10/10 domains PASS"));
    assert!(out.contains("363113 invariant checks"));
}

#[test]
fn rust_token_scanner_ignores_comments_strings_and_lifetimes_but_catches_real_keyword() {
    let clean_sample = concat!(
        "#![forbid(un",
        "safe_code)]\n",
        "// comment mentioning un",
        "safe block\n",
        "/* nested /* un",
        "safe */ comment */\n",
        "fn demo<'outer>(s: &'outer str) -> &'static str { \"un",
        "safe in string\" }\n",
    );
    assert_eq!(count_forbidden_rust_tokens(clean_sample), 0);

    let dirty_sample = concat!("pub un", "safe fn bad_ptr() {}");
    assert_eq!(count_forbidden_rust_tokens(dirty_sample), 1);
}

#[test]
fn lean_certify_catches_kernel_bypass_tokens_and_ignores_comments() {
    let clean_doc = concat!(
        "/-\n",
        "Doc mentioning @[extern \"c_cheat\"], @[implemented_by fake], @[csimp],\n",
        "native_decide, Classical.choice, Lean.ofReduceBool, and Lean.trustCompiler.\n",
        "-/\n",
        "-- Line comment with @[extern \"c_cheat\"] and native_decide\n",
        "def strLiteral : String := \"Classical.choice and @[extern]\"\n",
        "theorem sound_one : 1 = 1 := rfl\n",
    );
    assert_eq!(
        count_lean_declarations_and_exploits(clean_doc),
        (1, 0, 0, 0)
    );

    let temp_dir = std::env::temp_dir().join("vericore_lean_exploit_audit_test");
    let _ = fs::remove_dir_all(&temp_dir);
    fs::create_dir_all(&temp_dir).expect("create temp lean dir");

    fs::write(temp_dir.join("CleanDoc.lean"), clean_doc.as_bytes()).expect("write clean");
    let exploit_src = concat!(
        "-- comment @[extern \"ignored\"] native_decide\n",
        "/- block @[implemented_by ignored] @[csimp] -/\n",
        "@[extern \"c_cheat\"] opaque cCheat : Nat\n",
        "@[implemented_by fakeImpl] def realImpl : Nat := 0\n",
        "@[csimp] theorem bad_csimp : realImpl = realImpl := rfl\n",
        "theorem bad_native : 1 = 1 := by native_decide\n",
        "noncomputable def bad_choice := Classical.choice ⟨0⟩\n",
        "def bad_reduce := Lean.ofReduceBool\n",
        "def bad_compiler := Lean.trustCompiler\n",
    );
    fs::write(temp_dir.join("ExploitAttempt.lean"), exploit_src.as_bytes()).expect("write exploit");

    let scan = scan_lean_dir(&temp_dir);
    assert_eq!(scan.total_sorry_tokens, 0);
    assert_eq!(scan.total_exploit_tokens, 7);

    let ws = default_workspace_root();
    let cert = build_certificate(Some(&temp_dir), Some(&ws.join("crates")));
    assert!(!cert.all_passed, "certificate must fail on exploit tokens");
    let sarif = render_certificate(&cert, CertFormat::Sarif);
    assert!(sarif.contains("\"ruleId\": \"VC003\""));
    assert!(sarif.contains("\"executionSuccessful\": false"));
    assert!(sarif.contains("\"leanExploitTokenCount\": 7"));
    assert!(sarif.contains("lean/ExploitAttempt.lean"));

    let _ = fs::remove_dir_all(&temp_dir);
}

#[test]
fn cli_certify_emits_deterministic_sarif_2_1_0_json_and_markdown() {
    let ws = default_workspace_root();
    let lean_path = ws.join("lean");
    let crates_path = ws.join("crates");

    let cert1 = build_certificate(Some(&lean_path), Some(&crates_path));
    let cert2 = build_certificate(Some(&lean_path), Some(&crates_path));
    assert!(cert1.all_passed);
    assert_eq!(
        cert1.certificate_merkle_sha256, cert2.certificate_merkle_sha256,
        "certificate Merkle digest must be 100% deterministic"
    );
    assert_eq!(cert1.rust.crates.len(), 13);
    assert_eq!(cert1.rust.total_forbidden_tokens, 0);
    assert_eq!(cert1.lean.total_sorry_tokens, 0);
    assert_eq!(cert1.lean.total_exploit_tokens, 0);
    if cert1.lean.lean_dir_present {
        assert_eq!(cert1.lean.total_theorems, 933);
    }

    let sarif = render_certificate(&cert1, CertFormat::Sarif);
    assert!(sarif.contains("\"version\": \"2.1.0\""));
    assert!(sarif.contains("https://json.schemastore.org/sarif-2.1.0.json"));
    assert!(sarif.contains("\"executionSuccessful\": true"));
    assert!(sarif.contains("\"leanExploitTokenCount\": 0"));
    assert!(sarif.contains(&cert1.certificate_merkle_sha256));

    let md = render_certificate(&cert1, CertFormat::Markdown);
    assert!(md.contains("Overall status: `PASS`"));
    assert!(!md.contains('\u{2014}'));
    assert!(!md.contains('!'));

    // Test --output file emission via CLI parser
    let out_file = std::env::temp_dir().join("vericore_cli_test_cert.sarif");
    let args = vec![
        "certify".into(),
        "--lean-dir".into(),
        lean_path.to_string_lossy().into_owned(),
        "--crates-dir".into(),
        crates_path.to_string_lossy().into_owned(),
        "--format".into(),
        "sarif".into(),
        "--output".into(),
        out_file.to_string_lossy().into_owned(),
    ];
    let cmd = parse_args(&args).expect("parse certify");
    let msg = execute_command(cmd).expect("certify write");
    assert!(msg.contains(&cert1.certificate_merkle_sha256));
    let disk_sarif = fs::read_to_string(&out_file).expect("read sarif");
    assert_eq!(disk_sarif, sarif);
    let _ = fs::remove_file(&out_file);
}

fn assert_no_em_or_en_dashes(text: &str, label: &str) {
    assert!(
        !text.contains('\u{2014}'),
        "{label} contains forbidden em-dash"
    );
    assert!(
        !text.contains('\u{2013}'),
        "{label} contains forbidden en-dash"
    );
}

fn assert_clean_markdown_prose(md: &str, label: &str) {
    assert_no_em_or_en_dashes(md, label);
    let mut in_fence = false;
    for (line_no, line) in md.lines().enumerate() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") {
            in_fence = !in_fence;
            continue;
        }
        if in_fence || trimmed.starts_with("[![") || trimmed.starts_with("![") {
            continue;
        }
        let mut in_code = false;
        for ch in line.chars() {
            if ch == '`' {
                in_code = !in_code;
            } else if !in_code && ch == '!' {
                panic!(
                    "{label} contains prose exclamation mark on line {}: {line}",
                    line_no + 1
                );
            }
        }
    }
}

#[test]
fn cli_zero_arg_help_prints_friendly_quickstart_guide() {
    let cmd = parse_args(&[]).expect("zero args returns help");
    assert_eq!(cmd, Command::Help);
    let help = execute_command(cmd).expect("help succeeds");
    assert!(help.contains(concat!("vericore ", env!("CARGO_PKG_VERSION"))));
    assert!(help.contains("861 exported constructive Lean 4.36.0 theorems"));
    assert!(help.contains("QUICKSTART:"));
    assert!(help.contains("SUBCOMMANDS:"));
    assert!(help.contains("vericore demo pipeline"));
    assert!(help.contains("vericore explain"));
    for d in &DOMAINS {
        assert!(help.contains(d.id));
    }
    assert_no_em_or_en_dashes(&help, "help_text");
    assert!(!help.contains('!'), "help_text must not contain !");
}

#[test]
fn cli_explain_covers_all_10_domains_verifies_lean_paths_and_suggests_typos() {
    let ws = default_workspace_root();
    for exp in &EXPLANATIONS {
        assert!(exp.safe_rust_usage.contains("use vericore::"));
        for &rel in exp.lean_files {
            assert!(
                ws.join(rel).is_file(),
                "explained Lean proof file missing on disk: {rel}"
            );
        }
    }

    let all_md = execute_command(parse_args(&["explain".into()]).expect("parse explain"))
        .expect("exec explain");
    for d in &DOMAINS {
        assert!(all_md.contains(&format!("## {} (", d.id)));
    }
    assert!(all_md.contains("### 1. The Real-World Bug"));
    assert!(all_md.contains("### 2. What Lean 4.36.0 Proves"));
    assert!(all_md.contains("### 3. Safe Rust Usage"));
    assert_clean_markdown_prose(&all_md, "explain markdown");

    let cps_json = execute_command(
        parse_args(&[
            "explain".into(),
            "cps".into(),
            "--format".into(),
            "json".into(),
        ])
        .expect("parse explain cps json"),
    )
    .expect("exec explain cps json");
    assert!(cps_json.contains("\"domain\": \"cps\""));
    assert!(cps_json.contains("\"lean/LyapunovLean4/SOS.lean\""));
    assert_no_em_or_en_dashes(&cps_json, "explain cps json");

    let err_sql = parse_args(&["explain".into(), "sqll".into()]).unwrap_err();
    assert!(err_sql.contains("did you mean 'sql'?"), "got: {err_sql}");

    let err_ifc = parse_args(&["explain".into(), "mcp".into()]).unwrap_err();
    assert!(err_ifc.contains("did you mean 'ifc'?"), "got: {err_ifc}");
}

#[test]
fn cli_demo_executes_all_10_live_guards_and_5_stage_pipeline() {
    let demo_table =
        execute_command(parse_args(&["demo".into()]).expect("parse demo")).expect("exec demo");
    assert!(demo_table.contains("SUMMARY: 10/10 live Naive-vs-VeriCore demonstrations verified"));
    for d in &DOMAINS {
        assert!(demo_table.contains(d.id));
        assert!(demo_table.contains(d.rule_id));
    }
    assert_no_em_or_en_dashes(&demo_table, "demo table");
    assert!(!demo_table.contains('!'), "demo table must not contain !");

    let pipe_table = execute_command(
        parse_args(&["demo".into(), "pipeline".into()]).expect("parse demo pipeline"),
    )
    .expect("exec demo pipeline");
    assert!(pipe_table.contains("PIPELINE SUMMARY: 5/5 stages PASS"));
    assert_no_em_or_en_dashes(&pipe_table, "pipeline table");
    assert!(
        !pipe_table.contains('!'),
        "pipeline table must not contain !"
    );

    let pipe_json = execute_command(
        parse_args(&[
            "demo".into(),
            "pipeline".into(),
            "--format".into(),
            "json".into(),
        ])
        .expect("parse demo pipeline json"),
    )
    .expect("exec demo pipeline json");
    assert!(pipe_json.contains("\"pipeline\": \"ifc->sql->cps->virtio->sha256\""));
    assert!(pipe_json.contains("\"status\": \"PASS\""));
    assert_no_em_or_en_dashes(&pipe_json, "pipeline json");

    let err_typo = parse_args(&["demo".into(), "cripto".into()]).unwrap_err();
    assert!(
        err_typo.contains("did you mean 'crypto'?"),
        "got: {err_typo}"
    );
}

#[test]
fn readme_prose_has_zero_em_dashes_en_dashes_or_exclamation_marks() {
    let readme_path = default_workspace_root().join("README.md");
    if let Ok(readme) = fs::read_to_string(&readme_path) {
        assert_clean_markdown_prose(&readme, "README.md");
    }
}

#[test]
fn lean_certify_vc004_catches_custom_user_axioms_and_ignores_comments() {
    let clean_comment = "-- axiom fake_comment : False\n/- axiom block_comment : False -/\ndef s : String := \"axiom in string\"\ntheorem ok_thm : 1 = 1 := rfl\n";
    assert_eq!(count_lean_user_axioms(clean_comment), 0);

    let temp_dir = std::env::temp_dir().join("vericore_lean_vc004_axiom_test");
    let _ = fs::remove_dir_all(&temp_dir);
    fs::create_dir_all(&temp_dir).expect("create temp lean dir");
    fs::write(
        temp_dir.join("CustomAxiom.lean"),
        b"-- comment axiom ignored\naxiom unsound_escape : False\n",
    )
    .expect("write custom axiom");

    let scan = scan_lean_dir(&temp_dir);
    assert_eq!(scan.total_axiom_tokens, 1);

    let ws = default_workspace_root();
    let cert = build_certificate(Some(&temp_dir), Some(&ws.join("crates")));
    assert!(
        !cert.all_passed,
        "certificate must reject user-declared Lean axioms"
    );
    let sarif = render_certificate(&cert, CertFormat::Sarif);
    assert!(sarif.contains("\"ruleId\": \"VC004\""));
    assert!(sarif.contains("\"leanAxiomTokenCount\": 1"));
    assert!(sarif.contains("lean/CustomAxiom.lean"));

    let _ = fs::remove_dir_all(&temp_dir);
}

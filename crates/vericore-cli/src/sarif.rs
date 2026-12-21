// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! JSON, Markdown, and SARIF 2.1.0 Verification Certificate emitters with SHA-256 Merkle provenance.

use std::fmt::Write as _;

use crate::args::CertFormat;
use crate::certify::VerificationCertificate;
use crate::{json_escape, DOMAINS};

/// Render a [`VerificationCertificate`] in JSON, Markdown, or SARIF 2.1.0 format.
#[must_use]
pub fn render_certificate(cert: &VerificationCertificate, format: CertFormat) -> String {
    match format {
        CertFormat::Json => render_certificate_json(cert),
        CertFormat::Markdown => render_certificate_markdown(cert),
        CertFormat::Sarif => render_certificate_sarif(cert),
    }
}

fn render_certificate_json(cert: &VerificationCertificate) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"tool\": \"vericore\",");
    let _ = writeln!(out, "  \"version\": \"{}\",", env!("CARGO_PKG_VERSION"));
    let _ = writeln!(
        out,
        "  \"status\": \"{}\",",
        if cert.all_passed { "PASS" } else { "FAIL" }
    );
    let _ = writeln!(
        out,
        "  \"certificateMerkleSha256\": \"{}\",",
        cert.certificate_merkle_sha256
    );
    let _ = writeln!(out, "  \"lean\": {{");
    let _ = writeln!(out, "    \"present\": {},", cert.lean.lean_dir_present);
    let _ = writeln!(out, "    \"fileCount\": {},", cert.lean.files.len());
    let _ = writeln!(out, "    \"theoremCount\": {},", cert.lean.total_theorems);
    let _ = writeln!(out, "    \"lemmaCount\": {},", cert.lean.total_lemmas);
    let _ = writeln!(
        out,
        "    \"declarationCount\": {},",
        cert.lean.total_theorems + cert.lean.total_lemmas
    );
    let _ = writeln!(
        out,
        "    \"sorryTokenCount\": {},",
        cert.lean.total_sorry_tokens
    );
    let _ = writeln!(
        out,
        "    \"exploitTokenCount\": {},",
        cert.lean.total_exploit_tokens
    );
    let _ = writeln!(
        out,
        "    \"axiomTokenCount\": {},",
        cert.lean.total_axiom_tokens
    );
    let _ = writeln!(
        out,
        "    \"merkleSha256\": \"{}\",",
        cert.lean.merkle_sha256
    );
    out.push_str("    \"files\": [\n");
    for (idx, f) in cert.lean.files.iter().enumerate() {
        let comma = if idx + 1 < cert.lean.files.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "      {{ \"path\": \"{}\", \"sha256\": \"{}\", \"theorems\": {}, \"lemmas\": {}, \"sorryTokens\": {}, \"exploitTokens\": {}, \"axiomTokens\": {} }}{comma}",
            json_escape(&f.rel_path),
            f.sha256,
            f.theorem_count,
            f.lemma_count,
            f.sorry_count,
            f.exploit_token_count,
            f.axiom_count,
        );
    }
    out.push_str("    ]\n  },\n");

    let _ = writeln!(out, "  \"rust\": {{");
    let _ = writeln!(out, "    \"present\": {},", cert.rust.crates_dir_present);
    let _ = writeln!(out, "    \"crateCount\": {},", cert.rust.crates.len());
    let _ = writeln!(out, "    \"fileCount\": {},", cert.rust.files.len());
    let _ = writeln!(
        out,
        "    \"unsafeTokenCount\": {},",
        cert.rust.total_forbidden_tokens
    );
    let _ = writeln!(
        out,
        "    \"merkleSha256\": \"{}\",",
        cert.rust.merkle_sha256
    );
    out.push_str("    \"crates\": [\n");
    for (idx, c) in cert.rust.crates.iter().enumerate() {
        let comma = if idx + 1 < cert.rust.crates.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "      {{ \"crate\": \"{}\", \"files\": {}, \"unsafeTokens\": {}, \"merkleSha256\": \"{}\" }}{comma}",
            json_escape(&c.crate_name),
            c.file_count,
            c.forbidden_token_count,
            c.merkle_sha256,
        );
    }
    out.push_str("    ]\n  },\n");

    out.push_str("  \"domainSelfTests\": [\n");
    for (idx, t) in cert.self_tests.iter().enumerate() {
        let comma = if idx + 1 < cert.self_tests.len() {
            ","
        } else {
            ""
        };
        let _ = writeln!(
            out,
            "    {{ \"domain\": \"{}\", \"rustCrate\": \"{}\", \"status\": \"{}\", \"checksExecuted\": {}, \"detail\": \"{}\" }}{comma}",
            json_escape(t.domain_id),
            json_escape(t.rust_crate),
            if t.passed { "PASS" } else { "FAIL" },
            t.checks_executed,
            json_escape(&t.detail),
        );
    }
    out.push_str("  ]\n}\n");
    out
}

fn render_certificate_markdown(cert: &VerificationCertificate) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Vericore Verification Certificate\n");
    let _ = writeln!(
        out,
        "- Overall status: `{}`",
        if cert.all_passed { "PASS" } else { "FAIL" }
    );
    let _ = writeln!(
        out,
        "- Certificate Merkle SHA-256: `{}`",
        cert.certificate_merkle_sha256
    );
    let _ = writeln!(
        out,
        "- Lean 4 proof modules: `{}` files, `{}` theorems, `{}` lemmas, `{}` sorry tokens, `{}` exploit tokens, `{}` axiom tokens (`{}`)",
        cert.lean.files.len(),
        cert.lean.total_theorems,
        cert.lean.total_lemmas,
        cert.lean.total_sorry_tokens,
        cert.lean.total_exploit_tokens,
        cert.lean.total_axiom_tokens,
        cert.lean.merkle_sha256,
    );
    let _ = writeln!(
        out,
        "- Rust workspace crates: `{}` crates, `{}` source files, `{}` forbidden tokens (`{}`)\n",
        cert.rust.crates.len(),
        cert.rust.files.len(),
        cert.rust.total_forbidden_tokens,
        cert.rust.merkle_sha256,
    );

    let _ = writeln!(out, "## Runtime Differential Domain Checks\n");
    let _ = writeln!(out, "| Domain | Rust Crate | Status | Checks | Detail |");
    let _ = writeln!(out, "| :--- | :--- | :--- | ---: | :--- |");
    for t in &cert.self_tests {
        let _ = writeln!(
            out,
            "| `{}` | `{}` | `{}` | {} | {} |",
            t.domain_id,
            t.rust_crate,
            if t.passed { "PASS" } else { "FAIL" },
            t.checks_executed,
            t.detail,
        );
    }

    let _ = writeln!(out, "\n## Rust Crate Merkle Digests\n");
    let _ = writeln!(
        out,
        "| Crate | Rust Files | Forbidden Tokens | Merkle SHA-256 |"
    );
    let _ = writeln!(out, "| :--- | ---: | ---: | :--- |");
    for c in &cert.rust.crates {
        let _ = writeln!(
            out,
            "| `{}` | {} | {} | `{}` |",
            c.crate_name, c.file_count, c.forbidden_token_count, c.merkle_sha256
        );
    }
    out
}

fn render_certificate_sarif(cert: &VerificationCertificate) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str("  \"$schema\": \"https://json.schemastore.org/sarif-2.1.0.json\",\n");
    out.push_str("  \"version\": \"2.1.0\",\n");
    out.push_str("  \"runs\": [\n    {\n");
    out.push_str("      \"tool\": {\n        \"driver\": {\n");
    out.push_str("          \"name\": \"vericore\",\n");
    let _ = writeln!(
        out,
        "          \"version\": \"{}\",",
        env!("CARGO_PKG_VERSION")
    );
    out.push_str("          \"informationUri\": \"https://github.com/zuhalsicim/vericore\",\n");
    out.push_str("          \"rules\": [\n");
    out.push_str("            {\n              \"id\": \"VC001\",\n              \"name\": \"RustZeroUnsafeTokens\",\n              \"shortDescription\": { \"text\": \"Verify zero unsafe keyword tokens across all workspace Rust crates\" }\n            },\n");
    out.push_str("            {\n              \"id\": \"VC002\",\n              \"name\": \"LeanZeroSorryPlaceholders\",\n              \"shortDescription\": { \"text\": \"Verify zero sorry proof placeholders across all Lean 4 proof modules\" }\n            },\n");
    out.push_str("            {\n              \"id\": \"VC003\",\n              \"name\": \"LeanZeroKernelBypassTokens\",\n              \"shortDescription\": { \"text\": \"Verify zero kernel-bypass tokens (@[extern], @[implemented_by], @[csimp], native_decide, Lean.ofReduceBool, Lean.trustCompiler, Classical.choice) across all Lean 4 proof modules\" }\n            },\n");
    out.push_str("            {\n              \"id\": \"VC004\",\n              \"name\": \"LeanZeroUserAxioms\",\n              \"shortDescription\": { \"text\": \"Verify zero user-declared axiom statements across all Lean 4 proof modules\" }\n            },\n");

    for (idx, d) in DOMAINS.iter().enumerate() {
        let comma = if idx + 1 < DOMAINS.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "            {{\n              \"id\": \"{}\",\n              \"name\": \"{}\",\n              \"shortDescription\": {{ \"text\": \"{}\" }}\n            }}{comma}",
            json_escape(d.rule_id),
            json_escape(d.rust_crate),
            json_escape(d.summary),
        );
    }
    out.push_str("          ]\n        }\n      },\n");

    out.push_str("      \"artifacts\": [\n");
    let total_artifacts = cert.lean.files.len() + cert.rust.files.len();
    let mut art_idx = 0usize;
    for lf in &cert.lean.files {
        art_idx += 1;
        let comma = if art_idx < total_artifacts { "," } else { "" };
        let _ = writeln!(
            out,
            "        {{\n          \"location\": {{ \"uri\": \"lean/{}\" }},\n          \"hashes\": {{ \"sha-256\": \"{}\" }}\n        }}{comma}",
            json_escape(&lf.rel_path),
            lf.sha256,
        );
    }
    for rf in &cert.rust.files {
        art_idx += 1;
        let comma = if art_idx < total_artifacts { "," } else { "" };
        let _ = writeln!(
            out,
            "        {{\n          \"location\": {{ \"uri\": \"crates/{}\" }},\n          \"hashes\": {{ \"sha-256\": \"{}\" }}\n        }}{comma}",
            json_escape(&rf.rel_path),
            rf.sha256,
        );
    }
    out.push_str("      ],\n");

    let mut result_entries: Vec<String> = Vec::new();

    let vc001_pass = cert.rust.crates_dir_present && cert.rust.total_forbidden_tokens == 0;
    result_entries.push(format!(
        "        {{\n          \"ruleId\": \"VC001\",\n          \"kind\": \"{}\",\n          \"level\": \"{}\",\n          \"message\": {{ \"text\": \"Scanned {} Rust source files across {} crates: {} unsafe tokens detected (Merkle SHA-256: {})\" }},\n          \"locations\": [{{ \"physicalLocation\": {{ \"artifactLocation\": {{ \"uri\": \"Cargo.toml\" }} }} }}]\n        }}",
        if vc001_pass { "pass" } else { "fail" },
        if vc001_pass { "none" } else { "error" },
        cert.rust.files.len(),
        cert.rust.crates.len(),
        cert.rust.total_forbidden_tokens,
        cert.rust.merkle_sha256,
    ));

    let vc002_pass = cert.lean.total_sorry_tokens == 0;
    result_entries.push(format!(
        "        {{\n          \"ruleId\": \"VC002\",\n          \"kind\": \"{}\",\n          \"level\": \"{}\",\n          \"message\": {{ \"text\": \"Scanned {} Lean 4 files ({} theorems, {} lemmas): {} sorry tokens detected (Merkle SHA-256: {})\" }},\n          \"locations\": [{{ \"physicalLocation\": {{ \"artifactLocation\": {{ \"uri\": \"lean/lakefile.toml\" }} }} }}]\n        }}",
        if vc002_pass { "pass" } else { "fail" },
        if vc002_pass { "none" } else { "error" },
        cert.lean.files.len(),
        cert.lean.total_theorems,
        cert.lean.total_lemmas,
        cert.lean.total_sorry_tokens,
        cert.lean.merkle_sha256,
    ));
    for lf in &cert.lean.files {
        if lf.sorry_count > 0 {
            result_entries.push(format!(
                "        {{\n          \"ruleId\": \"VC002\",\n          \"kind\": \"fail\",\n          \"level\": \"error\",\n          \"message\": {{ \"text\": \"Detected {} sorry placeholder token(s) in lean/{}\" }},\n          \"locations\": [{{ \"physicalLocation\": {{ \"artifactLocation\": {{ \"uri\": \"lean/{}\" }} }} }}]\n        }}",
                lf.sorry_count,
                json_escape(&lf.rel_path),
                json_escape(&lf.rel_path),
            ));
        }
    }

    let vc003_pass = cert.lean.total_exploit_tokens == 0;
    result_entries.push(format!(
        "        {{\n          \"ruleId\": \"VC003\",\n          \"kind\": \"{}\",\n          \"level\": \"{}\",\n          \"message\": {{ \"text\": \"Scanned {} Lean 4 files: {} kernel-bypass exploit tokens detected\" }},\n          \"locations\": [{{ \"physicalLocation\": {{ \"artifactLocation\": {{ \"uri\": \"lean/lakefile.toml\" }} }} }}]\n        }}",
        if vc003_pass { "pass" } else { "fail" },
        if vc003_pass { "none" } else { "error" },
        cert.lean.files.len(),
        cert.lean.total_exploit_tokens,
    ));
    for lf in &cert.lean.files {
        if lf.exploit_token_count > 0 {
            result_entries.push(format!(
                "        {{\n          \"ruleId\": \"VC003\",\n          \"kind\": \"fail\",\n          \"level\": \"error\",\n          \"message\": {{ \"text\": \"Detected {} forbidden Lean 4 kernel-bypass exploit token(s) in lean/{}\" }},\n          \"locations\": [{{ \"physicalLocation\": {{ \"artifactLocation\": {{ \"uri\": \"lean/{}\" }} }} }}]\n        }}",
                lf.exploit_token_count,
                json_escape(&lf.rel_path),
                json_escape(&lf.rel_path),
            ));
        }
    }

    let vc004_pass = cert.lean.total_axiom_tokens == 0;
    result_entries.push(format!(
        "        {{\n          \"ruleId\": \"VC004\",\n          \"kind\": \"{}\",\n          \"level\": \"{}\",\n          \"message\": {{ \"text\": \"Scanned {} Lean 4 files: {} user-declared axiom statements detected\" }},\n          \"locations\": [{{ \"physicalLocation\": {{ \"artifactLocation\": {{ \"uri\": \"lean/lakefile.toml\" }} }} }}]\n        }}",
        if vc004_pass { "pass" } else { "fail" },
        if vc004_pass { "none" } else { "error" },
        cert.lean.files.len(),
        cert.lean.total_axiom_tokens,
    ));
    for lf in &cert.lean.files {
        if lf.axiom_count > 0 {
            result_entries.push(format!(
                "        {{\n          \"ruleId\": \"VC004\",\n          \"kind\": \"fail\",\n          \"level\": \"error\",\n          \"message\": {{ \"text\": \"Detected {} user-declared axiom statement(s) in lean/{}\" }},\n          \"locations\": [{{ \"physicalLocation\": {{ \"artifactLocation\": {{ \"uri\": \"lean/{}\" }} }} }}]\n        }}",
                lf.axiom_count,
                json_escape(&lf.rel_path),
                json_escape(&lf.rel_path),
            ));
        }
    }

    for t in &cert.self_tests {
        result_entries.push(format!(
            "        {{\n          \"ruleId\": \"{}\",\n          \"kind\": \"{}\",\n          \"level\": \"{}\",\n          \"message\": {{ \"text\": \"{} ({} invariant checks): {}\" }},\n          \"locations\": [{{ \"physicalLocation\": {{ \"artifactLocation\": {{ \"uri\": \"crates/{}/src/lib.rs\" }} }} }}]\n        }}",
            json_escape(t.rule_id),
            if t.passed { "pass" } else { "fail" },
            if t.passed { "none" } else { "error" },
            json_escape(t.rust_crate),
            t.checks_executed,
            json_escape(&t.detail),
            json_escape(t.rust_crate),
        ));
    }

    out.push_str("      \"results\": [\n");
    out.push_str(&result_entries.join(",\n"));
    out.push_str("\n      ],\n");

    let _ = writeln!(
        out,
        "      \"invocations\": [\n        {{\n          \"executionSuccessful\": {},\n          \"properties\": {{\n            \"certificateMerkleSha256\": \"{}\",\n            \"leanMerkleSha256\": \"{}\",\n            \"cratesMerkleSha256\": \"{}\",\n            \"leanFileCount\": {},\n            \"leanTheoremCount\": {},\n            \"leanLemmaCount\": {},\n            \"leanDeclarationCount\": {},\n            \"leanSorryTokenCount\": {},\n            \"leanExploitTokenCount\": {},\n            \"leanAxiomTokenCount\": {},\n            \"rustCrateCount\": {},\n            \"rustFileCount\": {},\n            \"rustUnsafeTokenCount\": {},\n            \"domainsVerified\": {}\n          }}\n        }}\n      ]",
        cert.all_passed,
        cert.certificate_merkle_sha256,
        cert.lean.merkle_sha256,
        cert.rust.merkle_sha256,
        cert.lean.files.len(),
        cert.lean.total_theorems,
        cert.lean.total_lemmas,
        cert.lean.total_theorems + cert.lean.total_lemmas,
        cert.lean.total_sorry_tokens,
        cert.lean.total_exploit_tokens,
        cert.lean.total_axiom_tokens,
        cert.rust.crates.len(),
        cert.rust.files.len(),
        cert.rust.total_forbidden_tokens,
        cert.self_tests.len(),
    );
    out.push_str("    }\n  ]\n}\n");
    out
}

// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Command-line engine for `vericore`:
//! - `demo`: side-by-side comparisons of unchecked code against VeriCore guards (`demo` or `demo pipeline`).
//! - `explain`: plain-language explanations, Lean 4.36.0 theorem references, and safe Rust usage.
//! - `list-domains`: canonical 10-domain registry and proof namespace index.
//! - `self-test`: deterministic differential invariant checks across all 10 domain crates.
//! - `certify`: comment/literal-stripping Lean 4 & Rust audit (`VC001`..`VC004`) + SARIF 2.1.0 emitter.
//! - `invoke`: machine-readable JSON RPC dispatcher sharing the `include/vericore.h` protocol.

pub mod args;
pub mod certify;
pub mod demo;
pub mod explain;
pub mod invoke;
pub mod rust_scan;
pub mod sarif;
pub mod self_test;
mod self_test_data;
mod self_test_formal;

use std::fmt::Write as _;
use std::fs;

pub use args::{
    help_text, parse_args, resolve_domain_id, suggest_domain, CertFormat, Command, TableOrJson,
};
pub use certify::{
    build_certificate, count_forbidden_rust_tokens, count_lean_declarations_and_exploits,
    count_lean_user_axioms, default_workspace_root, scan_crates_dir, scan_lean_dir, CrateDigest,
    CratesScanReport, LeanFileDigest, LeanScanReport, RustFileDigest, VerificationCertificate,
};
pub use demo::{
    render_demos, render_pipeline_demo, run_demos, run_pipeline_demo, DemoRecord,
    PipelineDemoReport, PipelineStageRecord,
};
pub use explain::{
    render_explain, select_explanations, DomainExplanation, ExplainFormat, EXPLANATIONS,
};
pub use invoke::execute_invoke;
pub use sarif::render_certificate;
pub use self_test::{render_self_tests, run_all_self_tests, SelfTestResult};

/// Static metadata describing one of the 10 verified systems domains.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DomainInfo {
    pub id: &'static str,
    pub rule_id: &'static str,
    pub rust_crate: &'static str,
    pub lean_namespaces: &'static [&'static str],
    pub source_repositories: &'static [&'static str],
    pub summary: &'static str,
}

/// Canonical registry of all 10 verified domains in `vericore`.
pub const DOMAINS: [DomainInfo; 10] = [
    DomainInfo {
        id: "crypto",
        rule_id: "VC101",
        rust_crate: "vericore-crypto",
        lean_namespaces: &["LibcruxVerify"],
        source_repositories: &["libcrux-lean4-verify"],
        summary: "Constant-time secret masks/select/cswap/zero-slice checks and ML-KEM (q = 3329) Barrett/Montgomery arithmetic",
    },
    DomainInfo {
        id: "gpu-alloc",
        rule_id: "VC102",
        rust_crate: "vericore-gpu-alloc",
        lean_namespaces: &["GpuSuballocVerify"],
        source_repositories: &["gpu-suballoc-lean4"],
        summary: "Vulkan sorted free-list GPU sub-allocator with bufferImageGranularity isolation and single-block drain coalescing",
    },
    DomainInfo {
        id: "virtio",
        rule_id: "VC103",
        rust_crate: "vericore-virtio",
        lean_namespaces: &["L4VirtioVerify"],
        source_repositories: &["l4virtio-ring-lean4"],
        summary: "L4virtio split-virtqueue u16 wrapping ring math, bounded descriptor-chain cycle detector, and overflow-safe DMA/MMIO bounds",
    },
    DomainInfo {
        id: "prob",
        rule_id: "VC104",
        rust_crate: "vericore-prob",
        lean_namespaces: &["ProbConsistencyGuard"],
        source_repositories: &["prob-consistency-guard"],
        summary: "Exact 128-bit GCD-normalized rational arithmetic, Frechet-Boole intervals, and modular joint consistency propagation",
    },
    DomainInfo {
        id: "storage",
        rule_id: "VC105",
        rust_crate: "vericore-storage",
        lean_namespaces: &["ClawVMVerify", "StenoAudit"],
        source_repositories: &["clawvm-lean4-audit", "steno-lean4-audit"],
        summary: "ClawVM 3-phase OCC writeback + Phase-2 frontier dirty-block selector and Oxide Steno saga event-log replay",
    },
    DomainInfo {
        id: "sql",
        rule_id: "VC106",
        rust_crate: "vericore-sql",
        lean_namespaces: &["SqlRewriteGuard"],
        source_repositories: &["sql-rewrite-scorecard", "tenant-guard"],
        summary: "SQL Kleene 3-valued logic, schema-gated NOT IN to NOT EXISTS rewrite soundness, and PostgreSQL RLS conjunction guard",
    },
    DomainInfo {
        id: "automata",
        rule_id: "VC107",
        rust_crate: "vericore-automata",
        lean_namespaces: &["Finitum", "CompositionalGridSynth"],
        source_repositories: &["Scientia-finita", "compositional-grid-synth"],
        summary: "64-bit SWAR Rule 30/110 cellular automata, reversible 2nd-order & HPP gas, Landauer bounds, D4 grid synthesis pruning, and SHA-256",
    },
    DomainInfo {
        id: "circuit",
        rule_id: "VC108",
        rust_crate: "vericore-circuit",
        lean_namespaces: &["CircuitVerify"],
        source_repositories: &["Qiskit/qiskit#17753"],
        summary: "Reversible and quantum computational-basis circuit optimizer cancelling adjacent and commuting 1q/2q/3q self-inverse gates",
    },
    DomainInfo {
        id: "ifc",
        rule_id: "VC109",
        rust_crate: "vericore-ifc",
        lean_namespaces: &["DelegatedMcpIfc"],
        source_repositories: &[
            "delegated-mcp-ifc-lean4",
            "SonarSource/sonar-scanner-cargo#83",
        ],
        summary: "Multi-agent MCP information-flow control, monotone capability attenuation, and archive path/symlink escape hardening",
    },
    DomainInfo {
        id: "cps",
        rule_id: "VC110",
        rust_crate: "vericore-cps",
        lean_namespaces: &["LyapunovLean4", "CadPegSafety"],
        source_repositories: &["lyapunov-lean4-certificate", "cad-peg-residual-rl"],
        summary: "Exact 128-bit rational division-only LDLT Sum-of-Squares Lyapunov verifier and Whitney peg-insertion contact-jamming shield",
    },
];

pub(crate) fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{2028}' => out.push_str("\\u2028"),
            '\u{2029}' => out.push_str("\\u2029"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

/// Render `list-domains` in plain table or JSON format.
#[must_use]
pub fn render_list_domains(format: TableOrJson) -> String {
    match format {
        TableOrJson::Table => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "{:<11} {:<20} {:<32} UNIFIED SOURCE REPOSITORIES",
                "DOMAIN", "RUST CRATE", "LEAN 4 NAMESPACES"
            );
            let _ = writeln!(out, "{}", "-".repeat(108));
            for d in &DOMAINS {
                let lean_ns = d.lean_namespaces.join(", ");
                let repos = d.source_repositories.join(", ");
                let _ = writeln!(
                    out,
                    "{:<11} {:<20} {:<32} {}",
                    d.id, d.rust_crate, lean_ns, repos
                );
            }
            out
        }
        TableOrJson::Json => {
            let mut out = String::from("[\n");
            for (idx, d) in DOMAINS.iter().enumerate() {
                let ns_json: Vec<String> = d
                    .lean_namespaces
                    .iter()
                    .map(|n| format!("\"{}\"", json_escape(n)))
                    .collect();
                let repo_json: Vec<String> = d
                    .source_repositories
                    .iter()
                    .map(|r| format!("\"{}\"", json_escape(r)))
                    .collect();
                let comma = if idx + 1 < DOMAINS.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "  {{\n    \"id\": \"{}\",\n    \"ruleId\": \"{}\",\n    \"rustCrate\": \"{}\",\n    \"leanNamespaces\": [{}],\n    \"sourceRepositories\": [{}],\n    \"summary\": \"{}\"\n  }}{comma}",
                    json_escape(d.id),
                    json_escape(d.rule_id),
                    json_escape(d.rust_crate),
                    ns_json.join(", "),
                    repo_json.join(", "),
                    json_escape(d.summary),
                );
            }
            out.push_str("]\n");
            out
        }
    }
}

/// Execute a parsed CLI command, returning rendered stdout output (or writing `--output <file>`).
pub fn execute_command(cmd: Command) -> Result<String, String> {
    match cmd {
        Command::Help => Ok(help_text().to_string()),
        Command::Explain { domain, format } => Ok(render_explain(domain, format)),
        Command::Demo { domain, format } => {
            if domain == Some("pipeline") {
                let rep = run_pipeline_demo();
                let rendered = render_pipeline_demo(&rep, format);
                return if rep.all_passed {
                    Ok(rendered)
                } else {
                    Err(rendered)
                };
            }
            let records = run_demos(domain);
            let all_guarded = records.iter().all(|r| r.guarded);
            let rendered = render_demos(&records, format);
            if all_guarded {
                Ok(rendered)
            } else {
                Err(rendered)
            }
        }
        Command::ListDomains { format } => Ok(render_list_domains(format)),
        Command::SelfTest { format } => {
            let results = run_all_self_tests();
            let all_ok = results.iter().all(|r| r.passed);
            let rendered = render_self_tests(&results, format);
            if all_ok {
                Ok(rendered)
            } else {
                Err(rendered)
            }
        }
        Command::Certify {
            lean_dir,
            crates_dir,
            format,
            output,
        } => {
            let cert = build_certificate(lean_dir.as_deref(), crates_dir.as_deref());
            let rendered = render_certificate(&cert, format);
            if let Some(out_path) = output {
                if let Some(parent) = out_path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).map_err(|e| {
                            format!("failed to create directory {}: {e}", parent.display())
                        })?;
                    }
                }
                fs::write(&out_path, rendered.as_bytes())
                    .map_err(|e| format!("failed to write {}: {e}", out_path.display()))?;
                if !cert.all_passed {
                    return Err("verification certificate failed policy checks".into());
                }
                Ok(format!(
                    "Wrote Verification Certificate to {} (Merkle SHA-256: {})\n",
                    out_path.display(),
                    cert.certificate_merkle_sha256
                ))
            } else if cert.all_passed {
                Ok(rendered)
            } else {
                Err(rendered)
            }
        }
        Command::Invoke { payload } => execute_invoke(payload),
    }
}

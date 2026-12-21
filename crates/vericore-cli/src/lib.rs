#![forbid(unsafe_code)]

//! Command-line engine for `vericore`:
//! - `demo`: executes live side-by-side comparisons of naive unverified code against
//!   VeriCore guards across one or all 10 domains, or runs `demo pipeline` across
//!   `IFC -> SQL RLS -> CPS rational LDLT -> VirtIO MMIO -> SHA-256 Merkle`.
//! - `explain`: prints plain-English explanations of the real-world bug, Lean 4.36.0
//!   theorems, and minimal 5-line safe Rust usage for one or all 10 domains.
//! - `list-domains`: lists all 10 verified domains, Rust crates, Lean 4 proof namespaces,
//!   and unified source repositories.
//! - `self-test`: executes deterministic runtime differential invariant checks across all 10 crates.
//! - `certify`: scans Lean 4 proof modules and Rust workspace crates, computes deterministic
//!   SHA-256 and Merkle digests via `vericore_automata::sha256`, verifies zero forbidden Rust
//!   keyword tokens, zero Lean `sorry` placeholders, and zero Lean kernel-bypass exploit tokens,
//!   executes all 10 domain self-tests, and emits a Verification Certificate in JSON, Markdown,
//!   or SARIF 2.1.0.

pub mod demo;
pub mod explain;

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub use demo::{
    render_demos, render_pipeline_demo, run_demos, run_pipeline_demo, DemoRecord,
    PipelineDemoReport, PipelineStageRecord,
};
pub use explain::{
    render_explain, select_explanations, DomainExplanation, ExplainFormat, EXPLANATIONS,
};

use vericore_automata::{
    audit_elementary_ring_landauer, audit_margolus_4x4_landauer, audit_second_order_ring_landauer,
    canonicalize_grid_prog, eval_grid_steps, perturbation_cone, prune_grid_candidates,
    rule30_center_column, sha256_hex, BitRow, ColorOp, D4Op, Grid, GridStep, HppGas, MargolusRule,
    SecondOrderAutomaton, DEFAULT_TEMPERATURE_K, RULE_30,
};
use vericore_circuit::{
    cancel_self_inverse_pass, circuits_truth_table_equivalent, is_circuit_well_formed, wires_mask,
    Gate,
};
use vericore_cps::{
    check_whitney_jamming_margin, eval_quadratic_form, verify_pd_ldlt, verify_psd_ldlt,
    LdltOutcome, QRat, ShieldSpec, Wrench,
};
use vericore_crypto::{
    barrett_reduce, barrett_reduce_checked, cond_subtract_3329_branchless,
    cond_subtract_3329_portable, ct_cswap_u64, ct_is_all_zero_slice, ct_mask_u32, ct_mask_u64,
    ct_select_u64, montgomery_multiply_fe_by_fer, to_unsigned_field_modulus, MONTGOMERY_R,
};
use vericore_gpu_alloc::run_stress_campaign;
use vericore_ifc::{
    standard_mcp_policy, validate_archive_entry_path, ArchivePathError, Cap, CapSet, ConfLabel,
    DeniedReason, Event, HumanResponse, MonitorState, ToolCall, Verdict,
};
use vericore_prob::{
    check_joint_consistency, frechet_complement, frechet_conditional, frechet_conjunction,
    frechet_disjunction, Constraint, Interval, Model, ProbInterval, PropagationOutcome, Rational,
};
use vericore_sql::{
    check_not_in_to_not_exists_soundness, enforce_rls_conjunction, is_distinct_from, not3, sql_in,
    sql_not_exists, sql_not_in, TenantRow, Val3,
};
use vericore_storage::{
    apply_frontier_steps, commit_batch_safe, is_unwinding_status, recovery_validate_parent,
    replay_saga_node, select_dirty_blocks, sort_events_by_rank, stage_entry, EventKind,
    JournalState, LoadStatus, PageCost, PinClass, RejectionReason, RepLevel, WritebackEntry,
    WritebackOp, WritebackStatus,
};
use vericore_virtio::{run_adversarial_campaign, CheckedMmioRegion};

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

/// Output format for `certify`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CertFormat {
    Json,
    Markdown,
    Sarif,
}

/// Output format for `list-domains`, `self-test`, and `demo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableOrJson {
    Table,
    Json,
}

/// Parsed CLI command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Command {
    Explain {
        domain: Option<&'static str>,
        format: ExplainFormat,
    },
    Demo {
        domain: Option<&'static str>,
        format: TableOrJson,
    },
    ListDomains {
        format: TableOrJson,
    },
    SelfTest {
        format: TableOrJson,
    },
    Certify {
        lean_dir: Option<PathBuf>,
        crates_dir: Option<PathBuf>,
        format: CertFormat,
        output: Option<PathBuf>,
    },
    Invoke {
        payload: Option<String>,
    },
    Help,
}

/// Result of running a deterministic runtime differential invariant self-test for one domain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelfTestResult {
    pub domain_id: &'static str,
    pub rule_id: &'static str,
    pub rust_crate: &'static str,
    pub passed: bool,
    pub checks_executed: usize,
    pub duration_us: u128,
    pub detail: String,
}

/// Scanned Lean 4 file digest and declaration/exploit audit count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanFileDigest {
    pub rel_path: String,
    pub sha256: String,
    pub theorem_count: usize,
    pub lemma_count: usize,
    pub sorry_count: usize,
    pub exploit_token_count: usize,
}

/// Aggregate Lean 4 directory scan summary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanScanReport {
    pub lean_dir_present: bool,
    pub files: Vec<LeanFileDigest>,
    pub total_theorems: usize,
    pub total_lemmas: usize,
    pub total_sorry_tokens: usize,
    pub total_exploit_tokens: usize,
    pub merkle_sha256: String,
}

/// Scanned Rust source file digest and token audit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RustFileDigest {
    pub crate_name: String,
    pub rel_path: String,
    pub sha256: String,
    pub forbidden_token_count: usize,
}

/// Per-crate SHA-256 Merkle summary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrateDigest {
    pub crate_name: String,
    pub file_count: usize,
    pub forbidden_token_count: usize,
    pub merkle_sha256: String,
}

/// Aggregate Rust `crates/` directory scan summary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CratesScanReport {
    pub crates_dir_present: bool,
    pub files: Vec<RustFileDigest>,
    pub crates: Vec<CrateDigest>,
    pub total_forbidden_tokens: usize,
    pub merkle_sha256: String,
}

/// Complete deterministic Verification Certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerificationCertificate {
    pub lean: LeanScanReport,
    pub rust: CratesScanReport,
    pub self_tests: Vec<SelfTestResult>,
    pub certificate_merkle_sha256: String,
    pub all_passed: bool,
}

fn edit_distance(a: &str, b: &str) -> usize {
    let b_chars: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b_chars.len()).collect();
    let mut curr = vec![0usize; b_chars.len() + 1];

    for (i, ca) in a.chars().enumerate() {
        curr[0] = i + 1;
        for (j, &cb) in b_chars.iter().enumerate() {
            let cost = usize::from(ca != cb);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b_chars.len()]
}

/// Suggest the closest canonical domain ID for a misspelled or alias domain query.
#[must_use]
pub fn suggest_domain(input: &str) -> Option<&'static str> {
    let mut norm = input.trim().to_ascii_lowercase().replace('_', "-");
    if let Some(stripped) = norm.strip_prefix("vericore-") {
        norm = stripped.to_string();
    }
    if norm.is_empty() {
        return None;
    }

    for d in &DOMAINS {
        if d.id == norm {
            return Some(d.id);
        }
    }

    let keyword_match = match norm.as_str() {
        "kem" | "ml-kem" | "mlkem" | "libcrux" | "barrett" | "montgomery" | "secret"
        | "secrets" | "cryptography" => Some("crypto"),
        "gpu" | "alloc" | "suballoc" | "vulkan" | "granularity" | "allocator" => Some("gpu-alloc"),
        "ring" | "dma" | "mmio" | "l4virtio" | "virtqueue" | "vring" => Some("virtio"),
        "probability" | "frechet" | "rational" | "boole" | "bounds" => Some("prob"),
        "clawvm" | "steno" | "saga" | "writeback" | "journal" | "occ" => Some("storage"),
        "postgres" | "postgresql" | "sqlite" | "rls" | "kleene" | "query" => Some("sql"),
        "ca" | "rule30" | "rule-30" | "hpp" | "landauer" | "reversible" | "finitum" | "sha256"
        | "synth" | "grid" => Some("automata"),
        "quantum" | "qiskit" | "toffoli" | "fredkin" | "ccx" | "cswap" | "gates" => Some("circuit"),
        "mcp" | "taint" | "delegation" | "capability" | "archive" | "symlink" => Some("ifc"),
        "lyapunov" | "sos" | "ldlt" | "whitney" | "peg" | "jamming" | "shield" | "control" => {
            Some("cps")
        }
        _ => None,
    };
    if keyword_match.is_some() {
        return keyword_match;
    }

    if norm.len() >= 2 {
        for d in &DOMAINS {
            if d.id.starts_with(&norm) || d.id.contains(&norm) {
                return Some(d.id);
            }
        }
    }

    let mut best: Option<(&'static str, usize)> = None;
    for d in &DOMAINS {
        let dist = edit_distance(&norm, d.id);
        if dist <= 3 && best.is_none_or(|(_, b_dist)| dist < b_dist) {
            best = Some((d.id, dist));
        }
    }
    best.map(|(id, _)| id)
}

/// Resolve an exact canonical domain ID or return a helpful error message with suggestions.
pub fn resolve_domain_id(raw: &str) -> Result<&'static str, String> {
    for d in &DOMAINS {
        if d.id == raw {
            return Ok(d.id);
        }
    }
    let valid_list = "crypto, gpu-alloc, virtio, prob, storage, sql, automata, circuit, ifc, cps";
    if let Some(suggestion) = suggest_domain(raw) {
        Err(format!(
            "unknown domain '{raw}'; did you mean '{suggestion}'? (valid domains: {valid_list})"
        ))
    } else {
        Err(format!(
            "unknown domain '{raw}' (valid domains: {valid_list})"
        ))
    }
}

/// Parse command-line arguments (excluding `argv[0]`).
pub fn parse_args(args: &[String]) -> Result<Command, String> {
    let Some(sub) = args.first().map(String::as_str) else {
        return Ok(Command::Help);
    };

    match sub {
        "-h" | "--help" | "help" => Ok(Command::Help),
        "explain" => {
            let mut domain = None;
            let mut format = ExplainFormat::Markdown;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "-h" | "--help" => return Ok(Command::Help),
                    "--json" => {
                        format = ExplainFormat::Json;
                        i += 1;
                    }
                    "--format" => {
                        let val = args
                            .get(i + 1)
                            .ok_or_else(|| "missing value after --format".to_string())?;
                        format = match val.as_str() {
                            "markdown" | "md" => ExplainFormat::Markdown,
                            "json" => ExplainFormat::Json,
                            other => {
                                return Err(format!(
                                    "unsupported explain format '{other}' (expected markdown or json)"
                                ))
                            }
                        };
                        i += 2;
                    }
                    other if other.starts_with('-') => {
                        return Err(format!("unknown argument for explain: '{other}'"));
                    }
                    other => {
                        if domain.is_some() {
                            return Err(format!(
                                "unexpected extra domain argument '{other}' for explain"
                            ));
                        }
                        domain = Some(resolve_domain_id(other)?);
                        i += 1;
                    }
                }
            }
            Ok(Command::Explain { domain, format })
        }
        "demo" => {
            let mut domain = None;
            let mut format = TableOrJson::Table;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "-h" | "--help" => return Ok(Command::Help),
                    "--json" => {
                        format = TableOrJson::Json;
                        i += 1;
                    }
                    "--format" => {
                        let val = args
                            .get(i + 1)
                            .ok_or_else(|| "missing value after --format".to_string())?;
                        format = match val.as_str() {
                            "table" => TableOrJson::Table,
                            "json" => TableOrJson::Json,
                            other => {
                                return Err(format!(
                                    "unsupported demo format '{other}' (expected table or json)"
                                ))
                            }
                        };
                        i += 2;
                    }
                    other if other.starts_with('-') => {
                        return Err(format!("unknown argument for demo: '{other}'"));
                    }
                    other => {
                        if domain.is_some() {
                            return Err(format!(
                                "unexpected extra domain argument '{other}' for demo"
                            ));
                        }
                        if other == "pipeline" {
                            domain = Some("pipeline");
                        } else {
                            domain = Some(resolve_domain_id(other)?);
                        }
                        i += 1;
                    }
                }
            }
            Ok(Command::Demo { domain, format })
        }
        "list-domains" => {
            let mut format = TableOrJson::Table;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--json" => {
                        format = TableOrJson::Json;
                        i += 1;
                    }
                    "--format" => {
                        let val = args
                            .get(i + 1)
                            .ok_or_else(|| "missing value after --format".to_string())?;
                        format = match val.as_str() {
                            "table" => TableOrJson::Table,
                            "json" => TableOrJson::Json,
                            other => {
                                return Err(format!(
                                    "unsupported list-domains format '{other}' (expected table or json)"
                                ))
                            }
                        };
                        i += 2;
                    }
                    other => return Err(format!("unknown argument for list-domains: '{other}'")),
                }
            }
            Ok(Command::ListDomains { format })
        }
        "self-test" => {
            let mut format = TableOrJson::Table;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--json" => {
                        format = TableOrJson::Json;
                        i += 1;
                    }
                    "--format" => {
                        let val = args
                            .get(i + 1)
                            .ok_or_else(|| "missing value after --format".to_string())?;
                        format = match val.as_str() {
                            "table" => TableOrJson::Table,
                            "json" => TableOrJson::Json,
                            other => {
                                return Err(format!(
                                    "unsupported self-test format '{other}' (expected table or json)"
                                ))
                            }
                        };
                        i += 2;
                    }
                    other => return Err(format!("unknown argument for self-test: '{other}'")),
                }
            }
            Ok(Command::SelfTest { format })
        }
        "certify" => {
            let mut lean_dir = None;
            let mut crates_dir = None;
            let mut format = CertFormat::Json;
            let mut output = None;
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--lean-dir" => {
                        let val = args
                            .get(i + 1)
                            .ok_or_else(|| "missing path after --lean-dir".to_string())?;
                        lean_dir = Some(PathBuf::from(val));
                        i += 2;
                    }
                    "--crates-dir" => {
                        let val = args
                            .get(i + 1)
                            .ok_or_else(|| "missing path after --crates-dir".to_string())?;
                        crates_dir = Some(PathBuf::from(val));
                        i += 2;
                    }
                    "--format" => {
                        let val = args
                            .get(i + 1)
                            .ok_or_else(|| "missing format after --format".to_string())?;
                        format = match val.as_str() {
                            "json" => CertFormat::Json,
                            "markdown" | "md" => CertFormat::Markdown,
                            "sarif" => CertFormat::Sarif,
                            other => {
                                return Err(format!(
                                    "unsupported certify format '{other}' (expected json, markdown, or sarif)"
                                ))
                            }
                        };
                        i += 2;
                    }
                    "--output" | "-o" => {
                        let val = args
                            .get(i + 1)
                            .ok_or_else(|| "missing file path after --output".to_string())?;
                        output = Some(PathBuf::from(val));
                        i += 2;
                    }
                    other => return Err(format!("unknown argument for certify: '{other}'")),
                }
            }
            Ok(Command::Certify {
                lean_dir,
                crates_dir,
                format,
                output,
            })
        }
        "invoke" => {
            if args.len() == 1 || (args.len() == 2 && args[1] == "--stdin") {
                Ok(Command::Invoke { payload: None })
            } else if args.len() == 2 && (args[1] == "-h" || args[1] == "--help") {
                Ok(Command::Help)
            } else {
                Ok(Command::Invoke {
                    payload: Some(args[1..].join("\n")),
                })
            }
        }
        other => Err(format!(
            "unknown subcommand '{other}' (expected demo, explain, list-domains, self-test, certify, or invoke)"
        )),
    }
}

/// Friendly zero-argument Quickstart and Subcommand Guide.
#[must_use]
pub fn help_text() -> &'static str {
    concat!(
        "vericore ",
        env!("CARGO_PKG_VERSION"),
        " - Lean 4.36.0 proofs and safe Rust checks across ten systems domains\n",
        "\n",
        "VeriCore pairs 861 exported constructive Lean 4.36.0 theorems (0 sorryAx,\n",
        "0 Classical.choice) with ten zero-dependency safe Rust verification engines.\n",
        "\n",
        "QUICKSTART:\n",
        "  vericore demo                     Run live Naive-vs-VeriCore bug guards across all 10 domains\n",
        "  vericore demo pipeline            Run the 5-stage IFC -> SQL -> CPS -> VirtIO -> SHA-256 pipeline\n",
        "  vericore explain                  Read plain-English guides and 5-line Rust snippets for all 10 domains\n",
        "  vericore explain cps              Explain rational LDLT SOS certificates, Whitney jamming, and Rust API\n",
        "  vericore self-test                Execute all 363,113 runtime differential invariant checks\n",
        "  vericore certify --lean-dir lean  Emit a SHA-256 Merkle verification certificate\n",
        "\n",
        "SUBCOMMANDS:\n",
        "  demo [<domain>|pipeline] [--format table|json]\n",
        "      Compare naive unverified behavior against VeriCore guards on concrete inputs.\n",
        "  explain [<domain>] [--format markdown|json]\n",
        "      Explain the real-world bug, Lean 4.36.0 theorems, and safe Rust usage in plain English.\n",
        "  list-domains [--format table|json]\n",
        "      List all 10 domains, Rust crates, Lean 4 namespaces, and unified source repositories.\n",
        "  self-test [--format table|json]\n",
        "      Run deterministic differential invariant checks across all 10 domain crates.\n",
        "  certify [--lean-dir <path>] [--crates-dir <path>] [--format json|markdown|sarif] [--output <file>]\n",
        "      Audit Lean and Rust sources and emit a deterministic JSON, Markdown, or SARIF 2.1.0 certificate.\n",
        "  invoke [<command> <arg1> ...] [--stdin]\n",
        "      Execute a machine-readable JSON RPC verification query (same protocol as vericore.h and WASM).\n",
        "  help\n",
        "      Print this quickstart and subcommand guide.\n",
        "\n",
        "DOMAINS:\n",
        "  crypto, gpu-alloc, virtio, prob, storage, sql, automata, circuit, ifc, cps\n"
    )
}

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

/// Execute all 10 deterministic runtime differential invariant checks.
#[must_use]
pub fn run_all_self_tests() -> Vec<SelfTestResult> {
    vec![
        self_test_crypto(),
        self_test_gpu_alloc(),
        self_test_virtio(),
        self_test_prob(),
        self_test_storage(),
        self_test_sql(),
        self_test_automata(),
        self_test_circuit(),
        self_test_ifc(),
        self_test_cps(),
    ]
}

fn self_test_crypto() -> SelfTestResult {
    let start = Instant::now();
    let mut checks = 0usize;

    for s in 0u8..=u8::MAX {
        let m32 = ct_mask_u32(s);
        let m64 = ct_mask_u64(s);
        assert_eq!(m32, if s == 0 { u32::MAX } else { 0 });
        assert_eq!(m64, if s == 0 { u64::MAX } else { 0 });
        assert_eq!(
            ct_select_u64(0xAAAA, 0x5555, s),
            if s == 0 { 0xAAAA } else { 0x5555 }
        );
        let (x, y) = ct_cswap_u64(11, 29, s);
        assert_eq!((x, y), if s == 0 { (11, 29) } else { (29, 11) });
        assert_eq!(ct_is_all_zero_slice(&[s]), u8::from(s == 0));
        checks += 5;
    }

    for x in i16::MIN..=i16::MAX {
        let r = barrett_reduce(x);
        assert!((-1664..=1664).contains(&r));
        assert_eq!(i32::from(r).rem_euclid(3329), i32::from(x).rem_euclid(3329));
        let checked = barrett_reduce_checked(x);
        assert_eq!(checked.is_some(), (-31625..=31625).contains(&x));
        let u = to_unsigned_field_modulus(r);
        assert!((0..=3328).contains(&u));
        if x >= -29439 {
            assert_eq!(
                cond_subtract_3329_branchless(x),
                cond_subtract_3329_portable(x)
            );
        }
        let prod = montgomery_multiply_fe_by_fer(x, 1353);
        assert!((-2496..=2496).contains(&prod));
        assert_eq!(
            (i64::from(prod) * i64::from(MONTGOMERY_R)).rem_euclid(3329),
            (i64::from(x) * 1353).rem_euclid(3329)
        );
        checks += 4;
    }

    SelfTestResult {
        domain_id: "crypto",
        rule_id: "VC101",
        rust_crate: "vericore-crypto",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "ML-KEM exhaustive 65,536 i16 Barrett/Montgomery sweep and 256-selector CT masks verified".into(),
    }
}

fn self_test_gpu_alloc() -> SelfTestResult {
    let start = Instant::now();
    let capacity = 2 * 1024 * 1024;
    let summary = run_stress_campaign(capacity, 4096, 2_000, 0x2026_1219);
    assert_eq!(summary.final_free_blocks, 1);
    assert_eq!(summary.final_free_bytes, capacity);

    SelfTestResult {
        domain_id: "gpu-alloc",
        rule_id: "VC102",
        rust_crate: "vericore-gpu-alloc",
        passed: true,
        checks_executed: summary.total_ops + summary.free_ops,
        duration_us: start.elapsed().as_micros(),
        detail: format!(
            "2,000-op bufferImageGranularity churn ({} allocs) drained to 1 block of {} bytes",
            summary.alloc_successes, summary.final_free_bytes
        ),
    }
}

fn self_test_virtio() -> SelfTestResult {
    let start = Instant::now();
    let rep = run_adversarial_campaign(0x517C_C1B7_2722_0A95, 500);
    let mut total =
        rep.ring_wraparound_trials + rep.descriptor_chain_trials + rep.dma_overflow_trials;
    assert_eq!(total, 1_500);

    // 64 CheckedMmioRegion subtraction-form u64::MAX wraparound & write-gate checks
    let ro_bar = CheckedMmioRegion::new(0x1000, 512, false).expect("ro bar");
    let rw_bar = CheckedMmioRegion::from_size(4096, true).expect("rw bar");
    for k in 0..32u64 {
        let len = ((k % 8) as u32) + 1;
        assert!(ro_bar.contains_access(0x1000 + k * 8, len, false));
        assert!(!ro_bar.contains_access(0x1000 + k * 8, len, true));
        assert!(!rw_bar.contains_access(u64::MAX - k, len.max(2) + (k as u32), true));
        total += 2;
    }

    SelfTestResult {
        domain_id: "virtio",
        rule_id: "VC103",
        rust_crate: "vericore-virtio",
        passed: true,
        checks_executed: total,
        duration_us: start.elapsed().as_micros(),
        detail: format!(
            "1,564 adversarial ring/chain/DMA/MMIO trials ({} cyclic/OOB chains and {} bad DMAs rejected)",
            rep.chains_rejected, rep.dma_rejected
        ),
    }
}

fn self_test_prob() -> SelfTestResult {
    let start = Instant::now();
    let mut seed = 0x2026_1219_CAFE_BABEu64;
    let mut checks = 0usize;

    for _ in 0..128 {
        let mut weights = [0i128; 4];
        let mut total = 0i128;
        for w in &mut weights {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            *w = i128::from(((z ^ (z >> 31)) % 83) + 1);
            total += *w;
        }

        let p_a = Rational::new(weights[1] + weights[3], total).expect("p_a");
        let p_b = Rational::new(weights[2] + weights[3], total).expect("p_b");
        let p_ab = Rational::new(weights[3], total).expect("p_ab");
        let p_aob = Rational::new(weights[1] + weights[2] + weights[3], total).expect("p_aob");
        let p_na = Rational::new(weights[0] + weights[2], total).expect("p_na");
        let p_b_given_a = p_ab.checked_div(p_a).expect("p_b_given_a");

        let iv_a = ProbInterval::point(p_a).expect("iv_a");
        let iv_b = ProbInterval::point(p_b).expect("iv_b");
        let iv_cond = ProbInterval::point(p_b_given_a).expect("iv_cond");

        assert!(frechet_conjunction(iv_a, iv_b)
            .expect("conj")
            .contains(p_ab));
        assert!(frechet_disjunction(iv_a, iv_b)
            .expect("disj")
            .contains(p_aob));
        assert!(frechet_complement(iv_a).expect("comp").contains(p_na));
        assert!(frechet_conditional(iv_a, iv_cond)
            .expect("cond")
            .contains(p_ab));
        checks += 4;
    }

    let mut bad = Model::new("contradiction");
    let a = bad.add_node("A", "m1");
    let b = bad.add_node("B", "m1");
    let ab = bad.add_node("AB", "m2");
    bad.add_constraint(Constraint::Prior {
        module: "m1".into(),
        node: a,
        bounds: Interval::new(Rational::parse("0.85").expect("0.85"), Rational::ONE),
    });
    bad.add_constraint(Constraint::Prior {
        module: "m1".into(),
        node: b,
        bounds: Interval::new(Rational::parse("0.85").expect("0.85"), Rational::ONE),
    });
    bad.add_constraint(Constraint::Prior {
        module: "m2".into(),
        node: ab,
        bounds: Interval::new(Rational::ZERO, Rational::parse("0.60").expect("0.60")),
    });
    bad.add_constraint(Constraint::And {
        module: "m2".into(),
        a,
        b,
        ab,
    });
    assert!(matches!(
        check_joint_consistency(&bad).expect("propagate"),
        PropagationOutcome::Inconsistent { .. }
    ));
    checks += 1;

    SelfTestResult {
        domain_id: "prob",
        rule_id: "VC104",
        rust_crate: "vericore-prob",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "128 exact i128 rational joint distributions and modular Frechet contradiction witness verified".into(),
    }
}

fn self_test_storage() -> SelfTestResult {
    let start = Instant::now();
    let mut checks = 0usize;

    let mut st = JournalState::new();
    st.set_committed_version(0, 1);
    st.register_page(42, PinClass::Hard);
    let e1 = stage_entry(
        &mut st,
        WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10),
    );
    let e2 = stage_entry(
        &mut st,
        WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11),
    );
    let e3 = stage_entry(
        &mut st,
        WritebackEntry::new_staged(3, 1, WritebackOp::SetWithVersion, 0, 42),
    );
    let obs = commit_batch_safe(&mut st, &[e1, e2, e3]);
    assert_eq!(obs[0].entry.status, WritebackStatus::Committed);
    assert_eq!(obs[1].entry.reason, Some(RejectionReason::DestructiveOp));
    assert_eq!(obs[2].entry.reason, Some(RejectionReason::PolicyDenied));
    assert!(!st.is_dirty(10) && st.is_dirty(11) && st.is_dirty(42));
    checks += 4;

    let page = PageCost {
        page_id: 1,
        dirty: true,
        tokens_pointer: 50,
        tokens_structured: 60,
        tokens_compressed: 120,
        tokens_full: 200,
        utility: 10,
    };
    assert_eq!(
        apply_frontier_steps(page, 4, RepLevel::None, 60),
        (RepLevel::Structured, 0)
    );
    assert_eq!(
        select_dirty_blocks(&[page], 60),
        (vec![RepLevel::Structured], 0)
    );
    checks += 2;

    // Exhaustive Steno traces up to length 5 + 49 parent/child recovery pairs
    let mut trace = Vec::with_capacity(5);
    let mut valid_traces = 0usize;
    fn check_traces(trace: &mut Vec<EventKind>, checks: &mut usize, valid_traces: &mut usize) {
        *checks += 1;
        if let Some((status, unwinding)) = replay_saga_node(trace) {
            *valid_traces += 1;
            assert!(trace.len() <= 4);
            assert_eq!(sort_events_by_rank(trace), *trace);
            if is_unwinding_status(status) {
                assert!(unwinding);
            }
        }
        if trace.len() == 5 {
            return;
        }
        for ev in EventKind::ALL {
            trace.push(ev);
            check_traces(trace, checks, valid_traces);
            trace.pop();
        }
    }
    check_traces(&mut trace, &mut checks, &mut valid_traces);
    assert_eq!(valid_traces, 7);

    for p in LoadStatus::ALL {
        for c in LoadStatus::ALL {
            let ok = recovery_validate_parent(p, c);
            if c == LoadStatus::NeverStarted {
                assert!(ok);
            }
            checks += 1;
        }
    }

    SelfTestResult {
        domain_id: "storage",
        rule_id: "VC105",
        rust_crate: "vericore-storage",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "ClawVM 3-phase OCC + dirty-block frontier selector and 9,331 Steno saga traces verified".into(),
    }
}

fn self_test_sql() -> SelfTestResult {
    let start = Instant::now();
    let mut checks = 0usize;

    assert!(!check_not_in_to_not_exists_soundness(false, true));
    assert!(check_not_in_to_not_exists_soundness(true, true));
    assert_eq!(sql_not_in(Some(1), &[Some(2), None]), Val3::Unknown);
    assert_eq!(sql_not_exists(Some(1), &[Some(2), None]), Val3::True);
    assert!(!is_distinct_from(None, None) && is_distinct_from(Some(1), None));
    checks += 5;

    let vals = [Some(0), Some(1), Some(2)];
    for &a in &vals {
        for &b in &vals {
            for &c in &vals {
                let table = [a, b, c];
                for &x in &vals {
                    assert_eq!(sql_not_in(x, &table), not3(sql_in(x, &table)));
                    assert_eq!(
                        sql_not_in(x, &table).where_passes(),
                        sql_not_exists(x, &table).where_passes()
                    );
                    checks += 2;
                }
            }
        }
    }

    let rows = [
        TenantRow {
            row_id: 1,
            tenant_id: 7,
            payload: 10,
        },
        TenantRow {
            row_id: 2,
            tenant_id: 8,
            payload: 20,
        },
    ];
    for v in Val3::ALL {
        let kept = enforce_rls_conjunction(7, &rows, |_| v);
        assert!(kept.iter().all(|r| r.tenant_id == 7));
        checks += 1;
    }

    SelfTestResult {
        domain_id: "sql",
        rule_id: "VC106",
        rust_crate: "vericore-sql",
        passed: true,
        checks_executed: checks,
        duration_us: start.elapsed().as_micros(),
        detail: "Kleene 3VL nullable counterexample, exhaustive NOT NULL equivalence, and RLS non-interference verified".into(),
    }
}

fn self_test_automata() -> SelfTestResult {
    let start = Instant::now();
    let expected_a051023 = [1u8, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1];
    assert_eq!(
        rule30_center_column(expected_a051023.len()),
        expected_a051023
    );

    let bg = BitRow::deterministic_chaotic(512, 0x517C_C1B7);
    let cone = perturbation_cone(RULE_30, &bg, 256, 128, 64);
    assert_eq!(cone.light_cone_violations, 0);

    let init_ca = SecondOrderAutomaton::new(
        RULE_30,
        BitRow::deterministic_chaotic(256, 0x1234),
        BitRow::structured_low_entropy(256),
    );
    let mut ca = init_ca.clone();
    ca.evolve_forward(400);
    ca.reverse_time();
    ca.evolve_forward(400);
    ca.reverse_time();
    assert_eq!(ca.phase_space_hamming_distance(&init_ca), 0);

    let init_gas = HppGas::chamber_expansion(32, 32, 0x9988);
    let mut gas = init_gas.clone();
    gas.evolve_forward(32);
    gas.reverse_time();
    gas.evolve_forward(32);
    gas.reverse_time();
    assert_eq!(gas.hamming_distance(&init_gas), 0);

    let rev = audit_second_order_ring_landauer(RULE_30, 5, DEFAULT_TEMPERATURE_K);
    let hpp = audit_margolus_4x4_landauer(MargolusRule::HppGas, DEFAULT_TEMPERATURE_K);
    let irr = audit_elementary_ring_landauer(RULE_30, 10, DEFAULT_TEMPERATURE_K);
    assert!(rev.is_bijective && rev.bits_erased_per_step == 0.0);
    assert!(hpp.is_bijective && hpp.bits_erased_per_step == 0.0);
    assert!(!irr.is_bijective && irr.landauer_min_joules_per_step > 0.0);

    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );

    // 68 CompositionalGridSynth checks: exhaustive 8x8 D4 group action + canonicalization & observational pruning
    let sample_grid = Grid::new(2, 3, vec![1, 2, 3, 4, 5, 0]).expect("2x3");
    let mut synth_checks = 0usize;
    for &a in &D4Op::ALL {
        for &b in &D4Op::ALL {
            assert_eq!(
                a.then(b).apply(&sample_grid),
                b.apply(&a.apply(&sample_grid))
            );
            synth_checks += 1;
        }
    }
    let raw_prog = vec![
        GridStep::Spatial(D4Op::Rot90),
        GridStep::Color(ColorOp::Recolor { src: 2, dst: 7 }),
        GridStep::Spatial(D4Op::Rot270),
        GridStep::Color(ColorOp::Recolor { src: 2, dst: 5 }),
    ];
    let canon = canonicalize_grid_prog(&raw_prog);
    assert_eq!(
        canon.eval(&sample_grid),
        eval_grid_steps(&raw_prog, &sample_grid)
    );
    assert!(canon.mdl_cost() <= 2);
    let sym_in = Grid::new(2, 2, vec![1, 1, 2, 2]).expect("2x2");
    let sym_out = sym_in.flip_v();
    let prune_rep = prune_grid_candidates(
        &[
            vec![GridStep::Spatial(D4Op::Rot180)],
            vec![GridStep::Spatial(D4Op::FlipV)],
        ],
        &[(sym_in, sym_out)],
    );
    assert!(prune_rep.demos_reachable && prune_rep.observationally_unique == 1);
    synth_checks += 4;
    assert_eq!(synth_checks, 68);

    SelfTestResult {
        domain_id: "automata",
        rule_id: "VC107",
        rust_crate: "vericore-automata",
        passed: true,
        checks_executed: 128 + 800 + 64 + (1 << 10) + (1 << 16) + 1 + synth_checks,
        duration_us: start.elapsed().as_micros(),
        detail: "Rule 30 light-cone, 2nd-order & HPP time-reversal, Landauer audit, D4 grid pruning, and SHA-256 verified".into(),
    }
}

fn self_test_circuit() -> SelfTestResult {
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

fn self_test_ifc() -> SelfTestResult {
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

fn self_test_cps() -> SelfTestResult {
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

/// Render `self-test` results in table or JSON format.
#[must_use]
pub fn render_self_tests(results: &[SelfTestResult], format: TableOrJson) -> String {
    match format {
        TableOrJson::Table => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "{:<11} {:<20} {:<6} {:>10} {:>10}  DETAIL",
                "DOMAIN", "RUST CRATE", "STATUS", "CHECKS", "TIME (us)"
            );
            let _ = writeln!(out, "{}", "-".repeat(112));
            let mut total_us = 0u128;
            let mut total_checks = 0usize;
            for r in results {
                total_us += r.duration_us;
                total_checks += r.checks_executed;
                let status = if r.passed { "PASS" } else { "FAIL" };
                let _ = writeln!(
                    out,
                    "{:<11} {:<20} {:<6} {:>10} {:>10}  {}",
                    r.domain_id, r.rust_crate, status, r.checks_executed, r.duration_us, r.detail
                );
            }
            let _ = writeln!(out, "{}", "-".repeat(112));
            let all_ok = results.iter().all(|r| r.passed);
            let _ = writeln!(
                out,
                "TOTAL: {}/{} domains PASS | {} invariant checks | {} us",
                results.iter().filter(|r| r.passed).count(),
                results.len(),
                total_checks,
                total_us
            );
            assert!(all_ok);
            out
        }
        TableOrJson::Json => {
            let mut out = String::from("[\n");
            for (idx, r) in results.iter().enumerate() {
                let comma = if idx + 1 < results.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "  {{\n    \"domain\": \"{}\",\n    \"ruleId\": \"{}\",\n    \"rustCrate\": \"{}\",\n    \"status\": \"{}\",\n    \"checksExecuted\": {},\n    \"durationUs\": {},\n    \"detail\": \"{}\"\n  }}{comma}",
                    json_escape(r.domain_id),
                    json_escape(r.rule_id),
                    json_escape(r.rust_crate),
                    if r.passed { "PASS" } else { "FAIL" },
                    r.checks_executed,
                    r.duration_us,
                    json_escape(&r.detail),
                );
            }
            out.push_str("]\n");
            out
        }
    }
}

fn normalize_lf_bytes(raw: &[u8]) -> Vec<u8> {
    if !raw.contains(&b'\r') {
        return raw.to_vec();
    }
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n') {
            out.push(b'\n');
            i += 2;
        } else {
            out.push(raw[i]);
            i += 1;
        }
    }
    out
}

fn to_posix_rel_path(base: &Path, full: &Path) -> String {
    let rel = full.strip_prefix(base).unwrap_or(full);
    let mut parts = Vec::new();
    for comp in rel.components() {
        parts.push(comp.as_os_str().to_string_lossy().into_owned());
    }
    parts.join("/")
}

fn collect_files_with_ext(dir: &Path, ext: &str, skip_dirs: &[&str], out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            let name = path
                .file_name()
                .map(|n| n.to_string_lossy())
                .unwrap_or_default();
            if skip_dirs.iter().any(|&s| s == name.as_ref()) || name.starts_with('.') {
                continue;
            }
            collect_files_with_ext(&path, ext, skip_dirs, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some(ext) {
            out.push(path);
        }
    }
}

/// Strip Lean 4 line comments (`--`), nested block comments (`/- ... -/`), char literals,
/// and string literals, returning non-comment code text.
fn strip_lean_comments_and_literals(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut stripped = Vec::with_capacity(bytes.len());
    let mut i = 0;
    let mut block_depth = 0usize;

    while i < bytes.len() {
        if block_depth > 0 {
            if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'-') {
                block_depth += 1;
                i += 2;
            } else if bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'/') {
                block_depth -= 1;
                i += 2;
                stripped.push(b' ');
            } else {
                if bytes[i] == b'\n' {
                    stripped.push(b'\n');
                }
                i += 1;
            }
            continue;
        }

        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'-') {
            block_depth = 1;
            i += 2;
            continue;
        }
        if bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'-') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'"' {
            stripped.push(b' ');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    if bytes[i] == b'\n' {
                        stripped.push(b'\n');
                    }
                    i += 1;
                }
            }
            continue;
        }
        // Single-character literal `'c'` or `'\n'` (preserve prime `'a` on identifiers)
        if bytes[i] == b'\'' {
            let prev_is_ident = i > 0
                && (bytes[i - 1].is_ascii_alphanumeric()
                    || bytes[i - 1] == b'_'
                    || bytes[i - 1] == b'\'');
            if !prev_is_ident {
                if bytes.get(i + 1) == Some(&b'\\') {
                    let mut j = i + 2;
                    while j < bytes.len() && bytes[j] != b'\'' && bytes[j] != b'\n' {
                        j += 1;
                    }
                    if bytes.get(j) == Some(&b'\'') {
                        stripped.push(b' ');
                        i = j + 1;
                        continue;
                    }
                } else if let Some(rest) = src.get(i + 1..) {
                    let mut chars = rest.chars();
                    if let Some(ch) = chars.next() {
                        if ch != '\n' && chars.next() == Some('\'') {
                            stripped.push(b' ');
                            i += 1 + ch.len_utf8() + 1;
                            continue;
                        }
                    }
                }
            }
        }

        stripped.push(bytes[i]);
        i += 1;
    }

    String::from_utf8_lossy(&stripped).into_owned()
}

/// Count `theorem`, `lemma`, `sorry`, and forbidden Lean 4 kernel-bypass exploit tokens
/// (`@[extern`, `@[implemented_by`, `@[csimp`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
/// `native_decide`, `Classical.choice`) outside comments and string literals.
#[must_use]
pub fn count_lean_declarations_and_exploits(src: &str) -> (usize, usize, usize, usize) {
    let text = strip_lean_comments_and_literals(src);
    let mut theorems = 0usize;
    let mut lemmas = 0usize;
    let mut sorries = 0usize;
    let mut exploits = 0usize;

    for token in text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'')) {
        match token {
            "theorem" => theorems += 1,
            "lemma" => lemmas += 1,
            "sorry" => sorries += 1,
            _ => {}
        }
    }

    // Dotted and standalone kernel-bypass identifiers
    for raw_tok in text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'' || c == '.'))
    {
        // Leading `.` denotes an enum constructor such as `.classicalChoice`; only trim trailing `.`
        let tok = raw_tok.trim_end_matches('.');
        match tok {
            "native_decide" | "Lean.ofReduceBool" | "ofReduceBool" | "Lean.trustCompiler"
            | "trustCompiler" | "Classical.choice" => {
                exploits += 1;
            }
            _ => {}
        }
    }

    // Attribute-based kernel bypasses: `@[extern ...]`, `@[implemented_by ...]`, `@[csimp ...]`
    // and `attribute [extern ...]`, `attribute [implemented_by ...]`, `attribute [csimp ...]`.
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let attr_open = if bytes[i] == b'@' {
            let mut j = i + 1;
            while j < bytes.len() && (bytes[j] == b' ' || bytes[j] == b'\t') {
                j += 1;
            }
            if bytes.get(j) == Some(&b'[') {
                Some(j + 1)
            } else {
                None
            }
        } else if bytes[i..].starts_with(b"attribute")
            && (i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_'))
            && !bytes
                .get(i + 9)
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
        {
            let mut j = i + 9;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if bytes.get(j) == Some(&b'[') {
                Some(j + 1)
            } else {
                None
            }
        } else {
            None
        };

        if let Some(start_inner) = attr_open {
            let mut end_inner = start_inner;
            let mut bracket_depth = 1usize;
            while end_inner < bytes.len() && bracket_depth > 0 {
                if bytes[end_inner] == b'[' {
                    bracket_depth += 1;
                } else if bytes[end_inner] == b']' {
                    bracket_depth -= 1;
                    if bracket_depth == 0 {
                        break;
                    }
                } else if bytes[end_inner] == b'\n' && bracket_depth == 1 {
                    // Guard against unclosed `@[extern` test snippets on a single line
                    break;
                }
                end_inner += 1;
            }
            let slice = &text[start_inner..end_inner];
            for attr_tok in slice.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'')) {
                if matches!(attr_tok, "extern" | "implemented_by" | "csimp") {
                    exploits += 1;
                }
            }
            i = end_inner.saturating_add(1);
            continue;
        }
        i += 1;
    }

    (theorems, lemmas, sorries, exploits)
}

/// Scan a Lean 4 proof directory for `.lean` files, counting `theorem`/`lemma` declarations,
/// `sorry` placeholders, and kernel-bypass exploit tokens, and computing deterministic
/// per-file and Merkle SHA-256 digests.
#[must_use]
pub fn scan_lean_dir(lean_dir: &Path) -> LeanScanReport {
    if !lean_dir.is_dir() {
        return LeanScanReport {
            lean_dir_present: false,
            files: Vec::new(),
            total_theorems: 0,
            total_lemmas: 0,
            total_sorry_tokens: 0,
            total_exploit_tokens: 0,
            merkle_sha256: sha256_hex(b""),
        };
    }

    let mut paths = Vec::new();
    collect_files_with_ext(lean_dir, "lean", &[".lake", "build"], &mut paths);

    let mut files = Vec::with_capacity(paths.len());
    for p in paths {
        let Ok(raw) = fs::read(&p) else {
            continue;
        };
        let norm = normalize_lf_bytes(&raw);
        let digest = sha256_hex(&norm);
        let text = String::from_utf8_lossy(&norm);
        let (theorem_count, lemma_count, sorry_count, exploit_token_count) =
            count_lean_declarations_and_exploits(&text);
        let rel_path = to_posix_rel_path(lean_dir, &p);
        files.push(LeanFileDigest {
            rel_path,
            sha256: digest,
            theorem_count,
            lemma_count,
            sorry_count,
            exploit_token_count,
        });
    }

    files.sort_by(|a, b| a.rel_path.cmp(&b.rel_path));

    let mut merkle_manifest = String::new();
    let mut total_theorems = 0usize;
    let mut total_lemmas = 0usize;
    let mut total_sorry_tokens = 0usize;
    let mut total_exploit_tokens = 0usize;

    for f in &files {
        total_theorems += f.theorem_count;
        total_lemmas += f.lemma_count;
        total_sorry_tokens += f.sorry_count;
        total_exploit_tokens += f.exploit_token_count;
        let _ = writeln!(merkle_manifest, "{}:{}", f.rel_path, f.sha256);
    }

    LeanScanReport {
        lean_dir_present: true,
        files,
        total_theorems,
        total_lemmas,
        total_sorry_tokens,
        total_exploit_tokens,
        merkle_sha256: sha256_hex(merkle_manifest.as_bytes()),
    }
}

/// Lexically scan Rust source text (skipping line comments, nested block comments, raw/normal
/// string literals, and char literals while preserving lifetimes) to count exact occurrences
/// of the forbidden low-level keyword (`u-n-s-a-f-e`).
#[must_use]
pub fn count_forbidden_rust_tokens(src: &str) -> usize {
    const FORBIDDEN_KW: &[u8] = b"unsafe";
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut count = 0usize;

    while i < bytes.len() {
        // Line comment
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let mut depth = 1usize;
            i += 2;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: r#"..."# or br#"..."#
        if bytes[i] == b'r' || (bytes[i] == b'b' && bytes.get(i + 1) == Some(&b'r')) {
            let start_hashes = if bytes[i] == b'b' { i + 2 } else { i + 1 };
            let mut hashes = 0usize;
            while bytes.get(start_hashes + hashes) == Some(&b'#') {
                hashes += 1;
            }
            if bytes.get(start_hashes + hashes) == Some(&b'"') {
                i = start_hashes + hashes + 1;
                'raw_scan: while i < bytes.len() {
                    if bytes[i] == b'"' {
                        let mut matched = 0usize;
                        while matched < hashes && bytes.get(i + 1 + matched) == Some(&b'#') {
                            matched += 1;
                        }
                        if matched == hashes {
                            i += 1 + hashes;
                            break 'raw_scan;
                        }
                    }
                    i += 1;
                }
                continue;
            }
        }
        // Standard or byte string literal
        if bytes[i] == b'"' || (bytes[i] == b'b' && bytes.get(i + 1) == Some(&b'"')) {
            i += if bytes[i] == b'b' { 2 } else { 1 };
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Char literal vs lifetime ('a vs 'x' or '\n')
        if bytes[i] == b'\'' {
            if bytes.get(i + 1) == Some(&b'\\') {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\'' && bytes[i] != b'\n' {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                }
                continue;
            }
            if let Some(rest) = src.get(i + 1..) {
                let mut chars = rest.chars();
                if let Some(ch) = chars.next() {
                    if chars.next() == Some('\'') {
                        i += 1 + ch.len_utf8() + 1;
                        continue;
                    }
                }
            }
            i += 1;
            continue;
        }

        // Identifier / keyword token
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if &bytes[start..i] == FORBIDDEN_KW {
                count += 1;
            }
            continue;
        }

        i += 1;
    }

    count
}

/// Scan `crates/` for `.rs` files, computing per-file, per-crate, and aggregate SHA-256
/// Merkle digests and verifying zero forbidden Rust tokens.
#[must_use]
pub fn scan_crates_dir(crates_dir: &Path) -> CratesScanReport {
    if !crates_dir.is_dir() {
        return CratesScanReport {
            crates_dir_present: false,
            files: Vec::new(),
            crates: Vec::new(),
            total_forbidden_tokens: 0,
            merkle_sha256: sha256_hex(b""),
        };
    }

    let Ok(entries) = fs::read_dir(crates_dir) else {
        return CratesScanReport {
            crates_dir_present: false,
            files: Vec::new(),
            crates: Vec::new(),
            total_forbidden_tokens: 0,
            merkle_sha256: sha256_hex(b""),
        };
    };

    let mut crate_dirs: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.is_dir())
        .collect();
    crate_dirs.sort();

    let mut all_files = Vec::new();
    let mut crate_summaries = Vec::new();
    let mut total_forbidden_tokens = 0usize;
    let mut workspace_manifest = String::new();

    for cdir in crate_dirs {
        let crate_name = cdir
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        if crate_name.starts_with('.') || crate_name == "target" {
            continue;
        }

        let mut rs_paths = Vec::new();
        collect_files_with_ext(&cdir, "rs", &["target"], &mut rs_paths);

        let mut crate_files = Vec::with_capacity(rs_paths.len());
        for p in rs_paths {
            let Ok(raw) = fs::read(&p) else {
                continue;
            };
            let norm = normalize_lf_bytes(&raw);
            let sha256 = sha256_hex(&norm);
            let text = String::from_utf8_lossy(&norm);
            let forbidden_token_count = count_forbidden_rust_tokens(&text);
            let rel_path = to_posix_rel_path(crates_dir, &p);
            crate_files.push(RustFileDigest {
                crate_name: crate_name.clone(),
                rel_path,
                sha256,
                forbidden_token_count,
            });
        }

        crate_files.sort_by(|a, b| a.rel_path.cmp(&b.rel_path));
        let mut crate_manifest = String::new();
        let mut crate_forbidden = 0usize;
        for f in &crate_files {
            crate_forbidden += f.forbidden_token_count;
            let _ = writeln!(crate_manifest, "{}:{}", f.rel_path, f.sha256);
            let _ = writeln!(workspace_manifest, "{}:{}", f.rel_path, f.sha256);
        }

        total_forbidden_tokens += crate_forbidden;
        crate_summaries.push(CrateDigest {
            crate_name,
            file_count: crate_files.len(),
            forbidden_token_count: crate_forbidden,
            merkle_sha256: sha256_hex(crate_manifest.as_bytes()),
        });
        all_files.extend(crate_files);
    }

    CratesScanReport {
        crates_dir_present: true,
        files: all_files,
        crates: crate_summaries,
        total_forbidden_tokens,
        merkle_sha256: sha256_hex(workspace_manifest.as_bytes()),
    }
}

fn default_workspace_root() -> PathBuf {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .unwrap_or(manifest_dir)
        .to_path_buf()
}

/// Build the full [`VerificationCertificate`] across `lean_dir`, `crates_dir`, and all 10
/// runtime differential self-tests.
#[must_use]
pub fn build_certificate(
    lean_dir: Option<&Path>,
    crates_dir: Option<&Path>,
) -> VerificationCertificate {
    let ws_root = default_workspace_root();

    let resolved_lean = match lean_dir {
        Some(p) => p.to_path_buf(),
        None => {
            let cwd_lean = PathBuf::from("lean");
            if cwd_lean.is_dir() {
                cwd_lean
            } else {
                ws_root.join("lean")
            }
        }
    };

    let resolved_crates = match crates_dir {
        Some(p) => p.to_path_buf(),
        None => {
            let cwd_crates = PathBuf::from("crates");
            if cwd_crates.is_dir() {
                cwd_crates
            } else {
                ws_root.join("crates")
            }
        }
    };

    let lean = scan_lean_dir(&resolved_lean);
    let rust = scan_crates_dir(&resolved_crates);
    let self_tests = run_all_self_tests();

    let all_tests_passed = self_tests.iter().all(|t| t.passed);
    let all_passed = all_tests_passed
        && rust.crates_dir_present
        && rust.total_forbidden_tokens == 0
        && lean.total_sorry_tokens == 0
        && lean.total_exploit_tokens == 0;

    let root_payload = format!(
        "vericore:{}\nlean_merkle:{}\ncrates_merkle:{}\ntheorems:{}\nlemmas:{}\nsorry:{}\nlean_exploits:{}\nrust_forbidden:{}\nself_tests_passed:{}\n",
        env!("CARGO_PKG_VERSION"),
        lean.merkle_sha256,
        rust.merkle_sha256,
        lean.total_theorems,
        lean.total_lemmas,
        lean.total_sorry_tokens,
        lean.total_exploit_tokens,
        rust.total_forbidden_tokens,
        all_tests_passed,
    );
    let certificate_merkle_sha256 = sha256_hex(root_payload.as_bytes());

    VerificationCertificate {
        lean,
        rust,
        self_tests,
        certificate_merkle_sha256,
        all_passed,
    }
}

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
            "      {{ \"path\": \"{}\", \"sha256\": \"{}\", \"theorems\": {}, \"lemmas\": {}, \"sorryTokens\": {}, \"exploitTokens\": {} }}{comma}",
            json_escape(&f.rel_path),
            f.sha256,
            f.theorem_count,
            f.lemma_count,
            f.sorry_count,
            f.exploit_token_count,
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
        "- Lean 4 proof modules: `{}` files, `{}` theorems, `{}` lemmas, `{}` sorry tokens, `{}` exploit tokens (`{}`)",
        cert.lean.files.len(),
        cert.lean.total_theorems,
        cert.lean.total_lemmas,
        cert.lean.total_sorry_tokens,
        cert.lean.total_exploit_tokens,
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

    // Artifacts array (Lean 4 files + Rust files with SHA-256 hashes)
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

    // Results array (SARIF 2.1.0 compliant: kind "pass" uses level "none", kind "fail" uses level "error")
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

    // Invocations array carrying deterministic Merkle certificate metadata
    let _ = writeln!(
        out,
        "      \"invocations\": [\n        {{\n          \"executionSuccessful\": {},\n          \"properties\": {{\n            \"certificateMerkleSha256\": \"{}\",\n            \"leanMerkleSha256\": \"{}\",\n            \"cratesMerkleSha256\": \"{}\",\n            \"leanFileCount\": {},\n            \"leanTheoremCount\": {},\n            \"leanLemmaCount\": {},\n            \"leanDeclarationCount\": {},\n            \"leanSorryTokenCount\": {},\n            \"leanExploitTokenCount\": {},\n            \"rustCrateCount\": {},\n            \"rustFileCount\": {},\n            \"rustUnsafeTokenCount\": {},\n            \"domainsVerified\": {}\n          }}\n        }}\n      ]",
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
        cert.rust.crates.len(),
        cert.rust.files.len(),
        cert.rust.total_forbidden_tokens,
        cert.self_tests.len(),
    );
    out.push_str("    }\n  ]\n}\n");
    out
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
        Command::Invoke { payload } => {
            let raw = match payload {
                Some(p) => p,
                None => {
                    use std::io::Read as _;
                    let mut buf = String::new();
                    std::io::stdin()
                        .read_to_string(&mut buf)
                        .map_err(|e| format!("failed to read invoke payload from stdin: {e}"))?;
                    buf
                }
            };
            let mut resp = vericore_wasm::invoke_command(&raw);
            if !resp.ends_with('\n') {
                resp.push('\n');
            }
            if resp.contains("\"ok\":true") {
                Ok(resp)
            } else {
                Err(resp)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        fs::write(temp_dir.join("ExploitAttempt.lean"), exploit_src.as_bytes())
            .expect("write exploit");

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
        assert!(
            demo_table.contains("SUMMARY: 10/10 live Naive-vs-VeriCore demonstrations verified")
        );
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
}

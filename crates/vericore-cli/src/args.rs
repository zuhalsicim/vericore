// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Command-line argument parser, typo-tolerant domain resolver, and help text.

use std::path::PathBuf;

use crate::explain::ExplainFormat;
use crate::DOMAINS;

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

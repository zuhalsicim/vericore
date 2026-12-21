// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Newline-delimited UTF-8 command router for VeriCore's WebAssembly and C11/C++20 FFI.

use std::fmt::Write as _;

use crate::domains;
use crate::json::{error_json, json_escape};

/// Pure Rust command dispatcher used by both the WASM/C byte-buffer FFI and native tests.
///
/// Protocol format:
/// `"command\narg1\narg2..."` -> UTF-8 JSON string.
#[must_use]
pub fn invoke_command(raw_input: &str) -> String {
    let lines: Vec<&str> = raw_input.split('\n').collect();
    let cmd = lines.first().copied().unwrap_or("").trim();
    let args = if lines.len() > 1 { &lines[1..] } else { &[] };

    if cmd.is_empty() {
        return error_json(
            "",
            "Empty command; expected self_test, pipeline, or one of the 10 domains.",
        );
    }

    let result = match cmd {
        "self_test" | "self-test" => handle_self_test(),
        "crypto" => domains::crypto::handle_crypto(args),
        "gpu_alloc" | "gpu-alloc" => domains::gpu_alloc::handle_gpu_alloc(args),
        "virtio" => domains::virtio::handle_virtio(args),
        "prob" => domains::prob::handle_prob(args),
        "storage" => domains::storage::handle_storage(args),
        "sql" => domains::sql::handle_sql(args),
        "automata" => domains::automata::handle_automata(args),
        "circuit" => domains::circuit::handle_circuit(args),
        "ifc" => domains::ifc::handle_ifc(args),
        "cps" => domains::cps::handle_cps(args),
        "ldlt" => domains::cps::handle_ldlt_rpc(args),
        "frechet" => domains::prob::handle_frechet_rpc(args),
        "pipeline" => domains::pipeline::handle_pipeline(args),
        other => Err(format!(
            "Unknown command '{other}'. Expected self_test, crypto, gpu_alloc, virtio, prob, storage, sql, automata, circuit, ifc, cps, ldlt, frechet, or pipeline."
        )),
    };

    match result {
        Ok(json) => json,
        Err(msg) => error_json(cmd, &msg),
    }
}

fn handle_self_test() -> Result<String, String> {
    let suites = [
        domains::crypto::wasm_self_test_crypto(),
        domains::gpu_alloc::wasm_self_test_gpu_alloc(),
        domains::virtio::wasm_self_test_virtio(),
        domains::prob::wasm_self_test_prob(),
        domains::storage::wasm_self_test_storage(),
        domains::sql::wasm_self_test_sql(),
        domains::automata::wasm_self_test_automata(),
        domains::circuit::wasm_self_test_circuit(),
        domains::ifc::wasm_self_test_ifc(),
        domains::cps::wasm_self_test_cps(),
    ];

    let all_passed = suites.iter().all(|s| s.passed);
    let total_checks: usize = suites.iter().map(|s| s.checks).sum();

    let mut out = String::with_capacity(1536);
    let _ = write!(
        out,
        "{{\"ok\":true,\"command\":\"self_test\",\"version\":\"{}\",\"allPassed\":{},\"domainsVerified\":{},\"totalChecks\":{},\"domains\":[",
        json_escape(env!("CARGO_PKG_VERSION")),
        all_passed,
        suites.len(),
        total_checks
    );
    for (idx, s) in suites.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"domain\":\"{}\",\"ruleId\":\"{}\",\"rustCrate\":\"{}\",\"passed\":{},\"checks\":{},\"detail\":\"{}\"}}",
            json_escape(s.domain),
            json_escape(s.rule_id),
            json_escape(s.rust_crate),
            s.passed,
            s.checks,
            json_escape(&s.detail)
        );
    }
    out.push_str("]}");
    Ok(out)
}

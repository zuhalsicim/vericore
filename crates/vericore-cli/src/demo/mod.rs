// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Live side-by-side "Naive / Unverified Behavior vs. VeriCore Verified Guard"
//! demonstrations across all 10 verified domains (`vericore demo`) plus the
//! 5-stage cross-domain pipeline (`vericore demo pipeline`).

pub mod cps_pipeline;
pub mod formal;
pub mod systems;

use std::fmt::Write as _;

pub use cps_pipeline::run_pipeline_demo;

use crate::{json_escape, TableOrJson};

/// Live side-by-side outcome comparing a naive unverified implementation against VeriCore.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemoRecord {
    pub domain_id: &'static str,
    pub rule_id: &'static str,
    pub rust_module: &'static str,
    pub scenario: String,
    pub naive_behavior: String,
    pub verified_guard: String,
    pub guarded: bool,
}

/// One stage in the multi-domain verification pipeline (`vericore demo pipeline`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PipelineStageRecord {
    pub stage: usize,
    pub domain_id: &'static str,
    pub rule_id: &'static str,
    pub check_summary: String,
    pub stage_sha256: String,
    pub passed: bool,
}

/// Complete multi-stage pipeline execution report (`IFC -> SQL RLS -> CPS LDLT -> VirtIO MMIO -> SHA-256 Merkle`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PipelineDemoReport {
    pub stages: Vec<PipelineStageRecord>,
    pub merkle_root_sha256: String,
    pub all_passed: bool,
}

type DemoBuilder = fn() -> DemoRecord;

/// Run live side-by-side Naive-vs-VeriCore demonstrations for one resolved domain or all 10 domains.
#[must_use]
pub fn run_demos(domain_id: Option<&str>) -> Vec<DemoRecord> {
    let builders: [(&str, DemoBuilder); 10] = [
        ("crypto", systems::demo_crypto),
        ("gpu-alloc", systems::demo_gpu_alloc),
        ("virtio", systems::demo_virtio),
        ("prob", formal::demo_prob),
        ("storage", systems::demo_storage),
        ("sql", formal::demo_sql),
        ("automata", systems::demo_automata),
        ("circuit", formal::demo_circuit),
        ("ifc", formal::demo_ifc),
        ("cps", cps_pipeline::demo_cps),
    ];

    let mut out = Vec::new();
    for (id, run_fn) in builders {
        if domain_id.is_none_or(|target| target == id) {
            out.push(run_fn());
        }
    }
    out
}

/// Render `vericore demo pipeline` in scannable table or JSON format.
#[must_use]
pub fn render_pipeline_demo(report: &PipelineDemoReport, format: TableOrJson) -> String {
    match format {
        TableOrJson::Table => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "VERICORE 5-STAGE VERIFICATION PIPELINE (IFC -> SQL RLS -> CPS LDLT -> VIRTIO MMIO -> SHA-256)"
            );
            let _ = writeln!(out, "{}", "=".repeat(96));
            for st in &report.stages {
                let status = if st.passed { "PASS" } else { "FAIL" };
                let _ = writeln!(
                    out,
                    "Stage {} [{}] {:<9} | {} | sha256: {}",
                    st.stage,
                    st.rule_id,
                    st.domain_id,
                    status,
                    &st.stage_sha256[..16]
                );
                let _ = writeln!(out, "  Detail : {}", st.check_summary);
                let _ = writeln!(out, "{}", "-".repeat(96));
            }
            let passed_count = report.stages.iter().filter(|s| s.passed).count();
            let _ = writeln!(
                out,
                "PIPELINE SUMMARY: {}/{} stages PASS | Merkle SHA-256: {}",
                passed_count,
                report.stages.len(),
                report.merkle_root_sha256
            );
            out
        }
        TableOrJson::Json => {
            let mut out = String::new();
            let _ = writeln!(out, "{{");
            let _ = writeln!(out, "  \"pipeline\": \"ifc->sql->cps->virtio->sha256\",");
            let _ = writeln!(
                out,
                "  \"status\": \"{}\",",
                if report.all_passed { "PASS" } else { "FAIL" }
            );
            let _ = writeln!(
                out,
                "  \"merkleRootSha256\": \"{}\",",
                report.merkle_root_sha256
            );
            out.push_str("  \"stages\": [\n");
            for (idx, st) in report.stages.iter().enumerate() {
                let comma = if idx + 1 < report.stages.len() {
                    ","
                } else {
                    ""
                };
                let _ = writeln!(
                    out,
                    "    {{ \"stage\": {}, \"domain\": \"{}\", \"ruleId\": \"{}\", \"status\": \"{}\", \"sha256\": \"{}\", \"detail\": \"{}\" }}{comma}",
                    st.stage,
                    json_escape(st.domain_id),
                    json_escape(st.rule_id),
                    if st.passed { "PASS" } else { "FAIL" },
                    st.stage_sha256,
                    json_escape(&st.check_summary),
                );
            }
            out.push_str("  ]\n}\n");
            out
        }
    }
}

/// Render live `vericore demo` comparisons in scannable side-by-side table or JSON format.
#[must_use]
pub fn render_demos(records: &[DemoRecord], format: TableOrJson) -> String {
    match format {
        TableOrJson::Table => {
            let mut out = String::new();
            let _ = writeln!(
                out,
                "VERICORE LIVE SIDE-BY-SIDE DEMO (NAIVE BEHAVIOR VS. VERIFIED GUARD)"
            );
            let _ = writeln!(out, "{}", "=".repeat(96));
            for rec in records {
                let status = if rec.guarded { "GUARDED" } else { "FAILED" };
                let _ = writeln!(
                    out,
                    "[{}] {:<10} ({}) | {}",
                    rec.rule_id, rec.domain_id, rec.rust_module, status
                );
                let _ = writeln!(out, "  Input    : {}", rec.scenario);
                let _ = writeln!(out, "  Naive    : {}", rec.naive_behavior);
                let _ = writeln!(out, "  VeriCore : {}", rec.verified_guard);
                let _ = writeln!(out, "{}", "-".repeat(96));
            }
            let guarded_count = records.iter().filter(|r| r.guarded).count();
            let _ = writeln!(
                out,
                "SUMMARY: {}/{} live Naive-vs-VeriCore demonstrations verified",
                guarded_count,
                records.len()
            );
            out
        }
        TableOrJson::Json => {
            let mut out = String::from("[\n");
            for (idx, rec) in records.iter().enumerate() {
                let comma = if idx + 1 < records.len() { "," } else { "" };
                let _ = writeln!(
                    out,
                    "  {{\n    \"domain\": \"{}\",\n    \"ruleId\": \"{}\",\n    \"rustModule\": \"{}\",\n    \"status\": \"{}\",\n    \"scenario\": \"{}\",\n    \"naiveBehavior\": \"{}\",\n    \"verifiedGuard\": \"{}\"\n  }}{comma}",
                    json_escape(rec.domain_id),
                    json_escape(rec.rule_id),
                    json_escape(rec.rust_module),
                    if rec.guarded { "GUARDED" } else { "FAILED" },
                    json_escape(&rec.scenario),
                    json_escape(&rec.naive_behavior),
                    json_escape(&rec.verified_guard),
                );
            }
            out.push_str("]\n");
            out
        }
    }
}

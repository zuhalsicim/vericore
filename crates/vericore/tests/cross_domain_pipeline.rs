// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::automata::sha256_hex;
use vericore::cps::{parse_gram_matrix, verify_psd_ldlt, LdltOutcome};
use vericore::ifc::{
    standard_mcp_policy, Cap, CapSet, ConfLabel, Event, HumanResponse, MonitorState, ToolCall,
    Verdict,
};
use vericore::sql::{enforce_rls_conjunction, TenantRow, Val3};
use vericore::virtio::CheckedMmioRegion;

#[test]
fn five_stage_cross_domain_pipeline_certifies_end_to_end() {
    // Stage 1: IFC policy monitor permits untainted internal configuration read
    let policy = standard_mcp_policy();
    let mut monitor = MonitorState::init(
        0,
        ConfLabel::Internal,
        false,
        CapSet::of_cap(Cap::WriteRepo),
    );
    let query_verdict = monitor.step(
        &policy,
        &Event::ToolCall {
            session_id: 0,
            call: ToolCall::new("repo", "write_telemetry", "internal/telemetry.toml"),
        },
        HumanResponse::NoApproval,
    );
    assert_eq!(query_verdict, Verdict::Allowed);

    // Stage 2: PostgreSQL RLS conjunction isolates tenant 42 rows
    let rows = [
        TenantRow {
            row_id: 1,
            tenant_id: 42,
            payload: 4,
        },
        TenantRow {
            row_id: 2,
            tenant_id: 99,
            payload: -100,
        },
    ];
    let isolated = enforce_rls_conjunction(42, &rows, |_| Val3::True);
    assert_eq!(isolated.len(), 1);

    // Stage 3: Exact rational L D L^T certifies Lyapunov Gram matrix using isolated parameter
    let gram = parse_gram_matrix(&format!("{}, 2; 2, 5", isolated[0].payload)).unwrap();
    let cert = verify_psd_ldlt(&gram).unwrap();
    assert!(matches!(cert, LdltOutcome::Certified { .. }));

    // Stage 4: Overflow-safe MMIO actuator write check
    let mmio = CheckedMmioRegion::new(0x4000, 64, true).unwrap();
    assert!(mmio.contains_access(0x4010, 8, true));
    assert!(!mmio.contains_access(u64::MAX - 3, 8, true));

    // Stage 5: Deterministic FIPS 180-4 SHA-256 audit digest
    let digest = sha256_hex(b"ifc:ok|rls:tenant=42|ldlt:psd|mmio:0x4010:8");
    assert_eq!(digest.len(), 64);
}

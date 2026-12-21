// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use std::sync::Mutex;

use vericore_wasm::*;

static FFI_TEST_MUTEX: Mutex<()> = Mutex::new(());

#[test]
fn ffi_byte_stream_roundtrip_executes_cleanly() {
    let _lock = FFI_TEST_MUTEX
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    vericore_wasm_reset_input();
    for &b in b"circuit\nH:0,CCX:0:1:2,CCX:0:1:2,CSWAP:0:1:2,CSWAP:0:1:2,CX:0:1" {
        vericore_wasm_push_input_byte(b);
    }
    let out_len = vericore_wasm_invoke();
    assert!(out_len > 20);
    let mut bytes = Vec::with_capacity(out_len as usize);
    for idx in 0..out_len {
        bytes.push(vericore_wasm_read_output_byte(idx));
    }
    assert_eq!(vericore_wasm_read_output_byte(out_len + 5), 0);
    let json = String::from_utf8(bytes).expect("valid utf8 output");
    assert!(json.contains("\"ok\":true"));
    assert!(json.contains("\"optimizedGateCount\":2"));
    assert!(json.contains("\"H:0\""));
    assert!(json.contains("\"CX:0:1\""));
}

#[test]
fn all_twelve_commands_and_c_ffi_aliases_execute_and_emit_clean_json() {
    // Test C11/C++20 vericore_ffi_* byte-buffer aliases & scalar fast-path exports
    {
        let _lock = FFI_TEST_MUTEX
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        vericore_ffi_reset_input();
        for &b in b"pipeline" {
            vericore_ffi_push_input_byte(b);
        }
        let out_len = vericore_ffi_invoke();
        let mut out = Vec::with_capacity(out_len as usize);
        for i in 0..out_len {
            out.push(vericore_ffi_read_output_byte(i));
        }
        let pipe_ffi = String::from_utf8(out).expect("utf8");
        assert!(pipe_ffi.contains("\"allPassed\":true"), "got: {pipe_ffi}");
    }
    assert_eq!(vericore_ffi_ct_is_all_zero_u64(0), 1);
    assert_eq!(vericore_ffi_ct_is_all_zero_u64(1 << 63), 0);
    assert_eq!(vericore_ffi_barrett_reduce(32_000), -1290);
    assert_eq!(
        vericore_ffi_mmio_contains_access(0x1000, 256, 0, u64::MAX - 3, 8, 0),
        0
    );
    assert_eq!(
        vericore_ffi_mmio_contains_access(0x1000, 256, 1, 0x1010, 8, 1),
        1
    );
    assert_eq!(vericore_ffi_sql_not_in_rewrite_sound(0, 1), 0);
    assert_eq!(vericore_ffi_sql_not_in_rewrite_sound(1, 1), 1);
    assert_eq!(
        vericore_ffi_whitney_no_jamming_i64(1, 5, 30, 5, 8, 1, 12, 1),
        0
    );
    assert_eq!(
        vericore_ffi_whitney_no_jamming_i64(1, 5, 30, 5, 8, 1, 15, 1),
        1
    );

    // 1. self_test
    let self_json = invoke_command("self_test");
    assert!(self_json.contains("\"ok\":true"), "got: {self_json}");
    assert!(self_json.contains("\"allPassed\":true"));
    assert!(self_json.contains("\"domainsVerified\":10"));
    assert!(self_json.contains("\"totalChecks\":363113"));

    // 2. crypto
    let crypto_leak = invoke_command("crypto\nmk_live_9f8a7b6c\nmk_live_9f8a0000");
    assert!(crypto_leak.contains("\"ok\":true"));
    assert!(crypto_leak.contains("\"stopByteIndex\":12"));
    assert!(crypto_leak.contains("\"timingLeak\":true"));
    assert!(crypto_leak.contains("\"timingLeakFree\":true"));

    let crypto_match = invoke_command("crypto\n0000\n0000");
    assert!(crypto_match.contains("\"equal\":true"));

    // 3. gpu_alloc
    let gpu_json =
        invoke_command("gpu_alloc\n4096\n1\nlinear:2048,optimal:2048,linear:4096,optimal:8192");
    assert!(gpu_json.contains("\"ok\":true"), "got: {gpu_json}");
    assert!(gpu_json.contains("\"naive\":{\"pageConflicts\":1"));
    assert!(gpu_json.contains("\"verified\":{\"pageConflicts\":0"));
    assert!(gpu_json.contains("\"coalescedFreeBlocks\":1"));

    // 4. virtio
    let virtio_cycle = invoke_command("virtio\n8\n0\n64:NEXT:1,64:NEXT:2,64:NEXT:0,64:NONE:0");
    assert!(virtio_cycle.contains("\"ok\":true"), "got: {virtio_cycle}");
    assert!(virtio_cycle.contains("\"infiniteLoop\":true"));
    assert!(virtio_cycle.contains("\"verdict\":\"CycleDetected\""));

    let virtio_safe = invoke_command("virtio\n8\n0\n64:NEXT:1,128:WRITE:0");
    assert!(
        virtio_safe.contains("\"accepted\":true"),
        "got: {virtio_safe}"
    );

    // 5. prob
    let prob_bad = invoke_command("prob\n17/20\n17/20\n3/5");
    assert!(prob_bad.contains("\"ok\":true"), "got: {prob_bad}");
    assert!(prob_bad.contains("\"coherent\":false"));
    assert!(prob_bad.contains("\"frechetLower\":\"7/10\""));

    let prob_good = invoke_command("prob\n17/20\n17/20\n4/5");
    assert!(prob_good.contains("\"coherent\":true"), "got: {prob_good}");

    // 6. storage (all 4 fault scenarios)
    for scenario in [
        "clean_commit",
        "crash_before_commit",
        "stale_epoch_write",
        "mid_saga_node_failure",
    ] {
        let st_json = invoke_command(&format!("storage\n{scenario}"));
        assert!(
            st_json.contains("\"ok\":true"),
            "storage {scenario} failed: {st_json}"
        );
        assert!(st_json.contains("\"invariantsPreserved\":true"));
    }

    // 7. sql (all 5 rewrite rules)
    for (rule, expect_sound) in [
        ("not_in_nullable", false),
        ("coalesce_predicate", false),
        ("de_morgan_3vl", true),
        ("inner_filter_pushdown", true),
        ("tautology_or_not_null_unsafe", false),
    ] {
        let sql_json = invoke_command(&format!("sql\n{rule}"));
        assert!(
            sql_json.contains("\"ok\":true"),
            "sql {rule} failed: {sql_json}"
        );
        assert!(
            sql_json.contains(&format!("\"sound\":{expect_sound}")),
            "unexpected verdict for {rule}: {sql_json}"
        );
    }

    // 8. automata (both modes)
    let auto_r30 = invoke_command("automata\nrule30\n0x100000000\n12");
    assert!(auto_r30.contains("\"ok\":true"), "got: {auto_r30}");
    assert!(auto_r30.contains("\"lightConeViolations\":0"));

    let auto_rev = invoke_command("automata\nreversible\n0x2026\n16");
    assert!(auto_rev.contains("\"ok\":true"), "got: {auto_rev}");
    assert!(auto_rev.contains("\"roundTripHammingError\":0"));

    // 9. circuit
    let circ_json = invoke_command("circuit\nH:0,CCX:0:1:2,X:5,CCX:1:0:2,CSWAP:3:4:7,CSWAP:3:7:4");
    assert!(circ_json.contains("\"ok\":true"), "got: {circ_json}");
    assert!(circ_json.contains("\"optimizedGateCount\":2"));

    // 10. ifc
    let ifc_json = invoke_command("ifc\ndelegated_secret_exfil\nsub/link\n../../etc/passwd");
    assert!(ifc_json.contains("\"ok\":true"), "got: {ifc_json}");
    assert!(ifc_json.contains("\"mcpExecuted\":false"));
    assert!(ifc_json.contains("\"archiveAccepted\":false"));

    // 11. cps
    let cps_json = invoke_command("cps\n1, 1; 1, 999999/1000000\n1/5, 30, 5, 8, 12");
    assert!(cps_json.contains("\"ok\":true"), "got: {cps_json}");
    assert!(cps_json.contains("\"psdCertified\":false"));
    assert!(cps_json.contains("\"whitneyNoJamming\":false"));

    // 12. pipeline
    let pipe_json = invoke_command("pipeline");
    assert!(pipe_json.contains("\"ok\":true"), "got: {pipe_json}");
    assert!(pipe_json.contains("\"allPassed\":true"));

    // Hygiene & graceful error checks on JSON outputs
    let bad_cmd = invoke_command("nonexistent_cmd");
    assert!(bad_cmd.contains("\"ok\":false"));
    for sample in [
        &self_json,
        &crypto_leak,
        &gpu_json,
        &virtio_cycle,
        &prob_bad,
        &auto_rev,
        &circ_json,
        &ifc_json,
        &cps_json,
        &pipe_json,
    ] {
        assert!(!sample.contains('\u{2014}'), "em-dash forbidden");
        assert!(!sample.contains('\u{2013}'), "en-dash forbidden");
    }
}

#[test]
fn fuzz_adversarial_inputs_utf8_control_bytes_and_domain_edge_cases() {
    // 1. Crypto unequal lengths, last-byte mismatch, control chars (\r, \t, \0), quotes, backslashes, UTF-8
    let c_short = invoke_command("crypto\nabcd\nab");
    assert!(c_short.contains("\"ok\":true"), "got: {c_short}");
    assert!(c_short.contains("\"secretLength\":4,\"candidateLength\":2,\"totalBytes\":4"));
    assert!(c_short.contains("\"naive\":{\"equal\":false,\"bytesInspected\":0"));
    assert!(c_short.contains("\"verified\":{\"equal\":false,\"bytesInspected\":4"));

    let c_long = invoke_command("crypto\nabcd\nabcdef");
    assert!(c_long.contains("\"ok\":true"), "got: {c_long}");
    assert!(c_long.contains("\"secretLength\":4,\"candidateLength\":6,\"totalBytes\":4"));
    assert!(c_long.contains("\"naive\":{\"equal\":false,\"bytesInspected\":0"));
    assert!(c_long.contains("\"verified\":{\"equal\":false,\"bytesInspected\":4"));

    let c_last_byte = invoke_command("crypto\nabcd\nabcX");
    assert!(c_last_byte.contains("\"equal\":false"));
    assert!(c_last_byte.contains("\"stopByteIndex\":3"));
    assert!(c_last_byte.contains("\"timingLeak\":true"));

    // Trailing \r must NOT be stripped from secret or candidate
    let c_cr_mismatch = invoke_command("crypto\nabc\r\nabc");
    assert!(c_cr_mismatch.contains("\"secretLength\":4,\"candidateLength\":3"));
    assert!(c_cr_mismatch.contains("\"verified\":{\"equal\":false"));

    let tricky = "sarma 🥟 \"quote\" \\slash\\ \t\r\x00\x1f\u{2028}\u{2029}";
    let c_utf8 = invoke_command(&format!("crypto\n{tricky}\n{tricky}"));
    assert!(c_utf8.contains("\"ok\":true"), "got: {c_utf8}");
    assert!(c_utf8.contains("\"verified\":{\"equal\":true"));

    // Unknown command with quotes/backslashes/control chars produces escaped error JSON
    let bad_escaped = invoke_command(&format!("bad_{tricky}"));
    assert!(bad_escaped.contains("\"ok\":false"));
    assert!(!bad_escaped.contains('\x00'));
    assert!(!bad_escaped.contains('\u{2028}'));
    assert!(!bad_escaped.contains('\u{2029}'));

    // 2. GPU allocator overflow attacks, size == 0, and hole-reuse conflict with guard=0
    let gpu_zero = invoke_command("gpu_alloc\n4096\n1\nlinear:0");
    assert!(gpu_zero.contains("\"ok\":false"));
    let gpu_huge_align = invoke_command("gpu_alloc\n4096\n1\nlinear:1024:4611686018427387904");
    assert!(gpu_huge_align.contains("\"ok\":false"));
    let gpu_huge_gran = invoke_command("gpu_alloc\n9223372036854775808\n1\nlinear:1024");
    assert!(gpu_huge_gran.contains("\"ok\":false"));
    let gpu_hole_conflict =
        invoke_command("gpu_alloc\n4096\n0\nlinear:100:16,optimal:100:4096,optimal:100:16");
    assert!(
        gpu_hole_conflict.contains("\"ok\":true"),
        "got: {gpu_hole_conflict}"
    );
    assert!(gpu_hole_conflict.contains("\"verified\":{\"pageConflicts\":1"));

    // 3. Probability edge cases: P(A)=0/1, den=0, P(A)>1, P(A)<0, 20-digit ints, malformed signs
    let prob_pa_zero = invoke_command("prob\n0/1\n1/2\n0/1");
    assert!(prob_pa_zero.contains("\"ok\":true"), "got: {prob_pa_zero}");
    assert!(prob_pa_zero.contains("\"coherent\":true"));
    assert!(prob_pa_zero.contains("\"candidateConditional\":\"[0, 1]\""));

    assert!(invoke_command("prob\n1/0\n1/2\n1/4").contains("\"ok\":false"));
    assert!(invoke_command("prob\n5/3\n1/2\n1/4").contains("\"ok\":false"));
    assert!(invoke_command("prob\n-1/3\n1/2\n0").contains("\"ok\":false"));
    assert!(invoke_command("prob\n--0.5\n0.5\n0.25").contains("\"ok\":false"));
    // Huge 20-digit coprime denominators cleanly return overflow error instead of panicking
    let prob_20d = invoke_command(
            "prob\n12345678901234567890/98765432109876543211\n23456789012345678901/98765432109876543213\n1/9",
        );
    assert!(prob_20d.contains("\"ok\":false"));

    // 4. Automata seed=0, steps=0, and steps=64
    let auto_zero_seed = invoke_command("automata\nrule30\n0\n4");
    assert!(auto_zero_seed.contains("\"seedHex\":\"0x0000000000000000\""));
    let auto_steps_0 = invoke_command("automata\nreversible\n0x517cc1b727220a95\n0");
    assert!(auto_steps_0.contains("\"roundTripHammingError\":0"));
    let auto_steps_64 = invoke_command("automata\nreversible\n0x517cc1b727220a95\n64");
    assert!(auto_steps_64.contains("\"roundTripHammingError\":0"));

    // 5. Quantum circuit overlapping vs disjoint wires, CCX/CSWAP symmetry, and Pauli Y
    let circ_overlap = invoke_command("circuit\nCCX:0:1:2,H:0,CCX:0:1:2");
    assert!(
        circ_overlap.contains("\"optimizedGateCount\":3"),
        "got: {circ_overlap}"
    );

    let circ_disjoint = invoke_command("circuit\nCCX:0:1:2,H:3,CCX:0:1:2");
    assert!(
        circ_disjoint.contains("\"optimizedGateCount\":1"),
        "got: {circ_disjoint}"
    );
    assert!(circ_disjoint.contains("\"optimizedGates\":[\"H:3\"]"));

    let circ_ccx_sym = invoke_command("circuit\nCCX:0:1:2,CCX:1:0:2");
    assert!(circ_ccx_sym.contains("\"optimizedGateCount\":0"));

    let circ_ccx_asym = invoke_command("circuit\nCCX:0:1:2,CCX:0:2:1");
    assert!(circ_ccx_asym.contains("\"optimizedGateCount\":2"));

    let circ_cswap_sym = invoke_command("circuit\nCSWAP:0:1:2,CSWAP:0:2:1");
    assert!(circ_cswap_sym.contains("\"optimizedGateCount\":0"));

    let circ_cswap_asym = invoke_command("circuit\nCSWAP:0:1:2,CSWAP:1:0:2");
    assert!(circ_cswap_asym.contains("\"optimizedGateCount\":2"));

    let circ_pauli_y = invoke_command("circuit\nY:2,X:5,Y:2");
    assert!(circ_pauli_y.contains("\"optimizedGates\":[\"X:5\"]"));
}

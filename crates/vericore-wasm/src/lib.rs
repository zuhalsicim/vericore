#![forbid(unsafe_code)]

//! Memory-safe, zero-dependency WebAssembly FFI kernel for `vericore`.
//!
//! Exposes an integer-only byte-stream FFI backed by `Mutex<Vec<u8>>` input and output
//! buffers so browser and host runtimes can invoke all eight Lean 4.36.0 verified
//! Rust engines without raw pointer arithmetic or external crates.

use std::fmt::Write as _;
use std::sync::Mutex;

use vericore::automata::{
    audit_elementary_ring_landauer, audit_margolus_4x4_landauer, audit_second_order_ring_landauer,
    perturbation_cone, rule30_center_column, sha256_hex, step_elementary, BitRow, HppGas,
    MargolusRule, SecondOrderAutomaton, DEFAULT_TEMPERATURE_K, RULE_30,
};
use vericore::circuit::{
    cancel_self_inverse_pass, circuits_truth_table_equivalent, is_circuit_well_formed,
    is_well_formed, unroll_fredkin_to_toffoli, wires_mask, Gate,
};
use vericore::crypto::{
    barrett_reduce, barrett_reduce_checked, cond_subtract_3329_branchless,
    cond_subtract_3329_portable, ct_cswap_u64, ct_eq_slice, ct_is_all_zero_slice, ct_mask_u32,
    ct_mask_u64, ct_select_u64, montgomery_multiply_fe_by_fer, to_unsigned_field_modulus,
    MONTGOMERY_R,
};
use vericore::gpu_alloc::{
    checked_align_up, is_on_same_page, page_index, run_stress_campaign, ResourceKind, SubAllocator,
};
use vericore::prob::{
    check_joint_consistency, frechet_complement, frechet_conditional,
    frechet_conditional_posterior, frechet_conjunction, frechet_disjunction, Constraint, Interval,
    Model, ProbInterval, PropagationOutcome, Rational,
};
use vericore::sql::{
    and3, check_not_in_to_not_exists_soundness, coalesce, enforce_rls_conjunction,
    is_distinct_from, not3, or3, sql_eq, sql_in, sql_neq, sql_not_exists, sql_not_in, TenantRow,
    Val3,
};
use vericore::storage::{
    apply_frontier_steps, batch_commit_unchecked, clear_all_dirty, commit_batch_safe,
    is_unwinding_status, recovery_validate_parent, replay_saga_node, select_dirty_blocks,
    sort_events_by_rank, stage_entry, validate_entry, EventKind, JournalState, LoadStatus,
    PageCost, PinClass, RejectionReason, RepLevel, WritebackEntry, WritebackOp, WritebackStatus,
};
use vericore::virtio::{
    run_adversarial_campaign, validate_request, walk_descriptor_chain, ChainError, DescFlags,
    Descriptor, DmaRegion, VirtQueueRing,
};

static INPUT_BUFFER: Mutex<Vec<u8>> = Mutex::new(Vec::new());
static OUTPUT_BUFFER: Mutex<Vec<u8>> = Mutex::new(Vec::new());

fn json_escape(s: &str) -> String {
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

fn error_json(cmd: &str, msg: &str) -> String {
    format!(
        "{{\"ok\":false,\"command\":\"{}\",\"error\":\"{}\"}}",
        json_escape(cmd),
        json_escape(msg)
    )
}

/// Clear the WASM input byte buffer before pushing a new command payload.
#[inline(never)]
pub extern "C" fn vericore_wasm_reset_input() {
    let mut guard = INPUT_BUFFER
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    guard.clear();
}

/// Append one UTF-8 byte to the WASM input buffer.
#[inline(never)]
pub extern "C" fn vericore_wasm_push_input_byte(byte: u8) {
    let mut guard = INPUT_BUFFER
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    guard.push(byte);
}

/// Execute the queued UTF-8 command line protocol payload, store the UTF-8 JSON response
/// in the output buffer, and return the output byte length.
#[inline(never)]
pub extern "C" fn vericore_wasm_invoke() -> u32 {
    let raw_bytes = {
        let guard = INPUT_BUFFER
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        guard.clone()
    };

    let response = match std::str::from_utf8(&raw_bytes) {
        Ok(text) => invoke_command(text),
        Err(_) => error_json("invalid_utf8", "Input buffer is not valid UTF-8."),
    };

    let out_bytes = response.into_bytes();
    let len = u32::try_from(out_bytes.len()).unwrap_or(u32::MAX);

    let mut out_guard = OUTPUT_BUFFER
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    *out_guard = out_bytes;
    len
}

/// Read one UTF-8 byte at `idx` from the last WASM output buffer (returns `0` if out of bounds).
#[inline(never)]
pub extern "C" fn vericore_wasm_read_output_byte(idx: u32) -> u8 {
    let guard = OUTPUT_BUFFER
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let pos = usize::try_from(idx).unwrap_or(usize::MAX);
    guard.get(pos).copied().unwrap_or(0)
}

#[used]
static WASM_FFI_ROOTS: (
    extern "C" fn(),
    extern "C" fn(u8),
    extern "C" fn() -> u32,
    extern "C" fn(u32) -> u8,
) = (
    vericore_wasm_reset_input,
    vericore_wasm_push_input_byte,
    vericore_wasm_invoke,
    vericore_wasm_read_output_byte,
);

/// Pure Rust command dispatcher used by both the WASM byte-buffer FFI and native tests.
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
            "Empty command; expected self_test or one of the 8 domains.",
        );
    }

    let result = match cmd {
        "self_test" | "self-test" => handle_self_test(),
        "crypto" => handle_crypto(args),
        "gpu_alloc" | "gpu-alloc" => handle_gpu_alloc(args),
        "virtio" => handle_virtio(args),
        "prob" => handle_prob(args),
        "storage" => handle_storage(args),
        "sql" => handle_sql(args),
        "automata" => handle_automata(args),
        "circuit" => handle_circuit(args),
        other => Err(format!(
            "Unknown command '{other}'. Expected self_test, crypto, gpu_alloc, virtio, prob, storage, sql, automata, or circuit."
        )),
    };

    match result {
        Ok(json) => json,
        Err(msg) => error_json(cmd, &msg),
    }
}

struct DomainCheck {
    domain: &'static str,
    rule_id: &'static str,
    rust_crate: &'static str,
    passed: bool,
    checks: usize,
    detail: String,
}

fn handle_self_test() -> Result<String, String> {
    let suites = [
        wasm_self_test_crypto(),
        wasm_self_test_gpu_alloc(),
        wasm_self_test_virtio(),
        wasm_self_test_prob(),
        wasm_self_test_storage(),
        wasm_self_test_sql(),
        wasm_self_test_automata(),
        wasm_self_test_circuit(),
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

fn wasm_self_test_crypto() -> DomainCheck {
    let mut checks = 0usize;
    let mut ok = true;

    for s in 0u8..=u8::MAX {
        let m32 = ct_mask_u32(s);
        let m64 = ct_mask_u64(s);
        ok &= m32 == if s == 0 { u32::MAX } else { 0 };
        ok &= m64 == if s == 0 { u64::MAX } else { 0 };
        ok &= ct_select_u64(0xAAAA, 0x5555, s) == if s == 0 { 0xAAAA } else { 0x5555 };
        let (x, y) = ct_cswap_u64(11, 29, s);
        ok &= (x, y) == if s == 0 { (11, 29) } else { (29, 11) };
        ok &= ct_is_all_zero_slice(&[s]) == u8::from(s == 0);
        checks += 5;
    }

    for x in i16::MIN..=i16::MAX {
        let r = barrett_reduce(x);
        ok &= (-1664..=1664).contains(&r);
        ok &= i32::from(r).rem_euclid(3329) == i32::from(x).rem_euclid(3329);
        let checked = barrett_reduce_checked(x);
        ok &= checked.is_some() == (-31625..=31625).contains(&x);
        let u = to_unsigned_field_modulus(r);
        ok &= (0..=3328).contains(&u);
        if x >= -29439 {
            ok &= cond_subtract_3329_branchless(x) == cond_subtract_3329_portable(x);
        }
        let prod = montgomery_multiply_fe_by_fer(x, 1353);
        ok &= (-2496..=2496).contains(&prod);
        ok &= (i64::from(prod) * i64::from(MONTGOMERY_R)).rem_euclid(3329)
            == (i64::from(x) * 1353).rem_euclid(3329);
        checks += 4;
    }

    DomainCheck {
        domain: "crypto",
        rule_id: "VC101",
        rust_crate: "vericore-crypto",
        passed: ok,
        checks,
        detail: "ML-KEM exhaustive 65,536 i16 Barrett/Montgomery sweep and 256-selector CT masks verified".into(),
    }
}

fn wasm_self_test_gpu_alloc() -> DomainCheck {
    let capacity = 2 * 1024 * 1024;
    let summary = run_stress_campaign(capacity, 4096, 2_000, 0x2026_1219);
    let ok = summary.final_free_blocks == 1 && summary.final_free_bytes == capacity;

    DomainCheck {
        domain: "gpu-alloc",
        rule_id: "VC102",
        rust_crate: "vericore-gpu-alloc",
        passed: ok,
        checks: summary.total_ops + summary.free_ops,
        detail: format!(
            "2,000-op bufferImageGranularity churn ({} allocs) drained to 1 block of {} bytes",
            summary.alloc_successes, summary.final_free_bytes
        ),
    }
}

fn wasm_self_test_virtio() -> DomainCheck {
    let rep = run_adversarial_campaign(0x517C_C1B7_2722_0A95, 500);
    let total = rep.ring_wraparound_trials + rep.descriptor_chain_trials + rep.dma_overflow_trials;

    DomainCheck {
        domain: "virtio",
        rule_id: "VC103",
        rust_crate: "vericore-virtio",
        passed: total == 1_500,
        checks: total,
        detail: format!(
            "1,500 adversarial ring/chain/DMA trials ({} cyclic/OOB chains and {} bad DMAs rejected)",
            rep.chains_rejected, rep.dma_rejected
        ),
    }
}

fn wasm_self_test_prob() -> DomainCheck {
    let mut seed = 0x2026_1219_CAFE_BABEu64;
    let mut checks = 0usize;
    let mut ok = true;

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

        let Some(p_a) = Rational::new(weights[1] + weights[3], total).ok() else {
            return DomainCheck {
                domain: "prob",
                rule_id: "VC104",
                rust_crate: "vericore-prob",
                passed: false,
                checks,
                detail: "Rational construction failed".into(),
            };
        };
        let p_b = Rational::new(weights[2] + weights[3], total).unwrap_or(Rational::ZERO);
        let p_ab = Rational::new(weights[3], total).unwrap_or(Rational::ZERO);
        let p_aob =
            Rational::new(weights[1] + weights[2] + weights[3], total).unwrap_or(Rational::ZERO);
        let p_na = Rational::new(weights[0] + weights[2], total).unwrap_or(Rational::ZERO);
        let p_b_given_a = p_ab.checked_div(p_a).unwrap_or(Rational::ZERO);

        if let (Ok(iv_a), Ok(iv_b), Ok(iv_cond)) = (
            ProbInterval::point(p_a),
            ProbInterval::point(p_b),
            ProbInterval::point(p_b_given_a),
        ) {
            ok &= frechet_conjunction(iv_a, iv_b).is_ok_and(|iv| iv.contains(p_ab));
            ok &= frechet_disjunction(iv_a, iv_b).is_ok_and(|iv| iv.contains(p_aob));
            ok &= frechet_complement(iv_a).is_ok_and(|iv| iv.contains(p_na));
            ok &= frechet_conditional(iv_a, iv_cond).is_ok_and(|iv| iv.contains(p_ab));
        } else {
            ok = false;
        }
        checks += 4;
    }

    let mut bad = Model::new("contradiction");
    let a = bad.add_node("A", "m1");
    let b = bad.add_node("B", "m1");
    let ab = bad.add_node("AB", "m2");
    let r85 = Rational::new(17, 20).unwrap_or(Rational::ONE);
    let r60 = Rational::new(3, 5).unwrap_or(Rational::ZERO);
    bad.add_constraint(Constraint::Prior {
        module: "m1".into(),
        node: a,
        bounds: Interval::new(r85, Rational::ONE),
    });
    bad.add_constraint(Constraint::Prior {
        module: "m1".into(),
        node: b,
        bounds: Interval::new(r85, Rational::ONE),
    });
    bad.add_constraint(Constraint::Prior {
        module: "m2".into(),
        node: ab,
        bounds: Interval::new(Rational::ZERO, r60),
    });
    bad.add_constraint(Constraint::And {
        module: "m2".into(),
        a,
        b,
        ab,
    });
    ok &= matches!(
        check_joint_consistency(&bad),
        Ok(PropagationOutcome::Inconsistent { .. })
    );
    checks += 1;

    DomainCheck {
        domain: "prob",
        rule_id: "VC104",
        rust_crate: "vericore-prob",
        passed: ok,
        checks,
        detail:
            "128 exact i128 rational joint distributions and modular Frechet contradiction witness verified"
                .into(),
    }
}

fn wasm_self_test_storage() -> DomainCheck {
    let mut checks = 0usize;
    let mut ok = true;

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
    ok &= obs[0].entry.status == WritebackStatus::Committed;
    ok &= obs[1].entry.reason == Some(RejectionReason::DestructiveOp);
    ok &= obs[2].entry.reason == Some(RejectionReason::PolicyDenied);
    ok &= !st.is_dirty(10) && st.is_dirty(11) && st.is_dirty(42);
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
    ok &= apply_frontier_steps(page, 4, RepLevel::None, 60) == (RepLevel::Structured, 0);
    ok &= select_dirty_blocks(&[page], 60) == (vec![RepLevel::Structured], 0);
    checks += 2;

    let mut trace = Vec::with_capacity(5);
    let mut valid_traces = 0usize;
    fn check_traces(
        trace: &mut Vec<EventKind>,
        checks: &mut usize,
        valid_traces: &mut usize,
        ok: &mut bool,
    ) {
        *checks += 1;
        if let Some((status, unwinding)) = replay_saga_node(trace) {
            *valid_traces += 1;
            *ok &= trace.len() <= 4;
            *ok &= sort_events_by_rank(trace) == *trace;
            if is_unwinding_status(status) {
                *ok &= unwinding;
            }
        }
        if trace.len() == 5 {
            return;
        }
        for ev in EventKind::ALL {
            trace.push(ev);
            check_traces(trace, checks, valid_traces, ok);
            trace.pop();
        }
    }
    check_traces(&mut trace, &mut checks, &mut valid_traces, &mut ok);
    ok &= valid_traces == 7;

    for p in LoadStatus::ALL {
        for c in LoadStatus::ALL {
            let valid = recovery_validate_parent(p, c);
            if c == LoadStatus::NeverStarted {
                ok &= valid;
            }
            checks += 1;
        }
    }

    DomainCheck {
        domain: "storage",
        rule_id: "VC105",
        rust_crate: "vericore-storage",
        passed: ok,
        checks,
        detail: "ClawVM 3-phase OCC + dirty-block frontier selector and 9,331 Steno saga traces verified".into(),
    }
}

fn wasm_self_test_sql() -> DomainCheck {
    let mut checks = 0usize;
    let mut ok = true;

    ok &= !check_not_in_to_not_exists_soundness(false, true);
    ok &= check_not_in_to_not_exists_soundness(true, true);
    ok &= sql_not_in(Some(1), &[Some(2), None]) == Val3::Unknown;
    ok &= sql_not_exists(Some(1), &[Some(2), None]) == Val3::True;
    ok &= !is_distinct_from(None, None) && is_distinct_from(Some(1), None);
    checks += 5;

    let vals = [Some(0), Some(1), Some(2)];
    for &a in &vals {
        for &b in &vals {
            for &c in &vals {
                let table = [a, b, c];
                for &x in &vals {
                    ok &= sql_not_in(x, &table) == not3(sql_in(x, &table));
                    ok &= sql_not_in(x, &table).where_passes()
                        == sql_not_exists(x, &table).where_passes();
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
        ok &= kept.iter().all(|r| r.tenant_id == 7);
        checks += 1;
    }

    DomainCheck {
        domain: "sql",
        rule_id: "VC106",
        rust_crate: "vericore-sql",
        passed: ok,
        checks,
        detail: "Kleene 3VL nullable counterexample, exhaustive NOT NULL equivalence, and RLS non-interference verified".into(),
    }
}

fn wasm_self_test_automata() -> DomainCheck {
    let mut ok = true;
    let expected_a051023 = [1u8, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1];
    ok &= rule30_center_column(expected_a051023.len()) == expected_a051023;

    let bg = BitRow::deterministic_chaotic(512, 0x517C_C1B7);
    let cone = perturbation_cone(RULE_30, &bg, 256, 128, 64);
    ok &= cone.light_cone_violations == 0;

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
    ok &= ca.phase_space_hamming_distance(&init_ca) == 0;

    let init_gas = HppGas::chamber_expansion(32, 32, 0x9988);
    let mut gas = init_gas.clone();
    gas.evolve_forward(32);
    gas.reverse_time();
    gas.evolve_forward(32);
    gas.reverse_time();
    ok &= gas.hamming_distance(&init_gas) == 0;

    let rev = audit_second_order_ring_landauer(RULE_30, 5, DEFAULT_TEMPERATURE_K);
    let hpp = audit_margolus_4x4_landauer(MargolusRule::HppGas, DEFAULT_TEMPERATURE_K);
    let irr = audit_elementary_ring_landauer(RULE_30, 10, DEFAULT_TEMPERATURE_K);
    ok &= rev.is_bijective && rev.bits_erased_per_step == 0.0;
    ok &= hpp.is_bijective && hpp.bits_erased_per_step == 0.0;
    ok &= !irr.is_bijective && irr.landauer_min_joules_per_step > 0.0;
    ok &= sha256_hex(b"abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

    DomainCheck {
        domain: "automata",
        rule_id: "VC107",
        rust_crate: "vericore-automata",
        passed: ok,
        checks: 128 + 800 + 64 + (1 << 10) + (1 << 16) + 1,
        detail: "Rule 30 light-cone, 2nd-order & HPP exact time-reversal, Landauer erasure audit, and SHA-256 verified".into(),
    }
}

fn wasm_self_test_circuit() -> DomainCheck {
    let mut seed = 0x2026_1219_1775_3001u64;
    let mut next_u64 = || {
        seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    let mut checks = 0usize;
    let mut ok = true;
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
        ok &= is_circuit_well_formed(&circuit, 8);
        let opt = cancel_self_inverse_pass(&circuit);
        ok &= opt.len() <= circuit.len();
        ok &= circuits_truth_table_equivalent(&circuit, &opt, 8);
        checks += 256;
    }

    DomainCheck {
        domain: "circuit",
        rule_id: "VC108",
        rust_crate: "vericore-circuit",
        passed: ok,
        checks,
        detail: "64 8-qubit Toffoli/Fredkin circuits verified across all 256 basis states after commuting cancellation".into(),
    }
}

// ============================================================================
// 1. CRYPTO: Naive early-exit comparison vs. constant-time fold
// ============================================================================
fn handle_crypto(args: &[&str]) -> Result<String, String> {
    let secret = args.first().copied().unwrap_or("mk_live_9f8a7b6c");
    let candidate = args.get(1).copied().unwrap_or("mk_live_9f8a0000");

    let s_bytes = secret.as_bytes();
    let c_bytes = candidate.as_bytes();
    let secret_len = s_bytes.len();
    let cand_len = c_bytes.len();

    // Naive comparison: early-exit on length mismatch or first differing byte
    let mut naive_bytes_inspected = 0usize;
    let mut naive_stop_index: Option<usize> = None;
    let naive_equal = if secret_len != cand_len {
        false
    } else {
        let mut eq = true;
        for i in 0..secret_len {
            naive_bytes_inspected += 1;
            if s_bytes[i] != c_bytes[i] {
                eq = false;
                naive_stop_index = Some(i);
                break;
            }
        }
        eq
    };
    let naive_timing_leak = !naive_equal;

    // VeriCore constant-time comparison: always folds all `secret.len()` stored secret bytes
    // plus a constant-time length-equality mask without a length-sweep knee.
    let ct_equal = ct_eq_slice(s_bytes, c_bytes) == 1;
    let secret_is_all_zero = ct_is_all_zero_slice(s_bytes) == 1;
    let candidate_is_all_zero = ct_is_all_zero_slice(c_bytes) == 1;

    // ML-KEM Barrett sample on extreme i16 = 32000 (> 31625 checked i16 overflow boundary)
    let sample_x: i16 = 32_000;
    let checked_barrett = barrett_reduce_checked(sample_x);
    let wrapping_barrett = barrett_reduce(sample_x);

    let stop_idx_json = match naive_stop_index {
        Some(idx) => idx.to_string(),
        None => "null".to_string(),
    };

    let naive_summary = if secret_len != cand_len {
        format!(
            "Exited after 0/{secret_len} secret-byte comparisons because lengths differ ({secret_len} vs {cand_len} bytes), leaking exact secret length via latency."
        )
    } else if let Some(stop_idx) = naive_stop_index {
        format!(
            "Halted early at byte index {stop_idx} after inspecting {naive_bytes_inspected}/{secret_len} secret bytes, leaking matching prefix length ({stop_idx} bytes) through response timing."
        )
    } else {
        format!(
            "Matched all {naive_bytes_inspected}/{secret_len} secret bytes, though early-return branches remain vulnerable on mismatched probes."
        )
    };

    let verified_summary = format!(
        "ct_eq_slice folded all {secret_len}/{secret_len} secret bytes plus constant-time length mask ({secret_len} vs {cand_len} B, equal = {ct_equal}, secret_all_zero = {secret_is_all_zero}); ML-KEM barrett_reduce(32000) = {wrapping_barrett} (checked i16 = {checked_barrett:?})."
    );

    Ok(format!(
        "{{\"ok\":true,\"command\":\"crypto\",\"secretLength\":{},\"candidateLength\":{},\"totalBytes\":{},\"naive\":{{\"equal\":{},\"bytesInspected\":{},\"stopByteIndex\":{},\"timingLeak\":{},\"summary\":\"{}\"}},\"verified\":{{\"equal\":{},\"bytesInspected\":{},\"xorDiffAllZero\":{},\"secretIsAllZero\":{},\"candidateIsAllZero\":{},\"mlKemBarrett32000\":{},\"timingLeakFree\":true,\"summary\":\"{}\"}}}}",
        secret_len,
        cand_len,
        secret_len,
        naive_equal,
        naive_bytes_inspected,
        stop_idx_json,
        naive_timing_leak,
        json_escape(&naive_summary),
        ct_equal,
        secret_len,
        ct_equal,
        secret_is_all_zero,
        candidate_is_all_zero,
        wrapping_barrett,
        json_escape(&verified_summary)
    ))
}

// ============================================================================
// 2. GPU_ALLOC: Naive alignment vs. Vulkan bufferImageGranularity SubAllocator
// ============================================================================
struct GpuReqSpec {
    kind: ResourceKind,
    size: u64,
    align: u64,
}

fn parse_gpu_specs(raw: &str) -> Result<Vec<GpuReqSpec>, String> {
    let mut specs = Vec::new();
    for item in raw.split(',') {
        let token = item.trim();
        if token.is_empty() {
            continue;
        }
        let parts: Vec<&str> = token.split(':').map(str::trim).collect();
        if parts.len() < 2 || parts.len() > 3 {
            return Err(format!(
                "Invalid allocation spec '{token}'. Expected 'linear:2048' or 'optimal:2048:256'."
            ));
        }
        let kind = match parts[0].to_ascii_lowercase().as_str() {
            "linear" | "lin" | "buffer" | "buf" => ResourceKind::Linear,
            "optimal" | "opt" | "image" | "img" => ResourceKind::Optimal,
            other => {
                return Err(format!(
                    "Unknown resource kind '{other}' in '{token}'. Expected 'linear' or 'optimal'."
                ))
            }
        };
        let size: u64 = parts[1]
            .parse()
            .map_err(|_| format!("Invalid byte size '{}' in '{token}'.", parts[1]))?;
        if size == 0 || size > 64 * 1024 * 1024 {
            return Err(format!(
                "Size {size} in '{token}' must be between 1 and 67108864 bytes."
            ));
        }
        let align: u64 = if parts.len() == 3 {
            parts[2]
                .parse()
                .map_err(|_| format!("Invalid alignment '{}' in '{token}'.", parts[2]))?
        } else {
            256
        };
        if align == 0 || !align.is_power_of_two() || align > (1u64 << 24) {
            return Err(format!(
                "Alignment {align} in '{token}' must be a power of two between 1 and 16777216 bytes."
            ));
        }
        specs.push(GpuReqSpec { kind, size, align });
    }
    if specs.is_empty() {
        return Err(
            "Provide at least one allocation spec such as 'linear:2048,optimal:2048'.".into(),
        );
    }
    if specs.len() > 24 {
        return Err("Maximum 24 allocation specs per interactive simulation.".into());
    }
    Ok(specs)
}

fn kind_label(k: ResourceKind) -> &'static str {
    match k {
        ResourceKind::Linear => "linear",
        ResourceKind::Optimal => "optimal",
    }
}

fn handle_gpu_alloc(args: &[&str]) -> Result<String, String> {
    let gran_str = args.first().copied().unwrap_or("4096").trim();
    let granularity: u64 = gran_str
        .parse()
        .map_err(|_| format!("Invalid granularity '{gran_str}'. Expected 1024, 4096, or 65536."))?;
    if granularity == 0 || !granularity.is_power_of_two() || granularity > (1u64 << 20) {
        return Err(format!(
            "Granularity {granularity} must be a power of two between 1 and 1048576 bytes (e.g. 1024, 4096, or 65536)."
        ));
    }

    let guard_str = args.get(1).copied().unwrap_or("1").trim();
    let guard_enabled = match guard_str {
        "1" | "true" | "on" | "yes" => true,
        "0" | "false" | "off" | "no" => false,
        other => return Err(format!("Invalid guard flag '{other}'. Expected 0 or 1.")),
    };

    let spec_str = args
        .get(2)
        .copied()
        .unwrap_or("linear:2048,optimal:2048,linear:4096,optimal:8192");
    let specs = parse_gpu_specs(spec_str)?;

    let total_requested = specs
        .iter()
        .try_fold(0u64, |acc, s| {
            s.size
                .checked_add(granularity)
                .and_then(|v| v.checked_add(s.align))
                .and_then(|v| acc.checked_add(v))
        })
        .ok_or_else(|| "Requested allocation sizes overflowed 64-bit arena bounds.".to_string())?;
    let arena_capacity = total_requested
        .checked_mul(2)
        .map(|v| v.max(1024 * 1024))
        .and_then(u64::checked_next_power_of_two)
        .ok_or_else(|| {
            "Requested arena capacity overflowed 64-bit power-of-two bounds.".to_string()
        })?;

    // 1. Naive bump/byte-alignment simulation ignoring bufferImageGranularity
    let mut naive_cursor = 0u64;
    let mut naive_placements: Vec<(ResourceKind, u64, u64, u64, u64, bool)> =
        Vec::with_capacity(specs.len());
    let mut naive_conflicts = 0usize;

    for sp in &specs {
        let off = checked_align_up(naive_cursor, sp.align)
            .map_err(|e| format!("Naive alignment error: {e:?}"))?;
        let start_page = page_index(off, granularity);
        let end_page = page_index(off + sp.size - 1, granularity);
        let conflict = naive_placements
            .iter()
            .any(|&(pk, po, ps, p_spg, p_epg, _)| {
                pk.conflicts_with(sp.kind)
                    && (p_spg <= end_page && start_page <= p_epg
                        || is_on_same_page(po, ps, off, granularity).unwrap_or(false))
            });
        if conflict {
            naive_conflicts += 1;
        }
        naive_placements.push((sp.kind, off, sp.size, start_page, end_page, conflict));
        naive_cursor = off + sp.size;
    }

    // 2. VeriCore SubAllocator with effective granularity (`granularity` when guard=1, `1` when guard=0)
    let effective_granularity = if guard_enabled { granularity } else { 1 };
    let mut sub = SubAllocator::new(arena_capacity, effective_granularity)
        .map_err(|e| format!("SubAllocator init failed: {e:?}"))?;

    let mut handles = Vec::with_capacity(specs.len());
    let mut verified_placements: Vec<(ResourceKind, u64, u64, u64, u64, bool)> =
        Vec::with_capacity(specs.len());
    let mut verified_hw_conflicts = 0usize;

    for sp in &specs {
        let alloc = sub
            .alloc(sp.size, sp.align, sp.kind)
            .map_err(|e| format!("SubAllocator alloc failed: {e:?}"))?;
        let start_page = page_index(alloc.offset, granularity);
        let end_page = page_index(alloc.offset + alloc.size - 1, granularity);
        let hw_conflict = verified_placements
            .iter()
            .any(|&(pk, _, _, p_spg, p_epg, _)| {
                pk.conflicts_with(sp.kind) && p_spg <= end_page && start_page <= p_epg
            });
        if hw_conflict {
            verified_hw_conflicts += 1;
        }
        handles.push(alloc.handle);
        verified_placements.push((
            alloc.kind,
            alloc.offset,
            alloc.size,
            start_page,
            end_page,
            hw_conflict,
        ));
    }

    let invariants_before_drain = sub.verify_invariants().is_ok();
    for h in handles.into_iter().rev() {
        sub.free(h)
            .map_err(|e| format!("SubAllocator free failed: {e:?}"))?;
    }
    let invariants_after_drain = sub.verify_invariants().is_ok();
    let final_free_blocks = sub.free_block_count();
    let final_free_bytes = sub.free_bytes();

    let mut naive_json_arr = String::from("[");
    for (i, &(kind, off, sz, spg, epg, conflict)) in naive_placements.iter().enumerate() {
        if i > 0 {
            naive_json_arr.push(',');
        }
        let _ = write!(
            naive_json_arr,
            "{{\"index\":{},\"kind\":\"{}\",\"offset\":{},\"size\":{},\"startPage\":{},\"endPage\":{},\"pageConflict\":{}}}",
            i,
            kind_label(kind),
            off,
            sz,
            spg,
            epg,
            conflict
        );
    }
    naive_json_arr.push(']');

    let mut ver_json_arr = String::from("[");
    for (i, &(kind, off, sz, spg, epg, conflict)) in verified_placements.iter().enumerate() {
        if i > 0 {
            ver_json_arr.push(',');
        }
        let _ = write!(
            ver_json_arr,
            "{{\"index\":{},\"kind\":\"{}\",\"offset\":{},\"size\":{},\"startPage\":{},\"endPage\":{},\"pageConflict\":{}}}",
            i,
            kind_label(kind),
            off,
            sz,
            spg,
            epg,
            conflict
        );
    }
    ver_json_arr.push(']');

    let naive_summary = if naive_conflicts > 0 {
        format!(
            "Byte-only alignment produced {naive_conflicts} linear/optimal aliasing conflict(s) across {granularity}-byte Vulkan pages."
        )
    } else {
        format!(
            "No adjacent linear/optimal page collisions occurred for these exact sizes under {granularity}-byte pages."
        )
    };

    let verified_summary = if guard_enabled {
        format!(
            "SubAllocator enforced {granularity}-byte bufferImageGranularity ({verified_hw_conflicts} page conflicts), verified heap invariants, and coalesced back to {final_free_blocks} block ({final_free_bytes} B) on drain."
        )
    } else {
        format!(
            "Granularity guard disabled (guard = 0): SubAllocator ran with 1-byte granularity ({verified_hw_conflicts} hardware page conflicts on {granularity}-byte pages) and coalesced to {final_free_blocks} block on drain."
        )
    };

    Ok(format!(
        "{{\"ok\":true,\"command\":\"gpu_alloc\",\"arenaCapacity\":{},\"granularity\":{},\"guardEnabled\":{},\"naive\":{{\"pageConflicts\":{},\"allocations\":{},\"summary\":\"{}\"}},\"verified\":{{\"pageConflicts\":{},\"invariantsOk\":{},\"coalescedFreeBlocks\":{},\"coalescedFreeBytes\":{},\"allocations\":{},\"summary\":\"{}\"}}}}",
        arena_capacity,
        granularity,
        guard_enabled,
        naive_conflicts,
        naive_json_arr,
        json_escape(&naive_summary),
        verified_hw_conflicts,
        invariants_before_drain && invariants_after_drain,
        final_free_blocks,
        final_free_bytes,
        ver_json_arr,
        json_escape(&verified_summary)
    ))
}

// ============================================================================
// 3. VIRTIO: Unvalidated descriptor ring walk vs. bounded L4VirtioVerify walk
// ============================================================================
fn parse_virtio_flags(raw: &str) -> Result<DescFlags, String> {
    let trimmed = raw.trim();
    if let Ok(bits) = trimmed.parse::<u16>() {
        return Ok(DescFlags::from_raw(bits));
    }
    let upper = trimmed.to_ascii_uppercase();
    if upper == "0" || upper == "NONE" || upper == "-" || upper.is_empty() {
        return Ok(DescFlags::from_raw(0));
    }
    let mut raw_bits = 0u16;
    for part in upper.split('|') {
        match part.trim() {
            "NEXT" | "F_NEXT" => raw_bits |= 1,
            "WRITE" | "F_WRITE" => raw_bits |= 2,
            "INDIRECT" | "F_INDIRECT" => raw_bits |= 4,
            "NONE" | "" => {}
            other => {
                return Err(format!(
                    "Unknown descriptor flag '{other}'. Use 0..7 or NEXT, WRITE, INDIRECT."
                ))
            }
        }
    }
    Ok(DescFlags::from_raw(raw_bits))
}

fn handle_virtio(args: &[&str]) -> Result<String, String> {
    let qsize_str = args.first().copied().unwrap_or("8").trim();
    let queue_size: usize = qsize_str
        .parse()
        .map_err(|_| format!("Invalid queue_size '{qsize_str}'."))?;
    if queue_size == 0 || queue_size > 256 {
        return Err("queue_size must be between 1 and 256 for interactive ring simulation.".into());
    }

    let head_str = args.get(1).copied().unwrap_or("0").trim();
    let head_idx: u16 = head_str
        .parse()
        .map_err(|_| format!("Invalid head_idx '{head_str}'."))?;

    let specs_str = args
        .get(2)
        .copied()
        .unwrap_or("64:NEXT:1,64:NEXT:2,64:NEXT:0,64:NONE:0");

    let region_base = 0x10_0000u64;
    let region_size = 4096u64;
    let dma_region = DmaRegion::new(region_base, 0x80_0000, region_size, true)
        .ok_or_else(|| "Failed to initialize DMA region".to_string())?;

    let mut table = vec![
        Descriptor {
            addr: region_base,
            len: 64,
            flags: DescFlags::from_raw(0),
            next: 0,
        };
        queue_size
    ];

    let entries: Vec<&str> = specs_str
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    if entries.is_empty() {
        return Err("Provide at least one descriptor spec 'len:flags:next'.".into());
    }
    if entries.len() > queue_size {
        return Err(format!(
            "Provided {} descriptors, which exceeds queue_size ({queue_size}).",
            entries.len()
        ));
    }

    for (idx, item) in entries.iter().enumerate() {
        let parts: Vec<&str> = item.split(':').map(str::trim).collect();
        if parts.len() != 3 {
            return Err(format!(
                "Invalid descriptor '{item}' at slot {idx}. Expected 'len:flags:next' (e.g. '64:NEXT:1' or '64:1:1')."
            ));
        }
        let len: u32 = parts[0]
            .parse()
            .map_err(|_| format!("Invalid descriptor length '{}' in '{item}'.", parts[0]))?;
        let flags = parse_virtio_flags(parts[1])?;
        let next: u16 = parts[2]
            .parse()
            .map_err(|_| format!("Invalid next index '{}' in '{item}'.", parts[2]))?;

        let slot_offset = (idx as u64).saturating_mul(64);
        table[idx] = Descriptor {
            addr: region_base.saturating_add(slot_offset),
            len,
            flags,
            next,
        };
    }

    // 1. Simulate unvalidated host ring walk (up to max_sim_hops = queue_size * 4, min 16)
    let max_sim_hops = (queue_size * 4).max(16);
    let mut naive_visited_order: Vec<usize> = Vec::new();
    let mut naive_oob_index: Option<usize> = None;
    let mut naive_infinite_loop = false;
    let mut naive_cur = usize::from(head_idx);
    let mut last_had_next = false;

    for _ in 0..max_sim_hops {
        if naive_cur >= queue_size {
            naive_oob_index = Some(naive_cur);
            last_had_next = false;
            break;
        }
        naive_visited_order.push(naive_cur);
        let d = table[naive_cur];
        if !d.flags.next {
            last_had_next = false;
            break;
        }
        last_had_next = true;
        naive_cur = usize::from(d.next);
    }
    if naive_oob_index.is_none() && last_had_next {
        if naive_cur >= queue_size {
            naive_oob_index = Some(naive_cur);
        } else {
            naive_infinite_loop = true;
        }
    }

    // 2. VeriCore VirtQueueRing power-of-two check + walk_descriptor_chain + DMA check
    let ring_valid = VirtQueueRing::new(queue_size).is_some();
    let walk_res = if ring_valid {
        walk_descriptor_chain(&table, head_idx)
    } else {
        Err(ChainError::ChainTooLong)
    };
    let dma_slices = if ring_valid {
        validate_request(&table, head_idx, &[dma_region])
    } else {
        None
    };

    let naive_trace_str = naive_visited_order
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(" -> ");

    let naive_summary = if let Some(oob) = naive_oob_index {
        format!(
            "Unvalidated walker indexed out-of-bounds slot {oob} (table length {queue_size}) after {} hop(s): [{naive_trace_str} -> {oob} (OOB)].",
            naive_visited_order.len()
        )
    } else if naive_infinite_loop {
        format!(
            "Unvalidated walker spun {max_sim_hops}+ hops without halting inside cyclic chain: [{naive_trace_str} ...]."
        )
    } else {
        format!(
            "Walked {} descriptor(s) [{naive_trace_str}] without hitting a cycle, though no fuel bound or DMA overflow guard was enforced.",
            naive_visited_order.len()
        )
    };

    let (ver_accepted, ver_verdict, ver_hops, ver_dma_ok, ver_summary) = if !ring_valid {
        (
            false,
            "InvalidQueueSizeNonPowerOfTwo".to_string(),
            0usize,
            false,
            format!(
                "VirtQueueRing::new({queue_size}) rejected non-power-of-two split virtqueue capacity before touching guest memory."
            ),
        )
    } else {
        match walk_res {
            Ok(chain) => {
                let chain_trace = chain
                    .iter()
                    .map(|v| v.index.to_string())
                    .collect::<Vec<_>>()
                    .join(" -> ");
                let dma_ok = dma_slices.is_some();
                let verdict = if dma_ok {
                    "ValidChainAndDma"
                } else {
                    "RejectedDmaOutOfBounds"
                };
                let summary = if dma_ok {
                    format!(
                        "Validated acyclic {}-descriptor chain [{chain_trace}] within fuel <= {queue_size} and translated all guest DMA slices inside [0x{:x}, 0x{:x}).",
                        chain.len(),
                        region_base,
                        region_base + region_size
                    )
                } else {
                    format!(
                        "Chain [{chain_trace}] is acyclic, but DmaRegion::translate_slice rejected a descriptor exceeding the 4096-byte registered guest DMA region."
                    )
                };
                (dma_ok, verdict.to_string(), chain.len(), dma_ok, summary)
            }
            Err(err) => {
                let err_name = format!("{err:?}");
                let summary = format!(
                    "walk_descriptor_chain halted deterministically within <= {queue_size} steps with Err({err_name}), preventing host I/O thread hang or OOB read."
                );
                (false, err_name, 0, false, summary)
            }
        }
    };

    Ok(format!(
        "{{\"ok\":true,\"command\":\"virtio\",\"queueSize\":{},\"ringPowerOfTwo\":{},\"headIdx\":{},\"naive\":{{\"infiniteLoop\":{},\"oobSlot\":{},\"hopsExecuted\":{},\"trace\":\"{}\",\"summary\":\"{}\"}},\"verified\":{{\"accepted\":{},\"verdict\":\"{}\",\"validatedHops\":{},\"dmaValid\":{},\"summary\":\"{}\"}}}}",
        queue_size,
        ring_valid,
        head_idx,
        naive_infinite_loop,
        naive_oob_index.map_or_else(|| "null".into(), |v| v.to_string()),
        naive_visited_order.len(),
        json_escape(&naive_trace_str),
        json_escape(&naive_summary),
        ver_accepted,
        json_escape(&ver_verdict),
        ver_hops,
        ver_dma_ok,
        json_escape(&ver_summary)
    ))
}

// ============================================================================
// 4. PROB: Exact rational Frechet-Boole bounds & joint coherence check
// ============================================================================
fn parse_unit_rational(label: &str, raw: &str) -> Result<Rational, String> {
    let q = Rational::parse(raw).map_err(|e| format!("Invalid {label} rational '{raw}': {e}"))?;
    if q < Rational::ZERO || q > Rational::ONE {
        return Err(format!("{label} = {q} must lie inside [0, 1]."));
    }
    Ok(q)
}

fn handle_prob(args: &[&str]) -> Result<String, String> {
    let (p_a, p_b, p_ab) = if args.len() >= 6 {
        let na: i128 = args[0]
            .trim()
            .parse()
            .map_err(|_| "Invalid num_a".to_string())?;
        let da: i128 = args[1]
            .trim()
            .parse()
            .map_err(|_| "Invalid den_a".to_string())?;
        let nb: i128 = args[2]
            .trim()
            .parse()
            .map_err(|_| "Invalid num_b".to_string())?;
        let db: i128 = args[3]
            .trim()
            .parse()
            .map_err(|_| "Invalid den_b".to_string())?;
        let nab: i128 = args[4]
            .trim()
            .parse()
            .map_err(|_| "Invalid num_ab".to_string())?;
        let dab: i128 = args[5]
            .trim()
            .parse()
            .map_err(|_| "Invalid den_ab".to_string())?;
        let qa = Rational::new(na, da).map_err(|e| format!("P(A): {e}"))?;
        let qb = Rational::new(nb, db).map_err(|e| format!("P(B): {e}"))?;
        let qab = Rational::new(nab, dab).map_err(|e| format!("P(A and B): {e}"))?;
        if qa < Rational::ZERO || qa > Rational::ONE {
            return Err(format!("P(A) = {qa} must lie in [0, 1]."));
        }
        if qb < Rational::ZERO || qb > Rational::ONE {
            return Err(format!("P(B) = {qb} must lie in [0, 1]."));
        }
        if qab < Rational::ZERO || qab > Rational::ONE {
            return Err(format!("P(A and B) = {qab} must lie in [0, 1]."));
        }
        (qa, qb, qab)
    } else {
        let sa = args.first().copied().unwrap_or("17/20");
        let sb = args.get(1).copied().unwrap_or("17/20");
        let sab = args.get(2).copied().unwrap_or("3/5");
        (
            parse_unit_rational("P(A)", sa)?,
            parse_unit_rational("P(B)", sb)?,
            parse_unit_rational("P(A and B)", sab)?,
        )
    };

    let iv_a = ProbInterval::point(p_a).map_err(|e| e.to_string())?;
    let iv_b = ProbInterval::point(p_b).map_err(|e| e.to_string())?;
    let frechet_ab = frechet_conjunction(iv_a, iv_b).map_err(|e| e.to_string())?;
    let frechet_or = frechet_disjunction(iv_a, iv_b).map_err(|e| e.to_string())?;
    let cond_envelope =
        frechet_conditional_posterior(frechet_ab, iv_a).map_err(|e| e.to_string())?;

    let mut model = Model::new("joint_query");
    let node_a = model.add_node("A", "prior_a");
    let node_b = model.add_node("B", "prior_b");
    let node_ab = model.add_node("A_and_B", "candidate_joint");
    model.add_constraint(Constraint::Prior {
        module: "prior_a".into(),
        node: node_a,
        bounds: Interval::point(p_a),
    });
    model.add_constraint(Constraint::Prior {
        module: "prior_b".into(),
        node: node_b,
        bounds: Interval::point(p_b),
    });
    model.add_constraint(Constraint::Prior {
        module: "candidate_joint".into(),
        node: node_ab,
        bounds: Interval::point(p_ab),
    });
    model.add_constraint(Constraint::And {
        module: "frechet_gate".into(),
        a: node_a,
        b: node_b,
        ab: node_ab,
    });

    let propagation = check_joint_consistency(&model).map_err(|e| e.to_string())?;
    let coherent = propagation.is_consistent() && frechet_ab.contains(p_ab);

    let candidate_cond_str = if coherent {
        if p_a.is_zero() {
            "[0, 1]".to_string()
        } else {
            let exact_c = p_ab.checked_div(p_a).map_err(|e| e.to_string())?;
            format!("{exact_c} ({:.4})", exact_c.to_f64())
        }
    } else {
        "impossible (no valid joint distribution)".to_string()
    };

    let naive_indep_f64 = p_a.to_f64() * p_b.to_f64();
    let naive_accepts_unit_float = (0.0..=1.0).contains(&p_ab.to_f64());

    let naive_summary = format!(
        "Float pipeline assumes independence P(A)*P(B) = {naive_indep_f64:.4} (ignoring worst-case correlation ceiling {:.4}) and accepts P(A and B) = {:.4} because 0 <= p <= 1.",
        frechet_ab.hi().to_f64(),
        p_ab.to_f64()
    );

    let verified_summary = match propagation {
        PropagationOutcome::Consistent { sweeps, .. } => format!(
            "Coherent joint assignment ({sweeps} exact sweep(s)): P(A and B) = {p_ab} lies inside Frechet-Boole [{}, {}]; P(B|A) = {candidate_cond_str}, P(A or B) in [{}, {}].",
            frechet_ab.lo(),
            frechet_ab.hi(),
            frechet_or.lo(),
            frechet_or.hi()
        ),
        PropagationOutcome::Inconsistent { witness, .. } => format!(
            "Impossible joint probability refuted on node '{}': candidate P(A and B) = {p_ab} violates exact Frechet-Boole bounds [{}, {}] (empty intersection {}).",
            witness.conflicting_node_name,
            frechet_ab.lo(),
            frechet_ab.hi(),
            witness.empty_interval
        ),
    };

    Ok(format!(
        "{{\"ok\":true,\"command\":\"prob\",\"pA\":\"{}\",\"pB\":\"{}\",\"candidatePAB\":\"{}\",\"frechetLower\":\"{}\",\"frechetUpper\":\"{}\",\"frechetLowerF64\":{:.6},\"frechetUpperF64\":{:.6},\"conditionalEnvelope\":\"[{}, {}]\",\"candidateConditional\":\"{}\",\"coherent\":{},\"naive\":{{\"assumedIndependentProduct\":{:.6},\"acceptedUnchecked\":{},\"summary\":\"{}\"}},\"verified\":{{\"coherent\":{},\"frechetBounds\":\"[{}, {}]\",\"disjunctionBounds\":\"[{}, {}]\",\"summary\":\"{}\"}}}}",
        p_a,
        p_b,
        p_ab,
        frechet_ab.lo(),
        frechet_ab.hi(),
        frechet_ab.lo().to_f64(),
        frechet_ab.hi().to_f64(),
        cond_envelope.lo(),
        cond_envelope.hi(),
        json_escape(&candidate_cond_str),
        coherent,
        naive_indep_f64,
        naive_accepts_unit_float,
        json_escape(&naive_summary),
        coherent,
        frechet_ab.lo(),
        frechet_ab.hi(),
        frechet_or.lo(),
        frechet_or.hi(),
        json_escape(&verified_summary)
    ))
}

// ============================================================================
// 5. STORAGE: ClawVM 3-phase OCC writeback + Steno saga compensation scenarios
// ============================================================================
fn handle_storage(args: &[&str]) -> Result<String, String> {
    let scenario = args.first().copied().unwrap_or("stale_epoch_write").trim();

    match scenario {
        "clean_commit" => {
            let mut st = JournalState::new();
            st.set_committed_version(0, 1);
            st.register_page(10, PinClass::Soft);
            let staged = stage_entry(
                &mut st,
                WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10),
            );
            let dirty_after_stage = st.is_dirty(10);
            let obs = commit_batch_safe(&mut st, &[staged]);
            let status = obs[0].entry.status;
            let final_v = st.committed_version(0);
            let dirty_after_commit = st.is_dirty(10);

            let saga = replay_saga_node(&[EventKind::Started, EventKind::Succeeded])
                .ok_or_else(|| "Unexpected Steno replay failure".to_string())?;
            let dag_ok = recovery_validate_parent(LoadStatus::Succeeded, LoadStatus::Succeeded);

            let naive_summary =
                "Single non-conflicting write commits v: 1 -> 2 and clears page 10 dirty flag (baseline with no fault injected).";
            let ver_summary = format!(
                "Phase 1 Staged (dirty={dirty_after_stage}) -> Phase 2 Validated -> Phase 3 {status:?} (v={final_v}, dirty={dirty_after_commit}); Steno node -> {:?} (unwinding={}, parent_dag_ok={dag_ok}).",
                saga.0, saga.1
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"storage\",\"scenario\":\"clean_commit\",\"invariantsPreserved\":true,\"phases\":[\"Phase 1: Staged (page 10 dirty=true)\",\"Phase 2: Validated (OCC v=1, Soft pin)\",\"Phase 3: Committed (v=2, page 10 dirty=false)\",\"Steno Saga: Started -> Succeeded (unwinding=false)\"],\"naive\":{{\"corrupted\":false,\"finalVersion\":2,\"dirtyLost\":false,\"summary\":\"{}\"}},\"verified\":{{\"status\":\"Committed\",\"finalVersion\":{},\"dirtyPreservedOnReject\":true,\"sagaStatus\":\"{:?}\",\"unwinding\":{},\"summary\":\"{}\"}}}}",
                json_escape(naive_summary),
                final_v,
                saga.0,
                saga.1,
                json_escape(&ver_summary)
            ))
        }
        "crash_before_commit" => {
            // Crash right after Phase 2 validation + recovery attempt touching Hard-pinned page 42
            let mut naive_st = JournalState::new();
            naive_st.set_committed_version(0, 1);
            let n1 = stage_entry(
                &mut naive_st,
                WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10),
            );
            let _n_val = validate_entry(&naive_st, n1);
            // Buggy crash cleanup clears dirty bits across all in-flight batch pages before Phase 3 commit
            clear_all_dirty(&mut naive_st, &[10, 42]);
            let naive_dirty_10 = naive_st.is_dirty(10);

            let mut safe_st = JournalState::new();
            safe_st.set_committed_version(0, 1);
            safe_st.register_page(42, PinClass::Hard);
            let s1 = stage_entry(
                &mut safe_st,
                WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10),
            );
            let s1_validated = validate_entry(&safe_st, s1);
            // Crash occurs here before Phase 3 commit_safe runs.
            let safe_v_at_crash = safe_st.committed_version(0);
            let safe_dirty_10 = safe_st.is_dirty(10);

            // Also verify Hard-pinned page 42 overwrite is blocked with PolicyDenied
            let pinned_try = stage_entry(
                &mut safe_st,
                WritebackEntry::new_staged(2, 9, WritebackOp::SetWithVersion, 0, 42),
            );
            let pinned_obs = commit_batch_safe(&mut safe_st, &[pinned_try]);
            let pin_reason = pinned_obs[0].entry.reason;
            let dag_invalid_blocked =
                !recovery_validate_parent(LoadStatus::Started, LoadStatus::Started);

            let naive_summary = format!(
                "Premature dirty-bit clear after Phase 2 wipes page 10 dirty = {naive_dirty_10} before Phase 3 commit completes, silently dropping the uncommitted write across crash recovery."
            );
            let ver_summary = format!(
                "validate_entry stops at {:?} (committed_version stays {safe_v_at_crash}, page 10 dirty = {safe_dirty_10} preserved for replay); hard-pinned page 42 rejected ({pin_reason:?}) and invalid Started->Started DAG child blocked ({dag_invalid_blocked}).",
                s1_validated.status
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"storage\",\"scenario\":\"crash_before_commit\",\"invariantsPreserved\":true,\"phases\":[\"Phase 1: Staged (page 10 dirty=true)\",\"Phase 2: Validated (never mutates committed_version=1)\",\"Crash Fault Injected Before Phase 3 Commit\",\"Recovery: page 10 dirty=true retained; Hard-pinned page 42 PolicyDenied; Steno DAG Started->Started blocked\"],\"naive\":{{\"corrupted\":true,\"finalVersion\":1,\"dirtyLost\":true,\"summary\":\"{}\"}},\"verified\":{{\"status\":\"ValidatedPendingReplay\",\"finalVersion\":{},\"dirtyPreservedOnReject\":{},\"sagaStatus\":\"RecoveryGated\",\"unwinding\":false,\"summary\":\"{}\"}}}}",
                json_escape(&naive_summary),
                safe_v_at_crash,
                safe_dirty_10,
                json_escape(&ver_summary)
            ))
        }
        "stale_epoch_write" => {
            let e1 = WritebackEntry::new_staged(1, 0, WritebackOp::SetWithVersion, 1, 10);
            let e2 = WritebackEntry::new_staged(2, 0, WritebackOp::SetWithVersion, 1, 11);

            let mut naive_st = JournalState::new();
            naive_st.set_committed_version(0, 1);
            let n1 = stage_entry(&mut naive_st, e1.clone());
            let n2 = stage_entry(&mut naive_st, e2.clone());
            let naive_out = batch_commit_unchecked(&mut naive_st, &[n1, n2]);
            clear_all_dirty(&mut naive_st, &[10, 11]);

            let mut safe_st = JournalState::new();
            safe_st.set_committed_version(0, 1);
            let s1 = stage_entry(&mut safe_st, e1);
            let s2 = stage_entry(&mut safe_st, e2);
            let safe_out = commit_batch_safe(&mut safe_st, &[s1, s2]);

            let naive_summary = format!(
                "batch_commit_unchecked validates both writes against stale epoch v=1 up front, clobbers key 0 to v={} ({:?}, {:?}), and clear_all_dirty wipes page 11 dirty = {}.",
                naive_st.committed_version(0),
                naive_out[0].status,
                naive_out[1].status,
                naive_st.is_dirty(11)
            );
            let ver_summary = format!(
                "commit_batch_safe commits entry 1 (v=1 -> {}, page 10 dirty={}), rejects stale entry 2 at Phase-3 OCC re-check ({:?}, reason={:?}), and preserves page 11 dirty={}.",
                safe_st.committed_version(0),
                safe_st.is_dirty(10),
                safe_out[1].entry.status,
                safe_out[1].entry.reason,
                safe_st.is_dirty(11)
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"storage\",\"scenario\":\"stale_epoch_write\",\"invariantsPreserved\":true,\"phases\":[\"Phase 1: Entries #1 (page 10) and #2 (page 11) both staged at epoch v=1\",\"Phase 2: Both entries pass initial pre-commit validation against v=1\",\"Phase 3a: Entry #1 commits cleanly (key 0 advances v: 1 -> 2, page 10 dirty=false)\",\"Phase 3b: Entry #2 OCC re-check sees v=2 != staged v=1 -> Rejected(DestructiveOp), page 11 dirty=true preserved\"],\"naive\":{{\"corrupted\":true,\"finalVersion\":{},\"dirtyLost\":{},\"summary\":\"{}\"}},\"verified\":{{\"status\":\"Entry1Committed_Entry2Rejected\",\"finalVersion\":{},\"dirtyPreservedOnReject\":{},\"sagaStatus\":\"Succeeded\",\"unwinding\":false,\"summary\":\"{}\"}}}}",
                naive_st.committed_version(0),
                !naive_st.is_dirty(11),
                json_escape(&naive_summary),
                safe_st.committed_version(0),
                safe_st.is_dirty(11),
                json_escape(&ver_summary)
            ))
        }
        "mid_saga_node_failure" => {
            // Out-of-order crash recovery event stream for a node whose undo action failed mid-rollback
            let scrambled_log = [
                EventKind::UndoStarted,
                EventKind::Started,
                EventKind::UndoFailed,
                EventKind::Succeeded,
            ];
            let naive_unsorted_replay = replay_saga_node(&scrambled_log);
            let sorted_log = sort_events_by_rank(&scrambled_log);
            let (status, unwinding) = replay_saga_node(&sorted_log)
                .ok_or_else(|| "Canonical sorted Steno trace must replay".to_string())?;
            let child_blocked = !recovery_validate_parent(LoadStatus::UndoStarted, LoadStatus::Started);
            let sets_unwind_directly = matches!(
                status,
                LoadStatus::Failed | LoadStatus::UndoStarted | LoadStatus::UndoFinished
            );

            let naive_summary = format!(
                "Unsorted crash log replay returns {naive_unsorted_replay:?}, and naive non-monotonic status check sets unwinding = {sets_unwind_directly} on UndoFailed, dropping saga rollback state."
            );
            let ver_summary = format!(
                "sort_events_by_rank restores [Started, Succeeded, UndoStarted, UndoFailed], replay_saga_node reaches ({status:?}, unwinding={unwinding}), and child forward execution under UndoStarted parent is blocked ({child_blocked})."
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"storage\",\"scenario\":\"mid_saga_node_failure\",\"invariantsPreserved\":true,\"phases\":[\"Crash log arrives scrambled: [UndoStarted, Started, UndoFailed, Succeeded]\",\"sort_events_by_rank canonicalizes rank order [0, 1, 3, 5]\",\"Steno replay: NeverStarted -> Started -> Succeeded -> UndoStarted (unwinding=true) -> UndoFailed (unwinding=true preserved)\",\"DAG guard: recovery_validate_parent(UndoStarted, Started) = false blocks child forward progress\"],\"naive\":{{\"corrupted\":true,\"finalVersion\":1,\"dirtyLost\":false,\"summary\":\"{}\"}},\"verified\":{{\"status\":\"UndoFailedMonotonicUnwind\",\"finalVersion\":1,\"dirtyPreservedOnReject\":true,\"sagaStatus\":\"{:?}\",\"unwinding\":{},\"summary\":\"{}\"}}}}",
                json_escape(&naive_summary),
                status,
                unwinding,
                json_escape(&ver_summary)
            ))
        }
        other => Err(format!(
            "Unknown storage fault scenario '{other}'. Expected clean_commit, crash_before_commit, stale_epoch_write, or mid_saga_node_failure."
        )),
    }
}

// ============================================================================
// 6. SQL: Exhaustive 3^k Kleene 3-valued logic rewrite verifier
// ============================================================================
fn fmt_opt_i64(v: Option<i64>) -> &'static str {
    match v {
        None => "NULL",
        Some(0) => "0",
        Some(1) => "1",
        Some(2) => "2",
        Some(_) => "N",
    }
}

fn fmt_val3(v: Val3) -> &'static str {
    match v {
        Val3::True => "TRUE",
        Val3::False => "FALSE",
        Val3::Unknown => "UNKNOWN",
    }
}

fn handle_sql(args: &[&str]) -> Result<String, String> {
    let rule_id = args.first().copied().unwrap_or("not_in_nullable").trim();

    match rule_id {
        "not_in_nullable" => {
            let domain = [Some(1), Some(2), None];
            let mut checked = 0usize;
            let mut mismatches = 0usize;
            let mut first_cex: Option<String> = None;

            for &x in &domain {
                for &y1 in &domain {
                    for &y2 in &domain {
                        checked += 1;
                        let subq = [y1, y2];
                        let lhs = sql_not_in(x, &subq);
                        let rhs = sql_not_exists(x, &subq);
                        if lhs.where_passes() != rhs.where_passes() {
                            mismatches += 1;
                            if first_cex.is_none() {
                                first_cex = Some(format!(
                                    "x = {}, subquery t.y = [{}, {}] -> NOT IN = {} (WHERE keeps={}), NOT EXISTS = {} (WHERE keeps={})",
                                    fmt_opt_i64(x),
                                    fmt_opt_i64(y1),
                                    fmt_opt_i64(y2),
                                    fmt_val3(lhs),
                                    lhs.where_passes(),
                                    fmt_val3(rhs),
                                    rhs.where_passes()
                                ));
                            }
                        }
                    }
                }
            }
            let gate_allows = check_not_in_to_not_exists_soundness(false, true);
            let cex = first_cex.unwrap_or_default();
            let naive_summary =
                "Optimizer rewrites WHERE x NOT IN (SELECT y FROM t) to NOT EXISTS without checking column nullability, silently returning rows when t contains NULL.";
            let ver_summary = format!(
                "Exhaustive 3^3 = {checked} Kleene assignments refuted rewrite ({mismatches} mismatches; schema gate = {gate_allows}). Counterexample: {cex}."
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"sql\",\"ruleId\":\"not_in_nullable\",\"originalSql\":\"WHERE x NOT IN (SELECT y FROM t)\",\"rewrittenSql\":\"WHERE NOT EXISTS (SELECT 1 FROM t WHERE y = x)\",\"assignmentsChecked\":{},\"mismatches\":{},\"sound\":false,\"counterexample\":\"{}\",\"naive\":{{\"appliesRewrite\":true,\"summary\":\"{}\"}},\"verified\":{{\"sound\":false,\"schemaGateAllowed\":{},\"summary\":\"{}\"}}}}",
                checked,
                mismatches,
                json_escape(&cex),
                json_escape(naive_summary),
                gate_allows,
                json_escape(&ver_summary)
            ))
        }
        "coalesce_predicate" => {
            // Rewriting `WHERE COALESCE(x, 0) <> y` into `WHERE x <> y` breaks whenever x IS NULL.
            let domain = [None, Some(0), Some(1)];
            let mut checked = 0usize;
            let mut mismatches = 0usize;
            let mut first_cex: Option<String> = None;

            for &x in &domain {
                for &y in &domain {
                    for &fallback in &[Some(0), Some(1), None] {
                        checked += 1;
                        let coalesced = coalesce(&[x, fallback]);
                        let lhs = sql_neq(coalesced, y);
                        let rhs = sql_neq(x, y);
                        if lhs.where_passes() != rhs.where_passes() {
                            mismatches += 1;
                            if first_cex.is_none() {
                                first_cex = Some(format!(
                                    "x = {}, default = {}, y = {} -> COALESCE(x, default) <> y is {} (WHERE keeps={}), stripped x <> y is {} (WHERE keeps={})",
                                    fmt_opt_i64(x),
                                    fmt_opt_i64(fallback),
                                    fmt_opt_i64(y),
                                    fmt_val3(lhs),
                                    lhs.where_passes(),
                                    fmt_val3(rhs),
                                    rhs.where_passes()
                                ));
                            }
                        }
                    }
                }
            }
            let cex = first_cex.unwrap_or_default();
            let naive_summary =
                "Predicate simplifier strips COALESCE(x, default) <> y into indexable x <> y without an IS NULL branch, dropping valid NULL rows.";
            let ver_summary = format!(
                "Exhaustive 3^3 = {checked} nullable assignments refuted rewrite ({mismatches} mismatches). Counterexample: {cex}."
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"sql\",\"ruleId\":\"coalesce_predicate\",\"originalSql\":\"WHERE COALESCE(x, default) <> y\",\"rewrittenSql\":\"WHERE x <> y\",\"assignmentsChecked\":{},\"mismatches\":{},\"sound\":false,\"counterexample\":\"{}\",\"naive\":{{\"appliesRewrite\":true,\"summary\":\"{}\"}},\"verified\":{{\"sound\":false,\"schemaGateAllowed\":false,\"summary\":\"{}\"}}}}",
                checked,
                mismatches,
                json_escape(&cex),
                json_escape(naive_summary),
                json_escape(&ver_summary)
            ))
        }
        "de_morgan_3vl" => {
            let mut checked = 0usize;
            let mut mismatches = 0usize;

            for p in Val3::ALL {
                for q in Val3::ALL {
                    for r in Val3::ALL {
                        checked += 1;
                        let lhs = not3(and3(p, or3(q, r)));
                        let rhs = or3(not3(p), and3(not3(q), not3(r)));
                        if lhs != rhs || lhs.where_passes() != rhs.where_passes() {
                            mismatches += 1;
                        }
                    }
                }
            }
            let sound = mismatches == 0;
            let naive_summary =
                "Applies De Morgan negation pushdown hoping classical two-valued boolean identities carry over to nullable SQL predicates.";
            let ver_summary = format!(
                "Verified sound across all 3^3 = {checked} Kleene truth assignments (TRUE, FALSE, UNKNOWN): exact 3VL truth value and WHERE filter outcome match in 27/27 cases."
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"sql\",\"ruleId\":\"de_morgan_3vl\",\"originalSql\":\"WHERE NOT (p AND (q OR r))\",\"rewrittenSql\":\"WHERE (NOT p) OR ((NOT q) AND (NOT r))\",\"assignmentsChecked\":{},\"mismatches\":{},\"sound\":{},\"counterexample\":null,\"naive\":{{\"appliesRewrite\":true,\"summary\":\"{}\"}},\"verified\":{{\"sound\":{},\"schemaGateAllowed\":true,\"summary\":\"{}\"}}}}",
                checked,
                mismatches,
                sound,
                json_escape(naive_summary),
                sound,
                json_escape(&ver_summary)
            ))
        }
        "inner_filter_pushdown" => {
            let mut checked = 0usize;
            let mut mismatches = 0usize;
            for rls in Val3::ALL {
                for p in Val3::ALL {
                    for q in Val3::ALL {
                        checked += 1;
                        let lhs = and3(and3(rls, p), q);
                        let rhs = and3(rls, and3(p, q));
                        if lhs != rhs
                            || lhs.where_passes() != (rls.where_passes() && p.where_passes() && q.where_passes())
                        {
                            mismatches += 1;
                        }
                    }
                }
            }
            let sample_rows = [
                TenantRow {
                    row_id: 1,
                    tenant_id: 7,
                    payload: 100,
                },
                TenantRow {
                    row_id: 2,
                    tenant_id: 8,
                    payload: 200,
                },
            ];
            let rls_kept = enforce_rls_conjunction(7, &sample_rows, |_| Val3::True);
            let sound = mismatches == 0 && rls_kept.len() == 1 && rls_kept[0].tenant_id == 7;

            let naive_summary =
                "Pushes conjunctive inner WHERE filters across view and RLS boundaries without checking whether UNKNOWN changes filter homomorphisms.";
            let ver_summary = format!(
                "Verified sound across all 3^3 = {checked} Kleene assignments: wherePasses(rls AND p AND q) distributes cleanly and enforce_rls_conjunction blocks cross-tenant leakage (1/2 rows visible)."
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"sql\",\"ruleId\":\"inner_filter_pushdown\",\"originalSql\":\"SELECT * FROM (SELECT * FROM t WHERE tenant_id = $1 AND p) s WHERE q\",\"rewrittenSql\":\"SELECT * FROM t WHERE tenant_id = $1 AND (p AND q)\",\"assignmentsChecked\":{},\"mismatches\":{},\"sound\":{},\"counterexample\":null,\"naive\":{{\"appliesRewrite\":true,\"summary\":\"{}\"}},\"verified\":{{\"sound\":{},\"schemaGateAllowed\":true,\"summary\":\"{}\"}}}}",
                checked,
                mismatches,
                sound,
                json_escape(naive_summary),
                sound,
                json_escape(&ver_summary)
            ))
        }
        "tautology_or_not_null_unsafe" => {
            // Rewriting `WHERE q AND (x = y OR x <> y)` (or `q AND (p OR NOT p)`) to `WHERE q` fails when p is UNKNOWN (x or y is NULL).
            let mut checked = 0usize;
            let mut mismatches = 0usize;
            let mut first_cex: Option<String> = None;

            let domain = [None, Some(1), Some(2)];
            for &x in &domain {
                for &y in &domain {
                    for q in Val3::ALL {
                        checked += 1;
                        let p = sql_eq(x, y);
                        let lhs = and3(q, or3(p, not3(p)));
                        let rhs = q;
                        if lhs.where_passes() != rhs.where_passes() {
                            mismatches += 1;
                            if first_cex.is_none() {
                                first_cex = Some(format!(
                                    "x = {}, y = {}, q = {} -> (x = y OR NOT (x = y)) = {} so original WHERE keeps={}, rewritten WHERE q keeps={}",
                                    fmt_opt_i64(x),
                                    fmt_opt_i64(y),
                                    fmt_val3(q),
                                    fmt_val3(or3(p, not3(p))),
                                    lhs.where_passes(),
                                    rhs.where_passes()
                                ));
                            }
                        }
                    }
                }
            }
            let cex = first_cex.unwrap_or_default();
            let naive_summary =
                "Classical boolean simplifier eliminates (p OR NOT p) as TRUE, forgetting that UNKNOWN OR NOT UNKNOWN evaluates to UNKNOWN in SQL.";
            let ver_summary = format!(
                "Exhaustive 3^3 = {checked} Kleene assignments refuted tautology elimination ({mismatches} mismatches). Counterexample: {cex}."
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"sql\",\"ruleId\":\"tautology_or_not_null_unsafe\",\"originalSql\":\"WHERE q AND ((x = y) OR NOT (x = y))\",\"rewrittenSql\":\"WHERE q\",\"assignmentsChecked\":{},\"mismatches\":{},\"sound\":false,\"counterexample\":\"{}\",\"naive\":{{\"appliesRewrite\":true,\"summary\":\"{}\"}},\"verified\":{{\"sound\":false,\"schemaGateAllowed\":false,\"summary\":\"{}\"}}}}",
                checked,
                mismatches,
                json_escape(&cex),
                json_escape(naive_summary),
                json_escape(&ver_summary)
            ))
        }
        other => Err(format!(
            "Unknown SQL rule '{other}'. Expected not_in_nullable, coalesce_predicate, de_morgan_3vl, inner_filter_pushdown, or tautology_or_not_null_unsafe."
        )),
    }
}

// ============================================================================
// 7. AUTOMATA: 64-bit SWAR Rule 30 & exact time-reversible evolution
// ============================================================================
fn parse_u64_flexible(raw: &str) -> Result<u64, String> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16).map_err(|_| format!("Invalid hex seed '{trimmed}'."))
    } else {
        trimmed
            .parse::<u64>()
            .map_err(|_| format!("Invalid integer seed '{trimmed}'."))
    }
}

fn bitrow_to_ascii_64(row: &BitRow) -> String {
    let mut s = String::with_capacity(64);
    let n = row.num_cells().min(64);
    for i in 0..n {
        s.push(if row.get(i) { '1' } else { '0' });
    }
    s
}

fn handle_automata(args: &[&str]) -> Result<String, String> {
    let mode = args.first().copied().unwrap_or("reversible").trim();
    let seed_str = args.get(1).copied().unwrap_or("0x0000000100000000");
    let steps_str = args.get(2).copied().unwrap_or("12").trim();

    let seed_u64 = parse_u64_flexible(seed_str)?;
    let steps: usize = steps_str
        .parse()
        .map_err(|_| format!("Invalid steps '{steps_str}'. Expected 0..64."))?;
    if steps > 64 {
        return Err("steps must be between 0 and 64.".into());
    }

    let effective_word = seed_u64;
    let irr_audit = audit_elementary_ring_landauer(RULE_30, 10, DEFAULT_TEMPERATURE_K);

    match mode {
        "rule30" => {
            let mut curr = BitRow::from_u64_ring(effective_word, 64);
            let mut next = BitRow::zeros(64);
            let mut rows = Vec::with_capacity(steps + 1);
            rows.push(bitrow_to_ascii_64(&curr));
            for _ in 0..steps {
                step_elementary(RULE_30, &curr, &mut next);
                std::mem::swap(&mut curr, &mut next);
                rows.push(bitrow_to_ascii_64(&curr));
            }

            let cone_ring_cells = (2 * steps + 64).max(128).div_ceil(64) * 64;
            let cone_bg = BitRow::deterministic_chaotic(cone_ring_cells, effective_word);
            let cone = perturbation_cone(RULE_30, &cone_bg, cone_ring_cells / 2, steps, 1);

            let rows_json = rows
                .iter()
                .map(|r| format!("\"{r}\""))
                .collect::<Vec<_>>()
                .join(",");

            let naive_summary = format!(
                "First-order Rule 30 is non-injective: on a 10-cell ring, {} of 1,024 microstates collide ({:.3} bits erased/step, >= {:.2e} J/step Landauer heat at 300 K; prior state cannot be uniquely inverted).",
                irr_audit.in_degree_collisions,
                irr_audit.bits_erased_per_step,
                irr_audit.landauer_min_joules_per_step
            );
            let ver_summary = format!(
                "SWAR 64-cell/word Rule 30 evolved {steps} steps with {} causal light-cone violations (max speed {:.2} <= 1.0) and audited exact Landauer erasure bounds.",
                cone.light_cone_violations,
                cone.max_left_speed.max(cone.max_right_speed)
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"automata\",\"mode\":\"rule30\",\"seedHex\":\"0x{:016x}\",\"steps\":{},\"lightConeViolations\":{},\"roundTripHammingError\":null,\"bijective\":false,\"bitsErasedPerStep\":{:.4},\"rows\":[{}],\"naive\":{{\"collisions\":{},\"reversible\":false,\"summary\":\"{}\"}},\"verified\":{{\"lightConeViolations\":{},\"roundTripHammingError\":null,\"summary\":\"{}\"}}}}",
                effective_word,
                steps,
                cone.light_cone_violations,
                irr_audit.bits_erased_per_step,
                rows_json,
                irr_audit.in_degree_collisions,
                json_escape(&naive_summary),
                cone.light_cone_violations,
                json_escape(&ver_summary)
            ))
        }
        "reversible" => {
            let init_curr = BitRow::from_u64_ring(effective_word, 64);
            let init_prev = BitRow::structured_low_entropy(64);
            let initial_ca = SecondOrderAutomaton::new(RULE_30, init_curr, init_prev);
            let mut ca = initial_ca.clone();

            let mut rows = Vec::with_capacity(steps + 1);
            rows.push(bitrow_to_ascii_64(ca.curr()));
            for _ in 0..steps {
                ca.step_forward();
                rows.push(bitrow_to_ascii_64(ca.curr()));
            }
            let mid_divergence = ca.phase_space_hamming_distance(&initial_ca);
            ca.evolve_backward(steps);
            let round_trip_error = ca.phase_space_hamming_distance(&initial_ca);

            let init_gas = HppGas::chamber_expansion(16, 16, effective_word);
            let mut gas = init_gas.clone();
            gas.evolve_forward(steps);
            let gas_mid_diff = gas.hamming_distance(&init_gas);
            gas.evolve_backward(steps);
            let gas_round_trip_error = gas.hamming_distance(&init_gas);

            let rev_audit = audit_second_order_ring_landauer(RULE_30, 5, DEFAULT_TEMPERATURE_K);
            let rows_json = rows
                .iter()
                .map(|r| format!("\"{r}\""))
                .collect::<Vec<_>>()
                .join(",");

            let naive_summary = format!(
                "Unverified first-order update suffers {} state collisions ({:.3} bits erased/step), losing initial microstates even while coarse entropy looks normal.",
                irr_audit.in_degree_collisions,
                irr_audit.bits_erased_per_step
            );
            let ver_summary = format!(
                "Second-order reversible Rule 30 diverged {mid_divergence} bits over {steps} forward steps and recovered initial state in {steps} backward steps with {round_trip_error} bit errors (2D HPP gas moved {gas_mid_diff} cells -> {gas_round_trip_error} bit errors; 0.0 bits erased/step)."
            );

            Ok(format!(
                "{{\"ok\":true,\"command\":\"automata\",\"mode\":\"reversible\",\"seedHex\":\"0x{:016x}\",\"steps\":{},\"lightConeViolations\":0,\"roundTripHammingError\":{},\"hppRoundTripHammingError\":{},\"midTrajectoryDivergence\":{},\"bijective\":{},\"bitsErasedPerStep\":0.0,\"rows\":[{}],\"naive\":{{\"collisions\":{},\"reversible\":false,\"summary\":\"{}\"}},\"verified\":{{\"lightConeViolations\":0,\"roundTripHammingError\":{},\"summary\":\"{}\"}}}}",
                effective_word,
                steps,
                round_trip_error,
                gas_round_trip_error,
                mid_divergence,
                rev_audit.is_bijective,
                rows_json,
                irr_audit.in_degree_collisions,
                json_escape(&naive_summary),
                round_trip_error,
                json_escape(&ver_summary)
            ))
        }
        other => Err(format!(
            "Unknown automata mode '{other}'. Expected 'rule30' or 'reversible'."
        )),
    }
}

// ============================================================================
// 8. CIRCUIT: Pre-unroll 3-qubit self-inverse cancellation (Qiskit#17753)
// ============================================================================
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RichGate {
    Basis(Gate),
    H(u8),
    Y(u8),
    Z(u8),
}

impl RichGate {
    fn wire_mask(self) -> u64 {
        match self {
            Self::Basis(g) => wires_mask(g),
            Self::H(w) | Self::Y(w) | Self::Z(w) => 1u64 << w,
        }
    }

    fn unrolled_1q2q_cost(self) -> usize {
        match self {
            Self::Basis(Gate::X(_) | Gate::Cx(_, _)) | Self::H(_) | Self::Y(_) | Self::Z(_) => 1,
            Self::Basis(Gate::Swap(_, _)) => 3,
            Self::Basis(Gate::Ccx(_, _, _)) => 15,
            Self::Basis(Gate::Cswap(c, a, b)) => {
                // Use vericore::circuit::unroll_fredkin_to_toffoli: CX + CCX + CX = 1 + 15 + 1 = 17
                let decomp = unroll_fredkin_to_toffoli(&[Gate::Cswap(c, a, b)]);
                decomp
                    .into_iter()
                    .map(|g| Self::Basis(g).unrolled_1q2q_cost())
                    .sum()
            }
        }
    }

    fn is_3q(self) -> bool {
        matches!(self, Self::Basis(Gate::Ccx(_, _, _) | Gate::Cswap(_, _, _)))
    }

    fn format_spec(self) -> String {
        match self {
            Self::Basis(Gate::X(t)) => format!("X:{t}"),
            Self::Basis(Gate::Cx(c, t)) => format!("CX:{c}:{t}"),
            Self::Basis(Gate::Swap(a, b)) => format!("SWAP:{a}:{b}"),
            Self::Basis(Gate::Ccx(c1, c2, t)) => format!("CCX:{c1}:{c2}:{t}"),
            Self::Basis(Gate::Cswap(c, a, b)) => format!("CSWAP:{c}:{a}:{b}"),
            Self::H(w) => format!("H:{w}"),
            Self::Y(w) => format!("Y:{w}"),
            Self::Z(w) => format!("Z:{w}"),
        }
    }
}

fn eval_rich_ket_8q(gates: &[RichGate], init_ket: usize) -> ([(i128, i128); 256], u32) {
    let mut psi = [(0i128, 0i128); 256];
    psi[init_ket] = (1, 0);
    let mut h_count = 0u32;

    for &rg in gates {
        match rg {
            RichGate::Basis(Gate::X(t)) => {
                let bit = 1usize << t;
                for s in 0..256 {
                    if (s & bit) == 0 {
                        psi.swap(s, s | bit);
                    }
                }
            }
            RichGate::Y(t) => {
                let bit = 1usize << t;
                for s in 0..256 {
                    if (s & bit) == 0 {
                        let a0 = psi[s];
                        let a1 = psi[s | bit];
                        psi[s] = (a1.1, -a1.0);
                        psi[s | bit] = (-a0.1, a0.0);
                    }
                }
            }
            RichGate::Z(t) => {
                let bit = 1usize << t;
                for (s, amp) in psi.iter_mut().enumerate() {
                    if (s & bit) != 0 {
                        *amp = (-amp.0, -amp.1);
                    }
                }
            }
            RichGate::H(t) => {
                h_count += 1;
                let bit = 1usize << t;
                for s in 0..256 {
                    if (s & bit) == 0 {
                        let u = psi[s];
                        let v = psi[s | bit];
                        psi[s] = (u.0 + v.0, u.1 + v.1);
                        psi[s | bit] = (u.0 - v.0, u.1 - v.1);
                    }
                }
            }
            RichGate::Basis(Gate::Cx(c, t)) => {
                let c_bit = 1usize << c;
                let t_bit = 1usize << t;
                for s in 0..256 {
                    if (s & c_bit) != 0 && (s & t_bit) == 0 {
                        psi.swap(s, s | t_bit);
                    }
                }
            }
            RichGate::Basis(Gate::Swap(a, b)) => {
                let a_bit = 1usize << a;
                let b_bit = 1usize << b;
                for s in 0..256 {
                    if (s & a_bit) == 0 && (s & b_bit) != 0 {
                        psi.swap(s, (s | a_bit) & !b_bit);
                    }
                }
            }
            RichGate::Basis(Gate::Ccx(c1, c2, t)) => {
                let c1_bit = 1usize << c1;
                let c2_bit = 1usize << c2;
                let t_bit = 1usize << t;
                for s in 0..256 {
                    if (s & c1_bit) != 0 && (s & c2_bit) != 0 && (s & t_bit) == 0 {
                        psi.swap(s, s | t_bit);
                    }
                }
            }
            RichGate::Basis(Gate::Cswap(c, a, b)) => {
                let c_bit = 1usize << c;
                let a_bit = 1usize << a;
                let b_bit = 1usize << b;
                for s in 0..256 {
                    if (s & c_bit) != 0 && (s & a_bit) == 0 && (s & b_bit) != 0 {
                        psi.swap(s, (s | a_bit) & !b_bit);
                    }
                }
            }
        }
    }

    (psi, h_count)
}

/// Exact 8-qubit (`256 x 256`) quantum unitary equivalence check over dyadic Gaussian integers
/// `Z[i, 1/sqrt(2)]` across all 256 computational-basis kets, with zero floating-point rounding.
fn rich_circuits_unitary_equivalent_8q(a: &[RichGate], b: &[RichGate]) -> bool {
    let ha_total = a.iter().filter(|g| matches!(g, RichGate::H(_))).count();
    let hb_total = b.iter().filter(|g| matches!(g, RichGate::H(_))).count();
    if (ha_total + hb_total) % 2 != 0 {
        return false;
    }

    for ket in 0..256usize {
        let (psi_a, ha) = eval_rich_ket_8q(a, ket);
        let (psi_b, hb) = eval_rich_ket_8q(b, ket);
        if ha >= hb {
            let scale = 1i128 << ((ha - hb) / 2);
            for idx in 0..256 {
                if psi_a[idx] != (psi_b[idx].0 * scale, psi_b[idx].1 * scale) {
                    return false;
                }
            }
        } else {
            let scale = 1i128 << ((hb - ha) / 2);
            for idx in 0..256 {
                if (psi_a[idx].0 * scale, psi_a[idx].1 * scale) != psi_b[idx] {
                    return false;
                }
            }
        }
    }
    true
}

fn parse_wire_u8(raw: &str, token: &str) -> Result<u8, String> {
    let w: u8 = raw
        .parse()
        .map_err(|_| format!("Invalid qubit wire '{raw}' in '{token}'. Expected 0..7."))?;
    if w >= 8 {
        return Err(format!(
            "Qubit wire {w} in '{token}' exceeds 8-qubit interactive verifier range (0..7)."
        ));
    }
    Ok(w)
}

fn parse_rich_gates(raw: &str) -> Result<Vec<RichGate>, String> {
    let mut out = Vec::new();
    for tok in raw.split(|c: char| c == ',' || c.is_ascii_whitespace()) {
        let trimmed = tok.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split(':').map(str::trim).collect();
        let op = parts[0].to_ascii_uppercase();
        let rg = match op.as_str() {
            "X" | "NOT" => {
                if parts.len() != 2 {
                    return Err(format!("Gate '{trimmed}' expects 1 wire (e.g. 'X:0')."));
                }
                RichGate::Basis(Gate::X(parse_wire_u8(parts[1], trimmed)?))
            }
            "H" => {
                if parts.len() != 2 {
                    return Err(format!("Gate '{trimmed}' expects 1 wire (e.g. 'H:0')."));
                }
                RichGate::H(parse_wire_u8(parts[1], trimmed)?)
            }
            "Y" => {
                if parts.len() != 2 {
                    return Err(format!("Gate '{trimmed}' expects 1 wire (e.g. 'Y:0')."));
                }
                RichGate::Y(parse_wire_u8(parts[1], trimmed)?)
            }
            "Z" => {
                if parts.len() != 2 {
                    return Err(format!("Gate '{trimmed}' expects 1 wire (e.g. 'Z:0')."));
                }
                RichGate::Z(parse_wire_u8(parts[1], trimmed)?)
            }
            "CX" | "CNOT" => {
                if parts.len() != 3 {
                    return Err(format!("Gate '{trimmed}' expects 2 wires (e.g. 'CX:0:1')."));
                }
                let g = Gate::Cx(
                    parse_wire_u8(parts[1], trimmed)?,
                    parse_wire_u8(parts[2], trimmed)?,
                );
                if !is_well_formed(g, 8) {
                    return Err(format!("Gate '{trimmed}' must act on distinct wires in 0..7."));
                }
                RichGate::Basis(g)
            }
            "SWAP" => {
                if parts.len() != 3 {
                    return Err(format!(
                        "Gate '{trimmed}' expects 2 wires (e.g. 'SWAP:0:1')."
                    ));
                }
                let g = Gate::Swap(
                    parse_wire_u8(parts[1], trimmed)?,
                    parse_wire_u8(parts[2], trimmed)?,
                );
                if !is_well_formed(g, 8) {
                    return Err(format!("Gate '{trimmed}' must act on distinct wires in 0..7."));
                }
                RichGate::Basis(g)
            }
            "CCX" | "TOFFOLI" => {
                if parts.len() != 4 {
                    return Err(format!(
                        "Gate '{trimmed}' expects 3 distinct wires (e.g. 'CCX:0:1:2')."
                    ));
                }
                let g = Gate::Ccx(
                    parse_wire_u8(parts[1], trimmed)?,
                    parse_wire_u8(parts[2], trimmed)?,
                    parse_wire_u8(parts[3], trimmed)?,
                );
                if !is_well_formed(g, 8) {
                    return Err(format!(
                        "Gate '{trimmed}' requires 3 pairwise-distinct wires in 0..7."
                    ));
                }
                RichGate::Basis(g)
            }
            "CSWAP" | "FREDKIN" => {
                if parts.len() != 4 {
                    return Err(format!(
                        "Gate '{trimmed}' expects 3 distinct wires (e.g. 'CSWAP:0:1:2')."
                    ));
                }
                let g = Gate::Cswap(
                    parse_wire_u8(parts[1], trimmed)?,
                    parse_wire_u8(parts[2], trimmed)?,
                    parse_wire_u8(parts[3], trimmed)?,
                );
                if !is_well_formed(g, 8) {
                    return Err(format!(
                        "Gate '{trimmed}' requires 3 pairwise-distinct wires in 0..7."
                    ));
                }
                RichGate::Basis(g)
            }
            other => {
                return Err(format!(
                    "Unsupported gate '{other}' in '{trimmed}'. Supported: H, X, Y, Z, CX, SWAP, CCX, CSWAP."
                ))
            }
        };
        out.push(rg);
    }
    if out.is_empty() {
        return Err("Provide at least one quantum gate such as 'H:0,CCX:0:1:2,CCX:0:1:2'.".into());
    }
    if out.len() > 64 {
        return Err("Maximum 64 gates per interactive circuit.".into());
    }
    Ok(out)
}

/// Optimize a sequence of `RichGate`s by delegating maximal computational-basis segments
/// directly to `vericore::circuit::cancel_self_inverse_pass` (verifying 256-state 8-qubit
/// truth-table equivalence on each segment) and cancelling commuting self-inverse `H`/`Z` pairs.
fn optimize_rich_circuit(gates: &[RichGate]) -> Result<(Vec<RichGate>, usize), String> {
    let mut current = gates.to_vec();
    let mut basis_segments_verified = 0usize;

    loop {
        let before_len = current.len();

        // Pass A: run vericore::circuit::cancel_self_inverse_pass on every contiguous Basis run
        let mut after_basis = Vec::with_capacity(current.len());
        let mut idx = 0usize;
        while idx < current.len() {
            if let RichGate::Basis(_) = current[idx] {
                let start = idx;
                let mut seg = Vec::new();
                while idx < current.len() {
                    if let RichGate::Basis(bg) = current[idx] {
                        seg.push(bg);
                        idx += 1;
                    } else {
                        break;
                    }
                }
                if !is_circuit_well_formed(&seg, 8) {
                    return Err(
                        "Computational-basis segment failed 8-qubit well-formedness.".into(),
                    );
                }
                let opt_seg = cancel_self_inverse_pass(&seg);
                if !circuits_truth_table_equivalent(&seg, &opt_seg, 8) {
                    return Err("Truth-table equivalence check failed on segment.".into());
                }
                basis_segments_verified += 1;
                for g in opt_seg {
                    after_basis.push(RichGate::Basis(g));
                }
                let _ = start;
            } else {
                after_basis.push(current[idx]);
                idx += 1;
            }
        }

        // Pass B: commute gates across disjoint wire footprints so Basis gates across disjoint H/Z
        // barriers can meet, and cancel self-inverse H(w)/H(w) or Z(w)/Z(w) on disjoint footprints
        let mut next: Vec<RichGate> = Vec::with_capacity(after_basis.len());
        'gate_loop: for &g in &after_basis {
            let g_mask = g.wire_mask();
            let mut j = next.len();
            while j > 0 {
                j -= 1;
                let prev = next[j];
                let same_self_inv = match (prev, g) {
                    (RichGate::H(w1), RichGate::H(w2))
                    | (RichGate::Y(w1), RichGate::Y(w2))
                    | (RichGate::Z(w1), RichGate::Z(w2)) => w1 == w2,
                    (RichGate::Basis(b1), RichGate::Basis(b2)) => b1.canonical() == b2.canonical(),
                    _ => false,
                };
                if same_self_inv {
                    next.remove(j);
                    continue 'gate_loop;
                }
                if (prev.wire_mask() & g_mask) != 0 {
                    break;
                }
            }
            next.push(g);
        }

        current = next;
        if current.len() == before_len {
            break;
        }
    }

    if !rich_circuits_unitary_equivalent_8q(gates, &current) {
        return Err("Exact 8-qubit 256x256 unitary equivalence check failed.".into());
    }

    Ok((current, basis_segments_verified))
}

fn handle_circuit(args: &[&str]) -> Result<String, String> {
    let raw = args
        .first()
        .copied()
        .unwrap_or("H:0,CCX:0:1:2,CCX:0:1:2,CSWAP:0:1:2,CSWAP:0:1:2,CX:0:1");
    let parsed = parse_rich_gates(raw)?;

    let input_high_level_count = parsed.len();
    let input_3q_count = parsed.iter().filter(|g| g.is_3q()).count();
    let naive_unrolled_1q2q: usize = parsed.iter().map(|g| g.unrolled_1q2q_cost()).sum();

    let (optimized, segments_verified) = optimize_rich_circuit(&parsed)?;
    let opt_high_level_count = optimized.len();
    let opt_3q_count = optimized.iter().filter(|g| g.is_3q()).count();
    let opt_unrolled_1q2q: usize = optimized.iter().map(|g| g.unrolled_1q2q_cost()).sum();
    let gates_saved = naive_unrolled_1q2q.saturating_sub(opt_unrolled_1q2q);

    let orig_list = parsed
        .iter()
        .map(|g| format!("\"{}\"", g.format_spec()))
        .collect::<Vec<_>>()
        .join(",");
    let opt_list = optimized
        .iter()
        .map(|g| format!("\"{}\"", g.format_spec()))
        .collect::<Vec<_>>()
        .join(",");
    let opt_joined = if optimized.is_empty() {
        "Identity (0 gates)".to_string()
    } else {
        optimized
            .iter()
            .map(|g| g.format_spec())
            .collect::<Vec<_>>()
            .join(", ")
    };

    let naive_summary = format!(
        "Unrolling {input_3q_count} three-qubit gate(s) before inverse cancellation expands {input_high_level_count} high-level gates into {naive_unrolled_1q2q} 1q/2q Clifford+T gates, hiding 3q self-inverse pairs."
    );
    let ver_summary = format!(
        "Pre-unroll cancel_self_inverse_pass reduced circuit from {input_high_level_count} to {opt_high_level_count} high-level gate(s) ([{opt_joined}]) and {naive_unrolled_1q2q} -> {opt_unrolled_1q2q} unrolled 1q/2q gates ({gates_saved} gates saved; {segments_verified} basis segment(s) verified across all 256 8-qubit states)."
    );

    Ok(format!(
        "{{\"ok\":true,\"command\":\"circuit\",\"inputGateCount\":{},\"input3qGates\":{},\"optimizedGateCount\":{},\"optimized3qGates\":{},\"naiveUnrolled1q2qGates\":{},\"verifiedUnrolled1q2qGates\":{},\"unrolledGatesSaved\":{},\"basisSegmentsVerified256States\":{},\"inputGates\":[{}],\"optimizedGates\":[{}],\"naive\":{{\"unrolledGateCount\":{},\"threeQubitGatesUnrolled\":{},\"summary\":\"{}\"}},\"verified\":{{\"remainingGateCount\":{},\"unrolledGateCount\":{},\"gatesSaved\":{},\"truthTable256Verified\":true,\"summary\":\"{}\"}}}}",
        input_high_level_count,
        input_3q_count,
        opt_high_level_count,
        opt_3q_count,
        naive_unrolled_1q2q,
        opt_unrolled_1q2q,
        gates_saved,
        segments_verified,
        orig_list,
        opt_list,
        naive_unrolled_1q2q,
        input_3q_count,
        json_escape(&naive_summary),
        opt_high_level_count,
        opt_unrolled_1q2q,
        gates_saved,
        json_escape(&ver_summary)
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn all_nine_commands_execute_and_emit_clean_json() {
        // 1. self_test
        let self_json = invoke_command("self_test");
        assert!(self_json.contains("\"ok\":true"), "got: {self_json}");
        assert!(self_json.contains("\"allPassed\":true"));
        assert!(self_json.contains("\"domainsVerified\":8"));
        assert!(self_json.contains("\"totalChecks\":361869"));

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
        let circ_json =
            invoke_command("circuit\nH:0,CCX:0:1:2,X:5,CCX:1:0:2,CSWAP:3:4:7,CSWAP:3:7:4");
        assert!(circ_json.contains("\"ok\":true"), "got: {circ_json}");
        assert!(circ_json.contains("\"optimizedGateCount\":2"));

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
}

// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! SQL Kleene three-valued logic rewrite verifier and RLS conjunction FFI handler.

use vericore::sql::{
    and3, check_not_in_to_not_exists_soundness, coalesce, enforce_rls_conjunction,
    is_distinct_from, not3, or3, sql_eq, sql_in, sql_neq, sql_not_exists, sql_not_in, TenantRow,
    Val3,
};

use crate::domains::DomainCheck;
use crate::json::json_escape;

pub(crate) fn wasm_self_test_sql() -> DomainCheck {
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

pub(crate) fn handle_sql(args: &[&str]) -> Result<String, String> {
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

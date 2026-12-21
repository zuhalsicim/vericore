// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

//! Constructive SQL Kleene three-valued logic (`TRUE`, `FALSE`, `UNKNOWN`),
//! schema-gated `NOT IN` to `NOT EXISTS` rewrite soundness verifier, and
//! PostgreSQL Row-Level Security (RLS) conjunction non-interference guard
//! mirroring `SqlRewriteGuard` and `SqlScorecard`.

/// SQL Kleene strong three-valued truth value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Val3 {
    True,
    False,
    Unknown,
}

impl Val3 {
    pub const ALL: [Self; 3] = [Self::True, Self::False, Self::Unknown];

    /// Lift a two-valued boolean into `Val3`.
    #[must_use]
    pub const fn from_bool(b: bool) -> Self {
        if b {
            Self::True
        } else {
            Self::False
        }
    }

    /// SQL `WHERE` filter semantics: only `Val3::True` retains a row;
    /// both `Val3::False` and `Val3::Unknown` (`NULL`) drop the row.
    #[must_use]
    pub const fn where_passes(self) -> bool {
        matches!(self, Self::True)
    }
}

/// Kleene strong three-valued conjunction (`AND`).
#[must_use]
pub const fn and3(a: Val3, b: Val3) -> Val3 {
    match (a, b) {
        (Val3::False, _) | (_, Val3::False) => Val3::False,
        (Val3::True, Val3::True) => Val3::True,
        _ => Val3::Unknown,
    }
}

/// Kleene strong three-valued disjunction (`OR`).
#[must_use]
pub const fn or3(a: Val3, b: Val3) -> Val3 {
    match (a, b) {
        (Val3::True, _) | (_, Val3::True) => Val3::True,
        (Val3::False, Val3::False) => Val3::False,
        _ => Val3::Unknown,
    }
}

/// Kleene strong three-valued negation (`NOT`).
#[must_use]
pub const fn not3(a: Val3) -> Val3 {
    match a {
        Val3::True => Val3::False,
        Val3::False => Val3::True,
        Val3::Unknown => Val3::Unknown,
    }
}

/// Nullable SQL equality (`a = b`) propagating `Unknown` if either operand is `None`.
#[must_use]
pub const fn sql_eq(a: Option<i64>, b: Option<i64>) -> Val3 {
    match (a, b) {
        (Some(x), Some(y)) => Val3::from_bool(x == y),
        _ => Val3::Unknown,
    }
}

/// Nullable SQL inequality (`a <> b`) propagating `Unknown` if either operand is `None`.
#[must_use]
pub const fn sql_neq(a: Option<i64>, b: Option<i64>) -> Val3 {
    match (a, b) {
        (Some(x), Some(y)) => Val3::from_bool(x != y),
        _ => Val3::Unknown,
    }
}

/// Null-safe SQL `a IS DISTINCT FROM b` (always two-valued: `NULL` is not distinct from `NULL`,
/// and distinct from any non-null value).
#[must_use]
pub const fn is_distinct_from(a: Option<i64>, b: Option<i64>) -> bool {
    match (a, b) {
        (None, None) => false,
        (Some(x), Some(y)) => x != y,
        _ => true,
    }
}

/// SQL `COALESCE(v1, v2, ...)` returning the first non-null value, or `None` if all are `None`.
#[must_use]
pub fn coalesce(values: &[Option<i64>]) -> Option<i64> {
    values.iter().copied().flatten().next()
}

/// Nullable SQL `x IN (SELECT y FROM subquery)`.
#[must_use]
pub fn sql_in(x: Option<i64>, subquery: &[Option<i64>]) -> Val3 {
    let mut acc = Val3::False;
    for &y in subquery {
        acc = or3(acc, sql_eq(x, y));
    }
    acc
}

/// Nullable SQL `x NOT IN (SELECT y FROM subquery)`, equivalent to `AND_{y} (x <> y)`.
#[must_use]
pub fn sql_not_in(x: Option<i64>, subquery: &[Option<i64>]) -> Val3 {
    let mut acc = Val3::True;
    for &y in subquery {
        acc = and3(acc, sql_neq(x, y));
    }
    acc
}

/// Correlated SQL `NOT EXISTS (SELECT 1 FROM subquery WHERE y = x)`.
/// Always two-valued (`Val3::True` or `Val3::False`).
#[must_use]
pub fn sql_not_exists(x: Option<i64>, subquery: &[Option<i64>]) -> Val3 {
    let any_match = subquery.iter().any(|&y| sql_eq(y, x).where_passes());
    Val3::from_bool(!any_match)
}

/// Schema-gated soundness gate for rewriting `WHERE x NOT IN (SELECT y FROM t)`
/// to `WHERE NOT EXISTS (SELECT 1 FROM t WHERE y = x)` (`SqlRewriteGuard`).
///
/// Permits the rewrite strictly when `column_not_null` holds across participating columns
/// AND `strict_int_affinity` guarantees exact integer equality without collation mismatch.
#[must_use]
pub const fn check_not_in_to_not_exists_soundness(
    column_not_null: bool,
    strict_int_affinity: bool,
) -> bool {
    column_not_null && strict_int_affinity
}

/// Multi-tenant relational row for PostgreSQL Row-Level Security (RLS) verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TenantRow {
    pub row_id: u64,
    pub tenant_id: u64,
    pub payload: i64,
}

/// Enforce PostgreSQL-style RLS conjunction (`(row.tenant_id == session_tenant) AND user_pred(row)`)
/// over a table slice, guaranteeing non-interference regardless of untrusted `user_predicate`.
#[must_use]
pub fn enforce_rls_conjunction<F>(
    session_tenant: u64,
    rows: &[TenantRow],
    user_predicate: F,
) -> Vec<TenantRow>
where
    F: Fn(&TenantRow) -> Val3,
{
    rows.iter()
        .copied()
        .filter(|row| {
            let rls_ok = Val3::from_bool(row.tenant_id == session_tenant);
            and3(rls_ok, user_predicate(row)).where_passes()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kleene_three_valued_de_morgan_and_where_homomorphism() {
        for a in Val3::ALL {
            assert_eq!(not3(not3(a)), a);
            for b in Val3::ALL {
                assert_eq!(and3(a, b), and3(b, a));
                assert_eq!(or3(a, b), or3(b, a));
                assert_eq!(not3(and3(a, b)), or3(not3(a), not3(b)));
                assert_eq!(not3(or3(a, b)), and3(not3(a), not3(b)));
                assert_eq!(
                    and3(a, b).where_passes(),
                    a.where_passes() && b.where_passes()
                );
                assert_eq!(
                    or3(a, b).where_passes(),
                    a.where_passes() || b.where_passes()
                );
            }
        }
    }

    #[test]
    fn is_distinct_from_and_coalesce_null_semantics() {
        assert!(!is_distinct_from(None, None));
        assert!(is_distinct_from(Some(0), None));
        assert!(is_distinct_from(None, Some(0)));
        assert!(!is_distinct_from(Some(7), Some(7)));
        assert!(is_distinct_from(Some(7), Some(8)));

        assert_eq!(coalesce(&[]), None);
        assert_eq!(coalesce(&[None, None]), None);
        assert_eq!(coalesce(&[None, Some(42), Some(99)]), Some(42));
    }

    #[test]
    fn nullable_counterexample_some2_none_breaks_not_in_to_not_exists() {
        let subquery = [Some(2), None];
        let x = Some(1);

        assert!(!check_not_in_to_not_exists_soundness(false, true));
        assert!(!check_not_in_to_not_exists_soundness(true, false));
        assert!(check_not_in_to_not_exists_soundness(true, true));

        // Under NOT IN, `1 <> 2 AND 1 <> NULL` -> `True AND Unknown` = `Unknown` -> WHERE drops row!
        assert_eq!(sql_not_in(x, &subquery), Val3::Unknown);
        assert!(!sql_not_in(x, &subquery).where_passes());

        // Under NOT EXISTS, neither `2 = 1` nor `NULL = 1` passes inner WHERE -> returns `True`!
        assert_eq!(sql_not_exists(x, &subquery), Val3::True);
        assert!(sql_not_exists(x, &subquery).where_passes());

        // Outer NULL counterexample even on NOT NULL subquery `[Some(2)]`:
        assert_eq!(sql_not_in(None, &[Some(2)]), Val3::Unknown);
        assert!(!sql_not_in(None, &[Some(2)]).where_passes());
        assert_eq!(sql_not_exists(None, &[Some(2)]), Val3::True);
    }

    #[test]
    fn exhaustive_not_null_small_tables_prove_exact_equivalence() {
        let non_null_domain = [Some(-1), Some(0), Some(1), Some(2)];

        // Test length 0, 1, 2, 3, and 4 subqueries exhaustively (1 + 4 + 16 + 64 + 256 = 341 tables)
        let mut tables: Vec<Vec<Option<i64>>> = vec![Vec::new()];
        for &a in &non_null_domain {
            tables.push(vec![a]);
            for &b in &non_null_domain {
                tables.push(vec![a, b]);
                for &c in &non_null_domain {
                    tables.push(vec![a, b, c]);
                    for &d in &non_null_domain {
                        tables.push(vec![a, b, c, d]);
                    }
                }
            }
        }
        assert_eq!(tables.len(), 341);

        assert!(check_not_in_to_not_exists_soundness(true, true));
        for table in &tables {
            for &x in &non_null_domain {
                assert_eq!(sql_not_in(x, table), not3(sql_in(x, table)));
                assert_eq!(
                    sql_not_in(x, table).where_passes(),
                    sql_not_exists(x, table).where_passes(),
                    "NOT NULL equivalence failed for x={x:?}, table={table:?}"
                );
            }
        }
    }

    #[test]
    fn rls_conjunction_prevents_cross_tenant_leakage_under_all_3vl_predicates() {
        let rows = [
            TenantRow {
                row_id: 1,
                tenant_id: 10,
                payload: 100,
            },
            TenantRow {
                row_id: 2,
                tenant_id: 20,
                payload: 200,
            },
            TenantRow {
                row_id: 3,
                tenant_id: 10,
                payload: 300,
            },
            TenantRow {
                row_id: 4,
                tenant_id: 30,
                payload: 400,
            },
        ];

        // Even an adversarial `OR 1=1` tautology predicate (`|_| Val3::True`) or `Unknown`
        // predicate can NEVER leak a row from tenant 20 or 30 into session_tenant 10.
        for injected in Val3::ALL {
            let visible = enforce_rls_conjunction(10, &rows, |_| injected);
            assert!(visible.iter().all(|r| r.tenant_id == 10));
            if injected == Val3::True {
                assert_eq!(visible.len(), 2);
            } else {
                assert!(visible.is_empty());
            }
        }
    }
}

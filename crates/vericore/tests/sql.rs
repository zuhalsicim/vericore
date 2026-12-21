// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

use vericore::sql::{
    check_not_in_to_not_exists_soundness, enforce_rls_conjunction, sql_not_exists, sql_not_in,
    TenantRow, Val3,
};

#[test]
fn umbrella_sql_kleene_null_traps_and_rls_conjunction() {
    assert!(!check_not_in_to_not_exists_soundness(false, true));
    assert!(check_not_in_to_not_exists_soundness(true, true));

    let sub = [Some(10), None];
    assert_eq!(sql_not_in(Some(99), &sub), Val3::Unknown);
    assert_eq!(sql_not_exists(Some(99), &sub), Val3::True);

    let table = [
        TenantRow {
            row_id: 1,
            tenant_id: 100,
            payload: 1,
        },
        TenantRow {
            row_id: 2,
            tenant_id: 200,
            payload: 2,
        },
    ];
    let visible = enforce_rls_conjunction(100, &table, |_| Val3::True);
    assert_eq!(visible.len(), 1);
    assert_eq!(visible[0].tenant_id, 100);
}

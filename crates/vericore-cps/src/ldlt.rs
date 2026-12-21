// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Division-only exact rational $L D L^T$ Sum-of-Squares Gram matrix verifier (`LyapunovLean4.SOS`).

use crate::qrat::{CpsError, QRat};

/// Outcome of exact rational division-only $L D L^T$ Gram matrix verification
/// (`zeroth-research/reactor#109`, `oxford-oxcav/fossil#4`, `LyapunovLean4.SOS`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LdltOutcome {
    /// Exact $G = L D L^T$ factorization verified with non-negative (or strictly positive) pivots.
    Certified {
        lower: Vec<Vec<QRat>>,
        pivots: Vec<QRat>,
        strictly_positive_definite: bool,
    },
    /// Matrix failed PSD or PD check, accompanied by an exact rational witness `x != 0`
    /// where `x^T G x = quadratic_form_value <= 0`.
    Refuted {
        pivot_index: usize,
        pivot_value: QRat,
        witness: Vec<QRat>,
        quadratic_form_value: QRat,
    },
}

/// Evaluate exact rational quadratic form $x^T G x$.
pub fn eval_quadratic_form(gram: &[Vec<QRat>], x: &[QRat]) -> Result<QRat, CpsError> {
    let n = gram.len();
    if n == 0 {
        return Err(CpsError::EmptyMatrix);
    }
    if x.len() != n {
        return Err(CpsError::DimensionMismatch {
            expected: n,
            actual: x.len(),
        });
    }
    let mut sum = QRat::ZERO;
    for (i, row) in gram.iter().enumerate() {
        if row.len() != n {
            return Err(CpsError::NonSquareMatrix {
                rows: n,
                cols: row.len(),
            });
        }
        for (j, &g_ij) in row.iter().enumerate() {
            let term = x[i].checked_mul(g_ij)?.checked_mul(x[j])?;
            sum = sum.checked_add(term)?;
        }
    }
    Ok(sum)
}

fn validate_symmetric_gram(gram: &[Vec<QRat>]) -> Result<usize, CpsError> {
    let n = gram.len();
    if n == 0 {
        return Err(CpsError::EmptyMatrix);
    }
    for (i, row) in gram.iter().enumerate() {
        if row.len() != n {
            return Err(CpsError::NonSquareMatrix {
                rows: n,
                cols: row.len(),
            });
        }
        for j in (i + 1)..n {
            if gram[i][j] != gram[j][i] {
                return Err(CpsError::AsymmetricMatrix { row: i, col: j });
            }
        }
    }
    Ok(n)
}

/// Solve `L_{0..=k, 0..=k}^T x_{0..=k} = rhs` by exact rational backward substitution
/// (where `L` is unit lower-triangular) and zero-pad `x_{k+1..n} = 0`.
fn backsolve_unit_upper(
    lower: &[Vec<QRat>],
    n: usize,
    max_idx: usize,
    rhs: &[(usize, QRat)],
) -> Result<Vec<QRat>, CpsError> {
    let mut x = vec![QRat::ZERO; n];
    for &(idx, val) in rhs {
        x[idx] = val;
    }
    for i in (0..=max_idx).rev() {
        let mut acc = x[i];
        for m in (i + 1)..=max_idx {
            let prod = lower[m][i].checked_mul(x[m])?;
            acc = acc.checked_sub(prod)?;
        }
        x[i] = acc;
    }
    Ok(x)
}

fn verify_exact_reconstruction(
    gram: &[Vec<QRat>],
    lower: &[Vec<QRat>],
    pivots: &[QRat],
) -> Result<bool, CpsError> {
    let n = gram.len();
    for i in 0..n {
        for j in 0..=i {
            let mut acc = QRat::ZERO;
            for k in 0..=j {
                let term = lower[i][k]
                    .checked_mul(pivots[k])?
                    .checked_mul(lower[j][k])?;
                acc = acc.checked_add(term)?;
            }
            if acc != gram[i][j] {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn ldlt_decompose_impl(
    gram: &[Vec<QRat>],
    require_strict_pd: bool,
) -> Result<LdltOutcome, CpsError> {
    let n = validate_symmetric_gram(gram)?;
    let mut lower = vec![vec![QRat::ZERO; n]; n];
    let mut pivots = vec![QRat::ZERO; n];
    for (i, row) in lower.iter_mut().enumerate() {
        row[i] = QRat::ONE;
    }

    for j in 0..n {
        let mut d_j = gram[j][j];
        for k in 0..j {
            let l_jk_sq = lower[j][k].checked_mul(lower[j][k])?;
            let sub = l_jk_sq.checked_mul(pivots[k])?;
            d_j = d_j.checked_sub(sub)?;
        }
        pivots[j] = d_j;

        if d_j.is_negative() || (require_strict_pd && d_j.is_zero()) {
            let witness = backsolve_unit_upper(&lower, n, j, &[(j, QRat::ONE)])?;
            let qval = eval_quadratic_form(gram, &witness)?;
            return Ok(LdltOutcome::Refuted {
                pivot_index: j,
                pivot_value: d_j,
                witness,
                quadratic_form_value: qval,
            });
        }

        if d_j.is_zero() {
            for i in (j + 1)..n {
                let mut r_ij = gram[i][j];
                for k in 0..j {
                    let sub = lower[i][k]
                        .checked_mul(lower[j][k])?
                        .checked_mul(pivots[k])?;
                    r_ij = r_ij.checked_sub(sub)?;
                }
                if !r_ij.is_zero() {
                    let mut d_i_rem = gram[i][i];
                    for k in 0..j {
                        let sub = lower[i][k]
                            .checked_mul(lower[i][k])?
                            .checked_mul(pivots[k])?;
                        d_i_rem = d_i_rem.checked_sub(sub)?;
                    }
                    let two_r = QRat::TWO.checked_mul(r_ij)?;
                    let target = d_i_rem
                        .checked_abs()?
                        .checked_add(QRat::ONE)?
                        .checked_neg()?;
                    let y_j = target.checked_div(two_r)?;
                    let witness = backsolve_unit_upper(&lower, n, i, &[(j, y_j), (i, QRat::ONE)])?;
                    let qval = eval_quadratic_form(gram, &witness)?;
                    return Ok(LdltOutcome::Refuted {
                        pivot_index: j,
                        pivot_value: r_ij.checked_abs()?.checked_neg()?,
                        witness,
                        quadratic_form_value: qval,
                    });
                }
                lower[i][j] = QRat::ZERO;
            }
        } else {
            for i in (j + 1)..n {
                let mut r_ij = gram[i][j];
                for k in 0..j {
                    let sub = lower[i][k]
                        .checked_mul(lower[j][k])?
                        .checked_mul(pivots[k])?;
                    r_ij = r_ij.checked_sub(sub)?;
                }
                lower[i][j] = r_ij.checked_div(d_j)?;
            }
        }
    }

    debug_assert!(verify_exact_reconstruction(gram, &lower, &pivots)?);
    let strictly_positive_definite = pivots.iter().all(|p| p.is_positive());
    Ok(LdltOutcome::Certified {
        lower,
        pivots,
        strictly_positive_definite,
    })
}

/// Verify exact rational Positive Semidefiniteness ($G \succeq 0$, all pivots $d_i \ge 0$)
/// via division-only $L D L^T$ decomposition.
pub fn verify_psd_ldlt(gram: &[Vec<QRat>]) -> Result<LdltOutcome, CpsError> {
    ldlt_decompose_impl(gram, false)
}

/// Verify exact rational strict Positive Definiteness ($G \succ 0$, all pivots $d_i > 0$)
/// via division-only $L D L^T$ decomposition.
pub fn verify_pd_ldlt(gram: &[Vec<QRat>]) -> Result<LdltOutcome, CpsError> {
    ldlt_decompose_impl(gram, true)
}

/// Parse a semicolon-and-comma separated rational matrix specification
/// (such as `"1, 1; 1, 999999/1000000"`).
pub fn parse_gram_matrix(spec: &str) -> Result<Vec<Vec<QRat>>, CpsError> {
    let mut rows = Vec::new();
    for raw_row in spec.split(';') {
        let trimmed = raw_row.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut row = Vec::new();
        for cell in trimmed.split(',') {
            row.push(QRat::parse(cell)?);
        }
        rows.push(row);
    }
    let _ = validate_symmetric_gram(&rows)?;
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_ldlt_certifies_true_sos_and_refutes_float_false_psd_with_exact_witness() {
        let false_gram = parse_gram_matrix("1, 1; 1, 999999/1000000").expect("parse 2x2");
        match verify_psd_ldlt(&false_gram).expect("ldlt") {
            LdltOutcome::Refuted {
                pivot_index,
                pivot_value,
                witness,
                quadratic_form_value,
            } => {
                assert_eq!(pivot_index, 1);
                assert_eq!(pivot_value, QRat::new(-1, 1_000_000).unwrap());
                assert_eq!(quadratic_form_value, pivot_value);
                assert!(quadratic_form_value.is_negative());
                assert_eq!(
                    eval_quadratic_form(&false_gram, &witness).unwrap(),
                    quadratic_form_value
                );
            }
            LdltOutcome::Certified { .. } => panic!("false PSD candidate must be refuted"),
        }

        let pd_4x4 = parse_gram_matrix(
            "4, 2, -2, 0; \
             2, 5, 1, -2; \
             -2, 1, 6, 1; \
             0, -2, 1, 3",
        )
        .expect("parse 4x4");
        match verify_pd_ldlt(&pd_4x4).expect("pd 4x4") {
            LdltOutcome::Certified {
                lower,
                pivots,
                strictly_positive_definite,
            } => {
                assert!(strictly_positive_definite);
                assert_eq!(pivots.len(), 4);
                assert!(pivots.iter().all(|p| p.is_positive()));
                assert!(verify_exact_reconstruction(&pd_4x4, &lower, &pivots).unwrap());
            }
            LdltOutcome::Refuted { .. } => panic!("valid 4x4 PD Gram matrix must certify"),
        }

        let indef_zero = parse_gram_matrix("0, 1; 1, 0").expect("0,1;1,0");
        match verify_psd_ldlt(&indef_zero).expect("indef") {
            LdltOutcome::Refuted {
                quadratic_form_value,
                ..
            } => assert!(quadratic_form_value.is_negative()),
            LdltOutcome::Certified { .. } => panic!("[[0,1],[1,0]] is indefinite"),
        }
    }
}

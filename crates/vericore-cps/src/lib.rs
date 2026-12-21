#![forbid(unsafe_code)]

//! Exact 128-bit rational division-only $L D L^T$ Sum-of-Squares (SOS) positive-semidefinite
//! and positive-definite Gram matrix verifier plus Whitney peg-insertion contact-jamming
//! margin and polytope projection safety shield mirroring `LyapunovLean4` and `CadPegSafety`.

use std::cmp::Ordering;
use std::fmt;

/// Errors returned by exact rational cyber-physical verification routines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CpsError {
    ZeroDenominator,
    Overflow,
    ParseError(String),
    EmptyMatrix,
    NonSquareMatrix { rows: usize, cols: usize },
    AsymmetricMatrix { row: usize, col: usize },
    DimensionMismatch { expected: usize, actual: usize },
    InvalidShieldSpec(&'static str),
}

impl fmt::Display for CpsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDenominator => write!(f, "rational denominator must be non-zero"),
            Self::Overflow => write!(f, "128-bit exact rational arithmetic overflow"),
            Self::ParseError(raw) => write!(f, "invalid rational literal: {raw}"),
            Self::EmptyMatrix => write!(f, "Gram matrix must be non-empty"),
            Self::NonSquareMatrix { rows, cols } => {
                write!(f, "Gram matrix must be square (got {rows}x{cols})")
            }
            Self::AsymmetricMatrix { row, col } => {
                write!(f, "Gram matrix is not symmetric at ({row}, {col})")
            }
            Self::DimensionMismatch { expected, actual } => {
                write!(
                    f,
                    "vector dimension mismatch (expected {expected}, got {actual})"
                )
            }
            Self::InvalidShieldSpec(msg) => write!(f, "invalid shield specification: {msg}"),
        }
    }
}

impl std::error::Error for CpsError {}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

const fn mul_u128_wide(x: u128, y: u128) -> (u128, u128) {
    let x_lo = x & 0xFFFF_FFFF_FFFF_FFFF;
    let x_hi = x >> 64;
    let y_lo = y & 0xFFFF_FFFF_FFFF_FFFF;
    let y_hi = y >> 64;

    let p0 = x_lo * y_lo;
    let p1 = x_lo * y_hi;
    let p2 = x_hi * y_lo;
    let p3 = x_hi * y_hi;

    let mid1 = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
    let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | (mid1 << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid1 >> 64);
    (hi, lo)
}

fn cmp_products(a: i128, b: i128, c: i128, d: i128) -> Ordering {
    match (a.cmp(&0), c.cmp(&0)) {
        (Ordering::Less, Ordering::Equal | Ordering::Greater)
        | (Ordering::Equal, Ordering::Greater) => Ordering::Less,
        (Ordering::Greater, Ordering::Equal | Ordering::Less)
        | (Ordering::Equal, Ordering::Less) => Ordering::Greater,
        (Ordering::Equal, Ordering::Equal) => Ordering::Equal,
        (Ordering::Greater, Ordering::Greater) => mul_u128_wide(a.unsigned_abs(), b.unsigned_abs())
            .cmp(&mul_u128_wide(c.unsigned_abs(), d.unsigned_abs())),
        (Ordering::Less, Ordering::Less) => mul_u128_wide(c.unsigned_abs(), d.unsigned_abs())
            .cmp(&mul_u128_wide(a.unsigned_abs(), b.unsigned_abs())),
    }
}

/// Exact reduced 128-bit rational number `num / den` (`den > 0`, `gcd(|num|, den) == 1`)
/// mirroring `LyapunovLean4.QRat` and `CadPegSafety.QRat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QRat {
    num: i128,
    den: i128,
}

impl QRat {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };
    pub const TWO: Self = Self { num: 2, den: 1 };

    /// Construct a GCD-normalized rational `num / den`.
    pub fn new(num: i128, den: i128) -> Result<Self, CpsError> {
        if den == 0 {
            return Err(CpsError::ZeroDenominator);
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let (n, d) = if den < 0 {
            (
                num.checked_neg().ok_or(CpsError::Overflow)?,
                den.checked_neg().ok_or(CpsError::Overflow)?,
            )
        } else {
            (num, den)
        };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs());
        let g_i = i128::try_from(g).map_err(|_| CpsError::Overflow)?;
        Ok(Self {
            num: n / g_i,
            den: d / g_i,
        })
    }

    #[must_use]
    pub const fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    #[must_use]
    pub const fn num(self) -> i128 {
        self.num
    }

    #[must_use]
    pub const fn den(self) -> i128 {
        self.den
    }

    #[must_use]
    pub const fn is_zero(self) -> bool {
        self.num == 0
    }

    #[must_use]
    pub const fn is_positive(self) -> bool {
        self.num > 0
    }

    #[must_use]
    pub const fn is_negative(self) -> bool {
        self.num < 0
    }

    /// Parse exact integer (`"5"`), fraction (`"-3/4"`), or decimal (`"0.999999"`).
    pub fn parse(raw: &str) -> Result<Self, CpsError> {
        let trimmed = raw.trim();
        if let Some((n_str, d_str)) = trimmed.split_once('/') {
            let n: i128 = n_str
                .trim()
                .parse()
                .map_err(|_| CpsError::ParseError(trimmed.to_string()))?;
            let d: i128 = d_str
                .trim()
                .parse()
                .map_err(|_| CpsError::ParseError(trimmed.to_string()))?;
            return Self::new(n, d);
        }
        if let Some((whole, frac)) = trimmed.split_once('.') {
            let (neg, whole_abs) = if let Some(rest) = whole.strip_prefix('-') {
                (true, rest)
            } else if let Some(rest) = whole.strip_prefix('+') {
                (false, rest)
            } else {
                (false, whole)
            };
            if frac.is_empty()
                || !frac.bytes().all(|b| b.is_ascii_digit())
                || (!whole_abs.is_empty() && !whole_abs.bytes().all(|b| b.is_ascii_digit()))
            {
                return Err(CpsError::ParseError(trimmed.to_string()));
            }
            let scale = 10_i128
                .checked_pow(u32::try_from(frac.len()).map_err(|_| CpsError::Overflow)?)
                .ok_or(CpsError::Overflow)?;
            let w: i128 = if whole_abs.is_empty() {
                0
            } else {
                whole_abs
                    .parse()
                    .map_err(|_| CpsError::ParseError(trimmed.to_string()))?
            };
            let f: i128 = frac
                .parse()
                .map_err(|_| CpsError::ParseError(trimmed.to_string()))?;
            let mag = w
                .checked_mul(scale)
                .and_then(|v| v.checked_add(f))
                .ok_or(CpsError::Overflow)?;
            let signed = if neg {
                mag.checked_neg().ok_or(CpsError::Overflow)?
            } else {
                mag
            };
            return Self::new(signed, scale);
        }
        let n: i128 = trimmed
            .parse()
            .map_err(|_| CpsError::ParseError(trimmed.to_string()))?;
        Ok(Self::from_int(n))
    }

    pub fn checked_neg(self) -> Result<Self, CpsError> {
        Ok(Self {
            num: self.num.checked_neg().ok_or(CpsError::Overflow)?,
            den: self.den,
        })
    }

    pub fn checked_abs(self) -> Result<Self, CpsError> {
        if self.num < 0 {
            self.checked_neg()
        } else {
            Ok(self)
        }
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, CpsError> {
        let g = gcd_u128(self.den.unsigned_abs(), rhs.den.unsigned_abs());
        let g_i = i128::try_from(g).map_err(|_| CpsError::Overflow)?;
        let a_den_red = self.den / g_i;
        let b_den_red = rhs.den / g_i;
        let lhs_term = self.num.checked_mul(b_den_red).ok_or(CpsError::Overflow)?;
        let rhs_term = rhs.num.checked_mul(a_den_red).ok_or(CpsError::Overflow)?;
        let num = lhs_term.checked_add(rhs_term).ok_or(CpsError::Overflow)?;
        let den = a_den_red.checked_mul(rhs.den).ok_or(CpsError::Overflow)?;
        Self::new(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, CpsError> {
        self.checked_add(rhs.checked_neg()?)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, CpsError> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den.unsigned_abs());
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den.unsigned_abs());
        let g1_i = i128::try_from(g1).map_err(|_| CpsError::Overflow)?;
        let g2_i = i128::try_from(g2).map_err(|_| CpsError::Overflow)?;
        let num = (self.num / g1_i)
            .checked_mul(rhs.num / g2_i)
            .ok_or(CpsError::Overflow)?;
        let den = (self.den / g2_i)
            .checked_mul(rhs.den / g1_i)
            .ok_or(CpsError::Overflow)?;
        Ok(Self { num, den })
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, CpsError> {
        if rhs.num == 0 {
            return Err(CpsError::ZeroDenominator);
        }
        let inv = Self::new(rhs.den, rhs.num)?;
        self.checked_mul(inv)
    }

    #[must_use]
    pub fn clamp(self, lo: Self, hi: Self) -> Self {
        if self < lo {
            lo
        } else if self > hi {
            hi
        } else {
            self
        }
    }

    #[must_use]
    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }
}

impl Ord for QRat {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_products(self.num, other.den, other.num, self.den)
    }
}

impl PartialOrd for QRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for QRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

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
            // PSD zero-pivot check: all remaining column residuals r_{i, j} (i > j) must vanish.
            for i in (j + 1)..n {
                let mut r_ij = gram[i][j];
                for k in 0..j {
                    let sub = lower[i][k]
                        .checked_mul(lower[j][k])?
                        .checked_mul(pivots[k])?;
                    r_ij = r_ij.checked_sub(sub)?;
                }
                if !r_ij.is_zero() {
                    // Residual 2x2 Schur block [[0, r_ij], [r_ij, d_i_rem]] is indefinite!
                    // Choose y_i = 1 and y_j such that 2 * r_ij * y_j + d_i_rem < 0.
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

/// Exact rational Whitney peg-insertion jamming margin result (`CadPegSafety.WhitneyJamming`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WhitneyJammingCheck {
    /// Frictional moment-lateral demand `|mu * (f1 - f2) + m_over_r|`.
    pub demand: QRat,
    /// Applied downward axial insertion force `f_z`.
    pub axial_force: QRat,
    /// Strict safety margin `f_z - |mu * (f1 - f2) + m_over_r|`.
    pub margin: QRat,
    /// True iff `mu > 0`, `f_z > 0`, and `|mu * (f1 - f2) + m_over_r| < f_z`.
    pub no_jamming: bool,
}

/// Check Whitney two-point peg-insertion no-jamming margin:
/// `|mu * (f1 - f2) + m_over_r| < f_z` (`CadPegSafety.whitney_no_jamming_iff_axial_overcomes_friction`).
pub fn check_whitney_jamming_margin(
    mu: QRat,
    f1: QRat,
    f2: QRat,
    m_over_r: QRat,
    f_z: QRat,
) -> Result<WhitneyJammingCheck, CpsError> {
    if !mu.is_positive() {
        return Err(CpsError::InvalidShieldSpec(
            "friction coefficient mu must be > 0",
        ));
    }
    let df = f1.checked_sub(f2)?;
    let demand = mu.checked_mul(df)?.checked_add(m_over_r)?.checked_abs()?;
    let margin = f_z.checked_sub(demand)?;
    let no_jamming = f_z.is_positive() && demand < f_z;
    Ok(WhitneyJammingCheck {
        demand,
        axial_force: f_z,
        margin,
        no_jamming,
    })
}

/// Planar 3-component compliance wrench command `(fx, fz, m_theta)` (`CadPegSafety.Wrench`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wrench {
    pub fx: QRat,
    pub fz: QRat,
    pub m_theta: QRat,
}

/// Validated CAD peg-in-hole contact-safety shield specification (`CadPegSafety.ShieldSpec`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldSpec {
    pub mu: QRat,
    pub radius: QRat,
    pub depth: QRat,
    pub fz_min: QRat,
    pub fz_max: QRat,
    pub fx_max: QRat,
    pub m_max: QRat,
}

impl ShieldSpec {
    /// Construct a validated shield specification enforcing `mu > 0`, `radius > 0`,
    /// Whitney's wedging-free depth cone `2 * radius * mu < depth`, and ordered bounds.
    pub fn new(
        mu: QRat,
        radius: QRat,
        depth: QRat,
        fz_min: QRat,
        fz_max: QRat,
        fx_max: QRat,
        m_max: QRat,
    ) -> Result<Self, CpsError> {
        if !mu.is_positive() {
            return Err(CpsError::InvalidShieldSpec("mu must be > 0"));
        }
        if !radius.is_positive() {
            return Err(CpsError::InvalidShieldSpec("radius must be > 0"));
        }
        let crit_wedge = QRat::TWO.checked_mul(radius)?.checked_mul(mu)?;
        if depth <= crit_wedge {
            return Err(CpsError::InvalidShieldSpec(
                "depth must exceed critical wedging cone 2 * radius * mu",
            ));
        }
        if fz_min.is_negative() || fz_min > fz_max || fx_max.is_negative() || m_max.is_negative() {
            return Err(CpsError::InvalidShieldSpec(
                "force/moment bounds must be non-negative and ordered",
            ));
        }
        Ok(Self {
            mu,
            radius,
            depth,
            fz_min,
            fz_max,
            fx_max,
            m_max,
        })
    }

    pub fn two_mu(&self) -> Result<QRat, CpsError> {
        QRat::TWO.checked_mul(self.mu)
    }

    pub fn jam_slope(&self) -> Result<QRat, CpsError> {
        let two_mu_r = self.two_mu()?.checked_mul(self.radius)?;
        let lever_arm = self.depth.checked_add(two_mu_r)?;
        self.mu.checked_mul(lever_arm)
    }

    /// Check all 5 coupled safety invariants (`CadPegSafety.SafeWrench`).
    pub fn is_safe_wrench(&self, u: Wrench) -> Result<bool, CpsError> {
        let abs_fx = u.fx.checked_abs()?;
        let abs_m = u.m_theta.checked_abs()?;
        let two_mu = self.two_mu()?;
        let jam_slope = self.jam_slope()?;
        let coulomb_lhs = self.mu.checked_mul(abs_fx)?;
        let jam_lhs = two_mu
            .checked_mul(u.m_theta)?
            .checked_add(jam_slope.checked_mul(u.fx)?)?
            .checked_abs()?;
        let jam_rhs = self.depth.checked_mul(u.fz)?;

        Ok(self.fz_min <= u.fz
            && u.fz <= self.fz_max
            && abs_fx <= self.fx_max
            && abs_m <= self.m_max
            && coulomb_lhs <= u.fz
            && jam_lhs <= jam_rhs)
    }

    /// Project any candidate wrench `u` onto the coupled 5-constraint no-jamming polytope
    /// (`CadPegSafety.projectShield`).
    pub fn project_shield(&self, u: Wrench) -> Result<Wrench, CpsError> {
        let fz_hat = u.fz.clamp(self.fz_min, self.fz_max);
        let two_mu = self.two_mu()?;
        let jam_slope = self.jam_slope()?;

        let cone_bound = fz_hat.checked_div(self.mu)?;
        let jam_num = self
            .depth
            .checked_mul(fz_hat)?
            .checked_add(two_mu.checked_mul(self.m_max)?)?;
        let jam_feasible_bound = jam_num.checked_div(jam_slope)?;
        let bx = self.fx_max.min(cone_bound.min(jam_feasible_bound));
        let fx_hat = u.fx.clamp(bx.checked_neg()?, bx);

        let depth_fz = self.depth.checked_mul(fz_hat)?;
        let slope_fx = jam_slope.checked_mul(fx_hat)?;
        let jam_lo = depth_fz
            .checked_neg()?
            .checked_sub(slope_fx)?
            .checked_div(two_mu)?;
        let jam_hi = depth_fz.checked_sub(slope_fx)?.checked_div(two_mu)?;

        let m_lo = self.m_max.checked_neg()?.max(jam_lo);
        let m_hi = self.m_max.min(jam_hi);
        let m_hat = u.m_theta.clamp(m_lo, m_hi);

        Ok(Wrench {
            fx: fx_hat,
            fz: fz_hat,
            m_theta: m_hat,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_ldlt_certifies_true_sos_and_refutes_float_false_psd_with_exact_witness() {
        // Floating-point SDP solver output with -1e-6 negative eigenvalue that passes 1e-5 float tolerance:
        // [[1, 1], [1, 999999/1000000]]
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

        // Exact 4x4 positive-definite Gram matrix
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

        // Zero-diagonal off-diagonal indefinite 2x2 [[0, 1], [1, 0]] caught by PSD Schur check
        let indef_zero = parse_gram_matrix("0, 1; 1, 0").expect("0,1;1,0");
        match verify_psd_ldlt(&indef_zero).expect("indef") {
            LdltOutcome::Refuted {
                quadratic_form_value,
                ..
            } => assert!(quadratic_form_value.is_negative()),
            LdltOutcome::Certified { .. } => panic!("[[0,1],[1,0]] is indefinite"),
        }
    }

    #[test]
    fn whitney_jamming_margin_and_polytope_shield_enforce_all_invariants() {
        let mu = QRat::parse("1/5").unwrap();
        let f1 = QRat::from_int(30);
        let f2 = QRat::from_int(5);
        let m_over_r = QRat::from_int(8);
        // |0.2 * 25 + 8| = 13 >= f_z = 12 -> jamming
        let jam = check_whitney_jamming_margin(mu, f1, f2, m_over_r, QRat::from_int(12)).unwrap();
        assert!(!jam.no_jamming);
        assert_eq!(jam.demand, QRat::from_int(13));
        assert_eq!(jam.margin, QRat::from_int(-1));

        // Increase axial force f_z = 15 > 13 -> jamming-free with margin +2
        let safe = check_whitney_jamming_margin(mu, f1, f2, m_over_r, QRat::from_int(15)).unwrap();
        assert!(safe.no_jamming);
        assert_eq!(safe.margin, QRat::from_int(2));

        // 3-stage project_shield test
        let spec = ShieldSpec::new(
            QRat::parse("1/5").unwrap(),
            QRat::from_int(5),
            QRat::from_int(12), // 12 > 2 * 5 * 0.2 = 2
            QRat::from_int(2),
            QRat::from_int(40),
            QRat::from_int(20),
            QRat::from_int(50),
        )
        .expect("valid shield spec");

        let unsafe_cmd = Wrench {
            fx: QRat::from_int(18),
            fz: QRat::from_int(3),
            m_theta: QRat::from_int(45),
        };
        assert!(!spec.is_safe_wrench(unsafe_cmd).unwrap());
        let projected = spec.project_shield(unsafe_cmd).unwrap();
        assert!(spec.is_safe_wrench(projected).unwrap());
        assert_eq!(spec.project_shield(projected).unwrap(), projected);
    }
}

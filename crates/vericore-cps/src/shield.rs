// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Whitney two-point peg-insertion contact-jamming margin and polytope projection shield
//! (`CadPegSafety.WhitneyJamming`, `CadPegSafety.Shield`).

use crate::qrat::{CpsError, QRat};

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
    fn whitney_jamming_margin_and_polytope_shield_enforce_all_invariants() {
        let mu = QRat::parse("1/5").unwrap();
        let f1 = QRat::from_int(30);
        let f2 = QRat::from_int(5);
        let m_over_r = QRat::from_int(8);
        let jam = check_whitney_jamming_margin(mu, f1, f2, m_over_r, QRat::from_int(12)).unwrap();
        assert!(!jam.no_jamming);
        assert_eq!(jam.demand, QRat::from_int(13));
        assert_eq!(jam.margin, QRat::from_int(-1));

        let safe = check_whitney_jamming_margin(mu, f1, f2, m_over_r, QRat::from_int(15)).unwrap();
        assert!(safe.no_jamming);
        assert_eq!(safe.margin, QRat::from_int(2));

        let spec = ShieldSpec::new(
            QRat::parse("1/5").unwrap(),
            QRat::from_int(5),
            QRat::from_int(12),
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

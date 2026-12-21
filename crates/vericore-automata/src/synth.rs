//! Compositional 2D grid program synthesis pruning helpers mirroring `CompositionalGridSynth`.
//!
//! Provides exact dihedral `D4` spatial symmetries, pointwise color operations, algebraic
//! normal-form canonicalization (`D4` prefix commutation + color-chain reduction),
//! over-approximating reachability invariants (`shape_compatible`, `palette_bound`), and
//! SHA-256 observational-equivalence signatures over demonstration inputs.

use crate::sha256::sha256_bytes;

/// Rectangular 2D color grid backed by row-major `u8` cells.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Grid {
    height: usize,
    width: usize,
    cells: Vec<u8>,
}

impl Grid {
    /// Construct a `height x width` grid from row-major `cells`.
    ///
    /// Returns `None` if `height * width` overflows or does not match `cells.len()`.
    #[must_use]
    pub fn new(height: usize, width: usize, cells: Vec<u8>) -> Option<Self> {
        let expected = height.checked_mul(width)?;
        if cells.len() != expected {
            return None;
        }
        Some(Self {
            height,
            width,
            cells,
        })
    }

    #[must_use]
    pub const fn height(&self) -> usize {
        self.height
    }

    #[must_use]
    pub const fn width(&self) -> usize {
        self.width
    }

    #[must_use]
    pub fn cells(&self) -> &[u8] {
        &self.cells
    }

    /// Read cell `(r, c)`, returning `0` out of bounds (matching `CompositionalGridSynth.Grid.cell`).
    #[must_use]
    pub fn cell(&self, r: usize, c: usize) -> u8 {
        if r < self.height && c < self.width {
            self.cells[r * self.width + c]
        } else {
            0
        }
    }

    /// 90-degree clockwise rotation: `(H, W) -> (W, H)`, `out[r, c] = in[H - 1 - c, r]`.
    #[must_use]
    pub fn rot90(&self) -> Self {
        let out_h = self.width;
        let out_w = self.height;
        let mut out = vec![0u8; out_h * out_w];
        for r in 0..out_h {
            for c in 0..out_w {
                out[r * out_w + c] = self.cell(self.height - 1 - c, r);
            }
        }
        Self {
            height: out_h,
            width: out_w,
            cells: out,
        }
    }

    /// 180-degree rotation: `(H, W) -> (H, W)`.
    #[must_use]
    pub fn rot180(&self) -> Self {
        let mut out = vec![0u8; self.height * self.width];
        for r in 0..self.height {
            for c in 0..self.width {
                out[r * self.width + c] = self.cell(self.height - 1 - r, self.width - 1 - c);
            }
        }
        Self {
            height: self.height,
            width: self.width,
            cells: out,
        }
    }

    /// 270-degree clockwise rotation: `(H, W) -> (W, H)`.
    #[must_use]
    pub fn rot270(&self) -> Self {
        let out_h = self.width;
        let out_w = self.height;
        let mut out = vec![0u8; out_h * out_w];
        for r in 0..out_h {
            for c in 0..out_w {
                out[r * out_w + c] = self.cell(c, self.width - 1 - r);
            }
        }
        Self {
            height: out_h,
            width: out_w,
            cells: out,
        }
    }

    /// Horizontal reflection (left-right flip): `out[r, c] = in[r, W - 1 - c]`.
    #[must_use]
    pub fn flip_h(&self) -> Self {
        let mut out = vec![0u8; self.height * self.width];
        for r in 0..self.height {
            for c in 0..self.width {
                out[r * self.width + c] = self.cell(r, self.width - 1 - c);
            }
        }
        Self {
            height: self.height,
            width: self.width,
            cells: out,
        }
    }

    /// Vertical reflection (top-bottom flip): `out[r, c] = in[H - 1 - r, c]`.
    #[must_use]
    pub fn flip_v(&self) -> Self {
        let mut out = vec![0u8; self.height * self.width];
        for r in 0..self.height {
            for c in 0..self.width {
                out[r * self.width + c] = self.cell(self.height - 1 - r, c);
            }
        }
        Self {
            height: self.height,
            width: self.width,
            cells: out,
        }
    }

    /// Main-diagonal transpose: `(H, W) -> (W, H)`, `out[r, c] = in[c, r]`.
    #[must_use]
    pub fn transpose(&self) -> Self {
        let out_h = self.width;
        let out_w = self.height;
        let mut out = vec![0u8; out_h * out_w];
        for r in 0..out_h {
            for c in 0..out_w {
                out[r * out_w + c] = self.cell(c, r);
            }
        }
        Self {
            height: out_h,
            width: out_w,
            cells: out,
        }
    }

    /// Anti-diagonal reflection (`rot270` followed by `flip_h`).
    #[must_use]
    pub fn anti_transpose(&self) -> Self {
        self.rot270().flip_h()
    }

    /// Replace every cell equal to `src` with `dst`.
    #[must_use]
    pub fn recolor(&self, src: u8, dst: u8) -> Self {
        let cells = self
            .cells
            .iter()
            .map(|&v| if v == src { dst } else { v })
            .collect();
        Self {
            height: self.height,
            width: self.width,
            cells,
        }
    }

    /// Keep cells equal to `keep`, zeroing all other cells.
    #[must_use]
    pub fn mask_color(&self, keep: u8) -> Self {
        let cells = self
            .cells
            .iter()
            .map(|&v| if v == keep { v } else { 0 })
            .collect();
        Self {
            height: self.height,
            width: self.width,
            cells,
        }
    }

    /// Count distinct color values present in the grid.
    #[must_use]
    pub fn distinct_colors_count(&self) -> usize {
        let mut seen = [false; 256];
        let mut count = 0usize;
        for &c in &self.cells {
            let idx = usize::from(c);
            if !seen[idx] {
                seen[idx] = true;
                count += 1;
            }
        }
        count
    }

    /// Count nonzero cells in the grid.
    #[must_use]
    pub fn nonzero_count(&self) -> usize {
        self.cells.iter().filter(|&&c| c != 0).count()
    }
}

/// Exact 8-element dihedral group `D4` of 2D grid isometries (`CompositionalGridSynth.D4Op`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum D4Op {
    Id,
    Rot90,
    Rot180,
    Rot270,
    FlipH,
    FlipV,
    Transpose,
    AntiTranspose,
}

impl D4Op {
    pub const ALL: [Self; 8] = [
        Self::Id,
        Self::Rot90,
        Self::Rot180,
        Self::Rot270,
        Self::FlipH,
        Self::FlipV,
        Self::Transpose,
        Self::AntiTranspose,
    ];

    /// Apply this dihedral isometry to `grid`.
    #[must_use]
    pub fn apply(self, grid: &Grid) -> Grid {
        match self {
            Self::Id => grid.clone(),
            Self::Rot90 => grid.rot90(),
            Self::Rot180 => grid.rot180(),
            Self::Rot270 => grid.rot270(),
            Self::FlipH => grid.flip_h(),
            Self::FlipV => grid.flip_v(),
            Self::Transpose => grid.transpose(),
            Self::AntiTranspose => grid.anti_transpose(),
        }
    }

    /// Bijective semi-direct product encoding `(swap, neg_r, neg_c)` mirroring `CompositionalGridSynth.D4Op.toCode`.
    #[must_use]
    pub const fn to_code(self) -> (bool, bool, bool) {
        match self {
            Self::Id => (false, false, false),
            Self::FlipH => (false, false, true),
            Self::FlipV => (false, true, false),
            Self::Rot180 => (false, true, true),
            Self::Transpose => (true, false, false),
            Self::Rot270 => (true, false, true),
            Self::Rot90 => (true, true, false),
            Self::AntiTranspose => (true, true, true),
        }
    }

    /// Inverse of [`D4Op::to_code`] mirroring `CompositionalGridSynth.D4Op.ofCode`.
    #[must_use]
    pub const fn of_code(swap: bool, neg_r: bool, neg_c: bool) -> Self {
        match (swap, neg_r, neg_c) {
            (false, false, false) => Self::Id,
            (false, false, true) => Self::FlipH,
            (false, true, false) => Self::FlipV,
            (false, true, true) => Self::Rot180,
            (true, false, false) => Self::Transpose,
            (true, false, true) => Self::Rot270,
            (true, true, false) => Self::Rot90,
            (true, true, true) => Self::AntiTranspose,
        }
    }

    /// Sequential composition `self` followed by `second` mirroring `CompositionalGridSynth.D4Op.seq`:
    /// `(self.then(second)).apply(g) == second.apply(&self.apply(g))`.
    #[must_use]
    pub const fn then(self, second: Self) -> Self {
        let (s1, nr1, nc1) = self.to_code();
        let (s2, nr2, nc2) = second.to_code();
        let swap = s1 ^ s2;
        let neg_r = if s1 { nr1 ^ nc2 } else { nr1 ^ nr2 };
        let neg_c = if s1 { nc1 ^ nr2 } else { nc1 ^ nc2 };
        Self::of_code(swap, neg_r, neg_c)
    }

    /// Exact group inverse in `D4`.
    #[must_use]
    pub const fn inverse(self) -> Self {
        match self {
            Self::Rot90 => Self::Rot270,
            Self::Rot270 => Self::Rot90,
            other => other,
        }
    }

    /// Minimum DSL primitive token cost (`0` for `Id`, `1` for direct primitives, `2` for `AntiTranspose`).
    #[must_use]
    pub const fn mdl_cost(self) -> usize {
        match self {
            Self::Id => 0,
            Self::AntiTranspose => 2,
            _ => 1,
        }
    }
}

/// Pointwise color transformation primitive (`CompositionalGridSynth.ColorOp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ColorOp {
    Recolor { src: u8, dst: u8 },
    MaskColor { keep: u8 },
}

impl ColorOp {
    #[must_use]
    pub fn apply(self, grid: &Grid) -> Grid {
        match self {
            Self::Recolor { src, dst } => grid.recolor(src, dst),
            Self::MaskColor { keep } => grid.mask_color(keep),
        }
    }
}

/// Single step in an unpruned compositional 2D grid program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GridStep {
    Spatial(D4Op),
    Color(ColorOp),
}

impl GridStep {
    #[must_use]
    pub const fn mdl_cost(self) -> usize {
        match self {
            Self::Spatial(d) => d.mdl_cost(),
            Self::Color(_) => 1,
        }
    }
}

/// Canonical normal-form grid program: a single `D4Op` spatial isometry followed by a
/// reduced chain of pointwise `ColorOp` primitives (`CompositionalGridSynth.canonicalize`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CanonicalGridProg {
    pub spatial: D4Op,
    pub colors: Vec<ColorOp>,
}

impl CanonicalGridProg {
    #[must_use]
    pub fn eval(&self, input: &Grid) -> Grid {
        let mut cur = self.spatial.apply(input);
        for &op in &self.colors {
            cur = op.apply(&cur);
        }
        cur
    }

    #[must_use]
    pub fn mdl_cost(&self) -> usize {
        self.spatial.mdl_cost() + self.colors.len()
    }
}

fn insert_color_op(rest: Vec<ColorOp>, op: ColorOp) -> Vec<ColorOp> {
    match (rest.first().copied(), op) {
        (None, ColorOp::Recolor { src, dst }) => {
            if src == dst {
                Vec::new()
            } else {
                vec![op]
            }
        }
        (None, ColorOp::MaskColor { .. }) => vec![op],
        (Some(head), ColorOp::Recolor { src, dst }) => {
            if src == dst {
                return rest;
            }
            match head {
                ColorOp::Recolor { src: src2, .. } if src == src2 => {
                    insert_color_op(rest[1..].to_vec(), op)
                }
                _ => {
                    let mut out = Vec::with_capacity(rest.len() + 1);
                    out.push(op);
                    out.extend_from_slice(&rest);
                    out
                }
            }
        }
        (Some(head), ColorOp::MaskColor { keep: c1 }) => match head {
            ColorOp::MaskColor { keep: c2 } => {
                if c1 == c2 {
                    rest
                } else {
                    insert_color_op(rest[1..].to_vec(), ColorOp::MaskColor { keep: 0 })
                }
            }
            ColorOp::Recolor { src, .. } if src != c1 && src != 0 => {
                insert_color_op(rest[1..].to_vec(), op)
            }
            _ => {
                let mut out = Vec::with_capacity(rest.len() + 1);
                out.push(op);
                out.extend_from_slice(&rest);
                out
            }
        },
    }
}

fn reduce_color_ops(ops: &[ColorOp]) -> Vec<ColorOp> {
    let mut acc = Vec::new();
    for &op in ops.iter().rev() {
        acc = insert_color_op(acc, op);
    }
    acc
}

/// Evaluate a raw sequence of [`GridStep`] operations left-to-right.
#[must_use]
pub fn eval_grid_steps(steps: &[GridStep], input: &Grid) -> Grid {
    let mut cur = input.clone();
    for &step in steps {
        cur = match step {
            GridStep::Spatial(d) => d.apply(&cur),
            GridStep::Color(c) => c.apply(&cur),
        };
    }
    cur
}

/// Total unpruned MDL token cost of a [`GridStep`] sequence.
#[must_use]
pub fn raw_mdl_cost(steps: &[GridStep]) -> usize {
    steps.iter().map(|s| s.mdl_cost()).sum()
}

/// Algebraically canonicalize a [`GridStep`] sequence by commuting all `D4` spatial
/// symmetries ahead of pointwise color maps and reducing redundant color chains
/// (`CompositionalGridSynth.canonicalize`).
#[must_use]
pub fn canonicalize_grid_prog(steps: &[GridStep]) -> CanonicalGridProg {
    let mut spatial = D4Op::Id;
    let mut raw_colors = Vec::new();
    for &step in steps {
        match step {
            GridStep::Spatial(d) => spatial = spatial.then(d),
            GridStep::Color(c) => raw_colors.push(c),
        }
    }
    CanonicalGridProg {
        spatial,
        colors: reduce_color_ops(&raw_colors),
    }
}

/// Sound shape-reachability invariant (`CompositionalGridSynth.shapeCompatible`):
/// `D4` isometries and pointwise color maps preserve `(H, W)` or swap `(W, H)`.
#[must_use]
pub const fn shape_compatible(input: &Grid, target: &Grid) -> bool {
    (input.height == target.height && input.width == target.width)
        || (input.height == target.width && input.width == target.height)
}

/// Sound palette-cardinality reachability invariant (`CompositionalGridSynth.paletteBound`):
/// `D4` isometries preserve distinct color count, `recolor` never increases it, and
/// `mask_color` adds at most background `0` (`distinct(out) <= distinct(in) + 1`).
#[must_use]
pub fn palette_bound(input: &Grid, target: &Grid) -> bool {
    target.distinct_colors_count() <= input.distinct_colors_count() + 1
}

/// Compute a deterministic 32-byte SHA-256 observational-equivalence signature of a
/// canonicalized program evaluated across `demo_inputs` (`CompositionalGridSynth.ObsEquivOn`).
#[must_use]
pub fn observational_signature(prog: &CanonicalGridProg, demo_inputs: &[Grid]) -> [u8; 32] {
    let mut buf = Vec::new();
    let count = demo_inputs.len() as u64;
    buf.extend_from_slice(&count.to_le_bytes());
    for g in demo_inputs {
        let out = prog.eval(g);
        buf.extend_from_slice(&(out.height as u64).to_le_bytes());
        buf.extend_from_slice(&(out.width as u64).to_le_bytes());
        buf.extend_from_slice(&out.cells);
    }
    sha256_bytes(&buf)
}

/// Summary of algebraic `D4` canonicalization and observational-equivalence pruning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SynthPruneReport {
    pub total_candidates: usize,
    pub demos_reachable: bool,
    pub algebraically_unique: usize,
    pub observationally_unique: usize,
    pub retained: Vec<CanonicalGridProg>,
}

/// Prune a candidate pool of [`GridStep`] programs over `(input, target)` demonstrations
/// using reachability checks (`shape_compatible`, `palette_bound`), algebraic normal-form
/// deduplication, and minimum-MDL observational-equivalence deduplication.
#[must_use]
pub fn prune_grid_candidates(
    candidates: &[Vec<GridStep>],
    demos: &[(Grid, Grid)],
) -> SynthPruneReport {
    for (inp, tgt) in demos {
        if !shape_compatible(inp, tgt) || !palette_bound(inp, tgt) {
            return SynthPruneReport {
                total_candidates: candidates.len(),
                demos_reachable: false,
                algebraically_unique: 0,
                observationally_unique: 0,
                retained: Vec::new(),
            };
        }
    }

    let demo_inputs: Vec<Grid> = demos.iter().map(|(inp, _)| inp.clone()).collect();
    let mut canonical_pool: Vec<CanonicalGridProg> = Vec::new();
    for steps in candidates {
        let canon = canonicalize_grid_prog(steps);
        if !canonical_pool.contains(&canon) {
            canonical_pool.push(canon);
        }
    }
    let algebraically_unique = canonical_pool.len();

    let mut sig_table: Vec<([u8; 32], CanonicalGridProg)> = Vec::new();
    for canon in canonical_pool {
        let sig = observational_signature(&canon, &demo_inputs);
        if let Some((_, existing)) = sig_table.iter_mut().find(|(s, _)| *s == sig) {
            if canon.mdl_cost() < existing.mdl_cost() {
                *existing = canon;
            }
        } else {
            sig_table.push((sig, canon));
        }
    }

    let retained: Vec<CanonicalGridProg> = sig_table.into_iter().map(|(_, p)| p).collect();
    SynthPruneReport {
        total_candidates: candidates.len(),
        demos_reachable: true,
        algebraically_unique,
        observationally_unique: retained.len(),
        retained,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn d4_group_multiplication_matches_grid_actions_exhaustively() {
        let sample = Grid::new(2, 3, vec![1, 2, 3, 4, 5, 0]).expect("2x3 grid");
        for &a in &D4Op::ALL {
            assert_eq!(a.then(a.inverse()).apply(&sample), sample);
            assert_eq!(a.inverse().then(a).apply(&sample), sample);
            for &b in &D4Op::ALL {
                let lhs = a.then(b).apply(&sample);
                let rhs = b.apply(&a.apply(&sample));
                assert_eq!(lhs, rhs, "D4 mismatch for {a:?} then {b:?}");
            }
        }
    }

    #[test]
    fn canonicalize_preserves_semantics_reduces_mdl_and_is_idempotent() {
        let g = Grid::new(2, 3, vec![1, 2, 2, 3, 0, 1]).expect("2x3 grid");
        let prog = vec![
            GridStep::Spatial(D4Op::Rot90),
            GridStep::Color(ColorOp::Recolor { src: 4, dst: 4 }),
            GridStep::Spatial(D4Op::Rot90),
            GridStep::Color(ColorOp::Recolor { src: 2, dst: 7 }),
            GridStep::Spatial(D4Op::Rot90),
            GridStep::Color(ColorOp::Recolor { src: 2, dst: 5 }),
            GridStep::Spatial(D4Op::Rot90),
            GridStep::Color(ColorOp::MaskColor { keep: 5 }),
            GridStep::Color(ColorOp::MaskColor { keep: 5 }),
        ];

        let canon = canonicalize_grid_prog(&prog);
        assert_eq!(canon.eval(&g), eval_grid_steps(&prog, &g));
        assert!(canon.mdl_cost() < raw_mdl_cost(&prog));
        assert_eq!(canon.spatial, D4Op::Id);
        assert_eq!(canon.colors.len(), 2);

        // Idempotence: re-canonicalizing canonical steps yields identical normal form
        let mut re_steps = vec![GridStep::Spatial(canon.spatial)];
        for &c in &canon.colors {
            re_steps.push(GridStep::Color(c));
        }
        assert_eq!(canonicalize_grid_prog(&re_steps), canon);
    }

    #[test]
    fn observational_pruning_retains_min_mdl_and_rejects_unreachable_demos() {
        let inp = Grid::new(2, 2, vec![1, 1, 2, 2]).expect("2x2");
        let tgt = inp.flip_v();
        let candidates = vec![
            vec![
                GridStep::Spatial(D4Op::Rot180),
                GridStep::Spatial(D4Op::FlipH),
            ],
            vec![GridStep::Spatial(D4Op::FlipV)],
            // On a horizontally symmetric input [1,1; 2,2], Rot180 is observationally equal to FlipV
            vec![GridStep::Spatial(D4Op::Rot180)],
            vec![
                GridStep::Spatial(D4Op::FlipV),
                GridStep::Color(ColorOp::Recolor { src: 9, dst: 3 }),
            ],
        ];
        let rep = prune_grid_candidates(&candidates, &[(inp.clone(), tgt)]);
        assert!(rep.demos_reachable);
        assert_eq!(rep.algebraically_unique, 3);
        assert_eq!(rep.observationally_unique, 1);
        assert_eq!(rep.retained[0].mdl_cost(), 1);

        let bad_tgt = Grid::new(1, 3, vec![1, 2, 3]).expect("1x3");
        let bad_rep = prune_grid_candidates(&candidates, &[(inp, bad_tgt)]);
        assert!(!bad_rep.demos_reachable);
        assert!(bad_rep.retained.is_empty());
    }
}

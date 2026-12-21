// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Rectangular 2D color grid and exact 8-element dihedral group `D4` spatial symmetries.

/// Rectangular 2D color grid backed by row-major `u8` cells.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Grid {
    pub(crate) height: usize,
    pub(crate) width: usize,
    pub(crate) cells: Vec<u8>,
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

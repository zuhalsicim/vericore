// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! 64-bit SWAR row-pair evaluators and circular 1-bit shifts for 2D Margolus block automata.

use crate::hpp::MargolusRule;

const EVEN_BITS: u64 = 0x5555_5555_5555_5555;

#[inline]
pub(crate) fn eval_swar_row_pair(
    rule: MargolusRule,
    odd_partition: bool,
    inverse: bool,
    top_row: &mut [u64],
    bot_row: &mut [u64],
    tail_mask: u64,
) {
    let last_idx = top_row.len() - 1;
    let use_ccw = odd_partition ^ inverse;
    for (idx, (top, bot)) in top_row.iter_mut().zip(bot_row.iter_mut()).enumerate() {
        let top_left = *top & EVEN_BITS;
        let top_right = (*top >> 1) & EVEN_BITS;
        let bot_left = *bot & EVEN_BITS;
        let bot_right = (*bot >> 1) & EVEN_BITS;

        let (next_top_left, next_top_right, next_bot_left, next_bot_right) = match rule {
            MargolusRule::HppGas => {
                let collision = !(top_left ^ bot_right)
                    & !(top_right ^ bot_left)
                    & (top_left ^ top_right)
                    & EVEN_BITS;
                let free = !collision & EVEN_BITS;
                if use_ccw {
                    (
                        (top_right & free) | (top_left & collision),
                        (bot_right & free) | (top_right & collision),
                        (top_left & free) | (bot_left & collision),
                        (bot_left & free) | (bot_right & collision),
                    )
                } else {
                    (
                        (bot_left & free) | (top_left & collision),
                        (top_left & free) | (top_right & collision),
                        (bot_right & free) | (bot_left & collision),
                        (top_right & free) | (bot_right & collision),
                    )
                }
            }
            MargolusRule::Critters => {
                let xor_all = top_left ^ top_right ^ bot_left ^ bot_right;
                let all_zero = !(top_left | top_right | bot_left | bot_right) & EVEN_BITS;
                let all_one = top_left & top_right & bot_left & bot_right;
                let at_least_two = (top_left & top_right)
                    | (bot_left & bot_right)
                    | ((top_left | top_right) & (bot_left | bot_right));
                let is_two = (!xor_all & EVEN_BITS) & !all_zero & !all_one;
                let is_three = xor_all & at_least_two;
                let is_one = xor_all & !at_least_two;

                let rot_mask = if inverse { is_one } else { is_three };
                let comp_mask = if inverse {
                    all_zero | all_one | is_three
                } else {
                    all_zero | all_one | is_one
                };

                let inv_top_left = !top_left & EVEN_BITS;
                let inv_top_right = !top_right & EVEN_BITS;
                let inv_bot_left = !bot_left & EVEN_BITS;
                let inv_bot_right = !bot_right & EVEN_BITS;

                (
                    (top_left & is_two) | (inv_top_left & comp_mask) | (inv_bot_right & rot_mask),
                    (top_right & is_two) | (inv_top_right & comp_mask) | (inv_bot_left & rot_mask),
                    (bot_left & is_two) | (inv_bot_left & comp_mask) | (inv_top_right & rot_mask),
                    (bot_right & is_two) | (inv_bot_right & comp_mask) | (inv_top_left & rot_mask),
                )
            }
        };

        let mut new_top = next_top_left | (next_top_right << 1);
        let mut new_bot = next_bot_left | (next_bot_right << 1);
        if idx == last_idx {
            new_top &= tail_mask;
            new_bot &= tail_mask;
        }
        *top = new_top;
        *bot = new_bot;
    }
}

#[inline]
pub(crate) fn shift_row_right_circular_1(row: &mut [u64], width: usize, tail_mask: u64) {
    let rem = width % 64;
    let top_bit = if rem == 0 { 63 } else { rem - 1 };
    let last = row.len() - 1;
    let wrap_bit = row[0] & 1;

    for idx in 0..last {
        row[idx] = (row[idx] >> 1) | ((row[idx + 1] & 1) << 63);
    }
    row[last] = ((row[last] >> 1) | (wrap_bit << top_bit)) & tail_mask;
}

#[inline]
pub(crate) fn shift_row_left_circular_1(row: &mut [u64], width: usize, tail_mask: u64) {
    let rem = width % 64;
    let top_bit = if rem == 0 { 63 } else { rem - 1 };
    let last = row.len() - 1;
    let wrap_bit = (row[last] >> top_bit) & 1;

    for idx in (1..=last).rev() {
        row[idx] = (row[idx] << 1) | (row[idx - 1] >> 63);
    }
    row[0] = (row[0] << 1) | wrap_bit;
    row[last] &= tail_mask;
}

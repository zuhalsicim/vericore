// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

/*
 * examples/c11_ffi_smoke.c
 *
 * Pure ISO C11 smoke test linking against `include/vericore.h` and the compiled
 * zero-unsafe `vericore_wasm` shared library (`.so`, `.dylib`, `.dll`).
 */

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "vericore.h"

int main(void) {
    /* 1. Scalar pointer-free C11 fast-path checks */
    assert(vericore_ffi_ct_is_all_zero_u64(0ULL) == 1U);
    assert(vericore_ffi_ct_is_all_zero_u64(1ULL << 63) == 0U);
    assert(vericore_ffi_barrett_reduce((int16_t)32000) == (int16_t)-1290);
    assert(vericore_ffi_mmio_contains_access(0x1000ULL, 256ULL, 0U, UINT64_MAX - 3ULL, 8U, 0U) == 0U);
    assert(vericore_ffi_mmio_contains_access(0x1000ULL, 256ULL, 1U, 0x1010ULL, 8U, 1U) == 1U);
    assert(vericore_ffi_sql_not_in_rewrite_sound(0U, 1U) == 0U);
    assert(vericore_ffi_sql_not_in_rewrite_sound(1U, 1U) == 1U);
    assert(vericore_ffi_whitney_no_jamming_i64(1, 5, 30, 5, 8, 1, 12, 1) == 0);
    assert(vericore_ffi_whitney_no_jamming_i64(1, 5, 30, 5, 8, 1, 15, 1) == 1);

    /* 2. Pointer-free byte-buffer JSON RPC check */
    const char *cmd = "ldlt\n0\n1, 1; 1, 999999/1000000";
    vericore_ffi_reset_input();
    for (size_t i = 0; cmd[i] != '\0'; ++i) {
        vericore_ffi_push_input_byte((uint8_t)cmd[i]);
    }

    const uint32_t out_len = vericore_ffi_invoke();
    assert(out_len > 0U && out_len < 4096U);

    char response[4096];
    for (uint32_t i = 0; i < out_len; ++i) {
        response[i] = (char)vericore_ffi_read_output_byte(i);
    }
    response[out_len] = '\0';

    assert(strstr(response, "\"ok\":true") != NULL);
    assert(strstr(response, "\"isPsd\":false") != NULL);
    assert(strstr(response, "-1/1000000") != NULL);

    printf("[c11_ffi_smoke] PASS (%s): %s\n", VERICORE_VERSION_STRING, response);
    return 0;
}

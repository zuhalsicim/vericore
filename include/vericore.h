/*
 * include/vericore.h
 *
 * Memory-safe, pointer-free C11 and C++20 FFI header for VeriCore v1.1.0.
 *
 * Protocol:
 *   All VeriCore Rust crates enforce `#![forbid(unsafe_code)]` with zero external
 *   dependencies. Rather than crossing raw C pointers across the FFI boundary,
 *   `vericore-wasm` (`cdylib` + `rlib`) exposes an integer-only byte-stream JSON RPC
 *   protocol plus scalar fast-path guards:
 *
 *   1. Call `vericore_ffi_reset_input()`.
 *   2. Push a UTF-8 newline-delimited command (`"command\narg1\narg2..."`) one byte at a
 *      time via `vericore_ffi_push_input_byte(byte)`.
 *      Supported commands: `self_test`, `crypto`, `gpu_alloc`, `virtio`, `prob`,
 *      `storage`, `sql`, `automata`, `circuit`, `ifc`, `cps`, `pipeline`.
 *   3. Call `vericore_ffi_invoke()`, which executes the verified Rust engine and returns
 *      the UTF-8 JSON response length in bytes (`uint32_t`).
 *   4. Read each UTF-8 output byte `0 .. len - 1` via `vericore_ffi_read_output_byte(idx)`.
 *
 * Note on symbol exports under `#![forbid(unsafe_code)]`:
 *   WebAssembly builds (`scripts/build_web.py`) normalize Rust v0 mangled exports directly
 *   into the exact C symbol names declared below. Native embedders linking `vericore_wasm`
 *   (`.dll`, `.so`, `.dylib`, or static `rlib`) can bind these symbols through a linker
 *   export map / `.def` alias table or call `vericore_wasm::invoke_command` directly.
 */

#ifndef VERICORE_H
#define VERICORE_H

#include <stddef.h>
#include <stdint.h>

#define VERICORE_VERSION_MAJOR 1
#define VERICORE_VERSION_MINOR 1
#define VERICORE_VERSION_PATCH 0
#define VERICORE_VERSION_STRING "1.1.0"

#ifdef __cplusplus
extern "C" {
#endif

/* Primary C ABI byte-buffer JSON RPC entrypoints */
void vericore_ffi_reset_input(void);
void vericore_ffi_push_input_byte(uint8_t byte);
uint32_t vericore_ffi_invoke(void);
uint8_t vericore_ffi_read_output_byte(uint32_t idx);

/* WebAssembly-compatible byte-buffer aliases */
void vericore_wasm_reset_input(void);
void vericore_wasm_push_input_byte(uint8_t byte);
uint32_t vericore_wasm_invoke(void);
uint8_t vericore_wasm_read_output_byte(uint32_t idx);

/* Scalar pointer-free fast-path verification entrypoints */
uint8_t vericore_ffi_ct_is_all_zero_u64(uint64_t val);
int16_t vericore_ffi_barrett_reduce(int16_t x);
uint8_t vericore_ffi_mmio_contains_access(
    uint64_t base_offset,
    uint64_t size,
    uint8_t writable,
    uint64_t offset,
    uint32_t access_len,
    uint8_t is_write
);
uint8_t vericore_ffi_sql_not_in_rewrite_sound(
    uint8_t subquery_not_null,
    uint8_t same_int_affinity
);
int32_t vericore_ffi_whitney_no_jamming_i64(
    int64_t mu_num,
    int64_t mu_den,
    int64_t f1,
    int64_t f2,
    int64_t m_over_r_num,
    int64_t m_over_r_den,
    int64_t fz_num,
    int64_t fz_den
);

#ifdef __cplusplus
} /* extern "C" */
#endif

#if defined(__cplusplus) && (__cplusplus >= 202002L)
#include <string>
#include <string_view>

namespace vericore {

/*
 * Execute a newline-delimited VeriCore UTF-8 command payload through the pointer-free
 * byte-buffer FFI and return the resulting UTF-8 JSON response string.
 */
[[nodiscard]] inline std::string invoke(std::string_view cmd) {
    vericore_ffi_reset_input();
    for (unsigned char ch : cmd) {
        vericore_ffi_push_input_byte(static_cast<uint8_t>(ch));
    }
    const uint32_t out_len = vericore_ffi_invoke();
    std::string json_out;
    json_out.resize(static_cast<size_t>(out_len));
    for (uint32_t i = 0; i < out_len; ++i) {
        json_out[static_cast<size_t>(i)] =
            static_cast<char>(vericore_ffi_read_output_byte(i));
    }
    return json_out;
}

} /* namespace vericore */
#endif /* C++20 */

#endif /* VERICORE_H */

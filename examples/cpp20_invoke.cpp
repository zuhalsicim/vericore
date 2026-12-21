// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

/*
 * examples/cpp20_invoke.cpp
 *
 * Pure ISO C++20 example calling `vericore::invoke` and scalar fast-path guards
 * declared in `include/vericore.h`.
 */

#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>

#include "vericore.h"

int main() {
    assert(vericore_ffi_mmio_contains_access(0x1000, 256, 0, UINT64_MAX - 3, 8, 0) == 0);
    assert(vericore_ffi_barrett_reduce(32000) == -1290);

    const std::string cps_json = vericore::invoke(
        "cps\n4, 2, -2; 2, 5, 1; -2, 1, 6\n1/5, 10, 5, 2, 8"
    );
    assert(cps_json.find("\"ok\":true") != std::string::npos);
    assert(cps_json.find("\"psdCertified\":true") != std::string::npos);
    assert(cps_json.find("\"whitneyNoJamming\":true") != std::string::npos);

    const std::string pipe_json = vericore::invoke("pipeline");
    assert(pipe_json.find("\"ok\":true") != std::string::npos);
    assert(pipe_json.find("\"allPassed\":true") != std::string::npos);

    std::cout << "[cpp20_invoke] PASS (" << VERICORE_VERSION_STRING << "): " << cps_json << '\n';
    return 0;
}

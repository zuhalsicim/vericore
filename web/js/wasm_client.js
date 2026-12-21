// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8");

export function resolveExport(exportsObj, targetName) {
  if (typeof exportsObj[targetName] === "function") {
    return exportsObj[targetName];
  }
  const suffix = `${targetName.length}${targetName}`;
  const key = Object.keys(exportsObj).find(
    (k) => k.endsWith(suffix) && typeof exportsObj[k] === "function"
  );
  return key ? exportsObj[key] : null;
}

export async function loadWasmKernel(wasmUrl = "./vericore_wasm.wasm") {
  const response = await fetch(wasmUrl);
  if (!response.ok) {
    throw new Error(`HTTP ${response.status} fetching vericore_wasm.wasm`);
  }
  const buffer = await response.arrayBuffer();
  const sizeKb = (buffer.byteLength / 1024).toFixed(1);
  const instantiated = await WebAssembly.instantiate(buffer, {});
  const exp = instantiated.instance.exports;

  const resetInput = resolveExport(exp, "vericore_wasm_reset_input");
  const pushInputByte = resolveExport(exp, "vericore_wasm_push_input_byte");
  const invoke = resolveExport(exp, "vericore_wasm_invoke");
  const readOutputByte = resolveExport(exp, "vericore_wasm_read_output_byte");

  if (!resetInput || !pushInputByte || !invoke || !readOutputByte) {
    throw new Error("Missing required vericore_wasm FFI exports.");
  }

  function invokeProtocol(payload) {
    const inputBytes = encoder.encode(payload);
    const t0 = performance.now();
    resetInput();
    for (let i = 0; i < inputBytes.length; i += 1) {
      pushInputByte(inputBytes[i]);
    }
    const outLen = invoke() >>> 0;
    const outBytes = new Uint8Array(outLen);
    for (let i = 0; i < outLen; i += 1) {
      outBytes[i] = readOutputByte(i);
    }
    const elapsedMs = performance.now() - t0;
    const jsonText = decoder.decode(outBytes);
    const parsed = JSON.parse(jsonText);
    return { parsed, jsonText, elapsedMs };
  }

  return {
    resetInput,
    pushInputByte,
    invoke,
    readOutputByte,
    sizeKb,
    invokeProtocol
  };
}

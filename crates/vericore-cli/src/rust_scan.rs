// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Comment/literal/lifetime-aware Rust lexical scanner (`VC001`: zero `unsafe` tokens)
//! and deterministic per-crate SHA-256 Merkle digest builder.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use vericore_automata::sha256_hex;

use crate::certify::{collect_files_with_ext, normalize_lf_bytes, to_posix_rel_path};

/// Scanned Rust source file digest and token audit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RustFileDigest {
    pub crate_name: String,
    pub rel_path: String,
    pub sha256: String,
    pub forbidden_token_count: usize,
}

/// Per-crate SHA-256 Merkle summary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrateDigest {
    pub crate_name: String,
    pub file_count: usize,
    pub forbidden_token_count: usize,
    pub merkle_sha256: String,
}

/// Aggregate Rust `crates/` directory scan summary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CratesScanReport {
    pub crates_dir_present: bool,
    pub files: Vec<RustFileDigest>,
    pub crates: Vec<CrateDigest>,
    pub total_forbidden_tokens: usize,
    pub merkle_sha256: String,
}

/// Lexically scan Rust source text (skipping line comments, nested block comments, raw/normal
/// string literals, and char literals while preserving lifetimes) to count exact occurrences
/// of the forbidden low-level keyword (`u-n-s-a-f-e`).
#[must_use]
pub fn count_forbidden_rust_tokens(src: &str) -> usize {
    const FORBIDDEN_KW: &[u8] = b"unsafe";
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut count = 0usize;

    while i < bytes.len() {
        // Line comment
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment
        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let mut depth = 1usize;
            i += 2;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: r#"..."# or br#"..."#
        if bytes[i] == b'r' || (bytes[i] == b'b' && bytes.get(i + 1) == Some(&b'r')) {
            let start_hashes = if bytes[i] == b'b' { i + 2 } else { i + 1 };
            let mut hashes = 0usize;
            while bytes.get(start_hashes + hashes) == Some(&b'#') {
                hashes += 1;
            }
            if bytes.get(start_hashes + hashes) == Some(&b'"') {
                i = start_hashes + hashes + 1;
                'raw_scan: while i < bytes.len() {
                    if bytes[i] == b'"' {
                        let mut matched = 0usize;
                        while matched < hashes && bytes.get(i + 1 + matched) == Some(&b'#') {
                            matched += 1;
                        }
                        if matched == hashes {
                            i += 1 + hashes;
                            break 'raw_scan;
                        }
                    }
                    i += 1;
                }
                continue;
            }
        }
        // Standard or byte string literal
        if bytes[i] == b'"' || (bytes[i] == b'b' && bytes.get(i + 1) == Some(&b'"')) {
            i += if bytes[i] == b'b' { 2 } else { 1 };
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Char literal vs lifetime ('a vs 'x' or '\n')
        if bytes[i] == b'\'' {
            if bytes.get(i + 1) == Some(&b'\\') {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\'' && bytes[i] != b'\n' {
                    i += 1;
                }
                if i < bytes.len() {
                    i += 1;
                }
                continue;
            }
            if let Some(rest) = src.get(i + 1..) {
                let mut chars = rest.chars();
                if let Some(ch) = chars.next() {
                    if chars.next() == Some('\'') {
                        i += 1 + ch.len_utf8() + 1;
                        continue;
                    }
                }
            }
            i += 1;
            continue;
        }

        // Identifier / keyword token
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if &bytes[start..i] == FORBIDDEN_KW {
                count += 1;
            }
            continue;
        }

        i += 1;
    }

    count
}

/// Scan `crates/` for `.rs` files, computing per-file, per-crate, and aggregate SHA-256
/// Merkle digests and verifying zero forbidden Rust tokens.
#[must_use]
pub fn scan_crates_dir(crates_dir: &Path) -> CratesScanReport {
    if !crates_dir.is_dir() {
        return CratesScanReport {
            crates_dir_present: false,
            files: Vec::new(),
            crates: Vec::new(),
            total_forbidden_tokens: 0,
            merkle_sha256: sha256_hex(b""),
        };
    }

    let Ok(entries) = fs::read_dir(crates_dir) else {
        return CratesScanReport {
            crates_dir_present: false,
            files: Vec::new(),
            crates: Vec::new(),
            total_forbidden_tokens: 0,
            merkle_sha256: sha256_hex(b""),
        };
    };

    let mut crate_dirs: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.is_dir())
        .collect();
    crate_dirs.sort();

    let mut all_files = Vec::new();
    let mut crate_summaries = Vec::new();
    let mut total_forbidden_tokens = 0usize;
    let mut workspace_manifest = String::new();

    for cdir in crate_dirs {
        let crate_name = cdir
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        if crate_name.starts_with('.') || crate_name == "target" {
            continue;
        }

        let mut rs_paths = Vec::new();
        collect_files_with_ext(&cdir, "rs", &["target"], &mut rs_paths);

        let mut crate_files = Vec::with_capacity(rs_paths.len());
        for p in rs_paths {
            let Ok(raw) = fs::read(&p) else {
                continue;
            };
            let norm = normalize_lf_bytes(&raw);
            let sha256 = sha256_hex(&norm);
            let text = String::from_utf8_lossy(&norm);
            let forbidden_token_count = count_forbidden_rust_tokens(&text);
            let rel_path = to_posix_rel_path(crates_dir, &p);
            crate_files.push(RustFileDigest {
                crate_name: crate_name.clone(),
                rel_path,
                sha256,
                forbidden_token_count,
            });
        }

        crate_files.sort_by(|a, b| a.rel_path.cmp(&b.rel_path));
        let mut crate_manifest = String::new();
        let mut crate_forbidden = 0usize;
        for f in &crate_files {
            crate_forbidden += f.forbidden_token_count;
            let _ = writeln!(crate_manifest, "{}:{}", f.rel_path, f.sha256);
            let _ = writeln!(workspace_manifest, "{}:{}", f.rel_path, f.sha256);
        }

        total_forbidden_tokens += crate_forbidden;
        crate_summaries.push(CrateDigest {
            crate_name,
            file_count: crate_files.len(),
            forbidden_token_count: crate_forbidden,
            merkle_sha256: sha256_hex(crate_manifest.as_bytes()),
        });
        all_files.extend(crate_files);
    }

    CratesScanReport {
        crates_dir_present: true,
        files: all_files,
        crates: crate_summaries,
        total_forbidden_tokens,
        merkle_sha256: sha256_hex(workspace_manifest.as_bytes()),
    }
}

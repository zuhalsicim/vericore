// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Comment/literal-stripping Lean 4 and Rust source scanner (`VC001`..`VC004`)
//! and deterministic FIPS 180-4 SHA-256 Merkle certificate builder.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use vericore_automata::sha256_hex;

pub use crate::rust_scan::{
    count_forbidden_rust_tokens, scan_crates_dir, CrateDigest, CratesScanReport, RustFileDigest,
};
use crate::self_test::{run_all_self_tests, SelfTestResult};

/// Scanned Lean 4 file digest and declaration/exploit/axiom audit count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanFileDigest {
    pub rel_path: String,
    pub sha256: String,
    pub theorem_count: usize,
    pub lemma_count: usize,
    pub sorry_count: usize,
    pub exploit_token_count: usize,
    pub axiom_count: usize,
}

/// Aggregate Lean 4 directory scan summary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanScanReport {
    pub lean_dir_present: bool,
    pub files: Vec<LeanFileDigest>,
    pub total_theorems: usize,
    pub total_lemmas: usize,
    pub total_sorry_tokens: usize,
    pub total_exploit_tokens: usize,
    pub total_axiom_tokens: usize,
    pub merkle_sha256: String,
}

/// Complete deterministic Verification Certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerificationCertificate {
    pub lean: LeanScanReport,
    pub rust: CratesScanReport,
    pub self_tests: Vec<SelfTestResult>,
    pub certificate_merkle_sha256: String,
    pub all_passed: bool,
}

pub(crate) fn normalize_lf_bytes(raw: &[u8]) -> Vec<u8> {
    if !raw.contains(&b'\r') {
        return raw.to_vec();
    }
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n') {
            out.push(b'\n');
            i += 2;
        } else {
            out.push(raw[i]);
            i += 1;
        }
    }
    out
}

pub(crate) fn to_posix_rel_path(base: &Path, full: &Path) -> String {
    let rel = full.strip_prefix(base).unwrap_or(full);
    let mut parts = Vec::new();
    for comp in rel.components() {
        parts.push(comp.as_os_str().to_string_lossy().into_owned());
    }
    parts.join("/")
}

pub(crate) fn collect_files_with_ext(
    dir: &Path,
    ext: &str,
    skip_dirs: &[&str],
    out: &mut Vec<PathBuf>,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            let name = path
                .file_name()
                .map(|n| n.to_string_lossy())
                .unwrap_or_default();
            if skip_dirs.iter().any(|&s| s == name.as_ref()) || name.starts_with('.') {
                continue;
            }
            collect_files_with_ext(&path, ext, skip_dirs, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some(ext) {
            out.push(path);
        }
    }
}

/// Strip Lean 4 line comments (`--`), nested block comments (`/- ... -/`), char literals,
/// and string literals, returning non-comment code text.
fn strip_lean_comments_and_literals(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut stripped = Vec::with_capacity(bytes.len());
    let mut i = 0;
    let mut block_depth = 0usize;

    while i < bytes.len() {
        if block_depth > 0 {
            if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'-') {
                block_depth += 1;
                i += 2;
            } else if bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'/') {
                block_depth -= 1;
                i += 2;
                stripped.push(b' ');
            } else {
                if bytes[i] == b'\n' {
                    stripped.push(b'\n');
                }
                i += 1;
            }
            continue;
        }

        if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'-') {
            block_depth = 1;
            i += 2;
            continue;
        }
        if bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'-') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'"' {
            stripped.push(b' ');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    if bytes[i] == b'\n' {
                        stripped.push(b'\n');
                    }
                    i += 1;
                }
            }
            continue;
        }
        // Single-character literal `'c'` or `'\n'` (preserve prime `'a` on identifiers)
        if bytes[i] == b'\'' {
            let prev_is_ident = i > 0
                && (bytes[i - 1].is_ascii_alphanumeric()
                    || bytes[i - 1] == b'_'
                    || bytes[i - 1] == b'\'');
            if !prev_is_ident {
                if bytes.get(i + 1) == Some(&b'\\') {
                    let mut j = i + 2;
                    while j < bytes.len() && bytes[j] != b'\'' && bytes[j] != b'\n' {
                        j += 1;
                    }
                    if bytes.get(j) == Some(&b'\'') {
                        stripped.push(b' ');
                        i = j + 1;
                        continue;
                    }
                } else if let Some(rest) = src.get(i + 1..) {
                    let mut chars = rest.chars();
                    if let Some(ch) = chars.next() {
                        if ch != '\n' && chars.next() == Some('\'') {
                            stripped.push(b' ');
                            i += 1 + ch.len_utf8() + 1;
                            continue;
                        }
                    }
                }
            }
        }

        stripped.push(bytes[i]);
        i += 1;
    }

    String::from_utf8_lossy(&stripped).into_owned()
}

/// Count `theorem`, `lemma`, `sorry`, and forbidden Lean 4 kernel-bypass exploit tokens
/// (`@[extern`, `@[implemented_by`, `@[csimp`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
/// `native_decide`, `Classical.choice`) outside comments and string literals.
#[must_use]
pub fn count_lean_declarations_and_exploits(src: &str) -> (usize, usize, usize, usize) {
    let text = strip_lean_comments_and_literals(src);
    let mut theorems = 0usize;
    let mut lemmas = 0usize;
    let mut sorries = 0usize;
    let mut exploits = 0usize;

    for token in text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'')) {
        match token {
            "theorem" => theorems += 1,
            "lemma" => lemmas += 1,
            "sorry" => sorries += 1,
            _ => {}
        }
    }

    // Dotted and standalone kernel-bypass identifiers
    for raw_tok in text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'' || c == '.'))
    {
        // Leading `.` denotes an enum constructor such as `.classicalChoice`; only trim trailing `.`
        let tok = raw_tok.trim_end_matches('.');
        match tok {
            "native_decide" | "Lean.ofReduceBool" | "ofReduceBool" | "Lean.trustCompiler"
            | "trustCompiler" | "Classical.choice" => {
                exploits += 1;
            }
            _ => {}
        }
    }

    // Attribute-based kernel bypasses: `@[extern ...]`, `@[implemented_by ...]`, `@[csimp ...]`
    // and `attribute [extern ...]`, `attribute [implemented_by ...]`, `attribute [csimp ...]`.
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let attr_open = if bytes[i] == b'@' {
            let mut j = i + 1;
            while j < bytes.len() && (bytes[j] == b' ' || bytes[j] == b'\t') {
                j += 1;
            }
            if bytes.get(j) == Some(&b'[') {
                Some(j + 1)
            } else {
                None
            }
        } else if bytes[i..].starts_with(b"attribute")
            && (i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_'))
            && !bytes
                .get(i + 9)
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
        {
            let mut j = i + 9;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if bytes.get(j) == Some(&b'[') {
                Some(j + 1)
            } else {
                None
            }
        } else {
            None
        };

        if let Some(start_inner) = attr_open {
            let mut end_inner = start_inner;
            let mut bracket_depth = 1usize;
            while end_inner < bytes.len() && bracket_depth > 0 {
                if bytes[end_inner] == b'[' {
                    bracket_depth += 1;
                } else if bytes[end_inner] == b']' {
                    bracket_depth -= 1;
                    if bracket_depth == 0 {
                        break;
                    }
                } else if bytes[end_inner] == b'\n' && bracket_depth == 1 {
                    // Guard against unclosed `@[extern` test snippets on a single line
                    break;
                }
                end_inner += 1;
            }
            let slice = &text[start_inner..end_inner];
            for attr_tok in slice.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'')) {
                if matches!(attr_tok, "extern" | "implemented_by" | "csimp") {
                    exploits += 1;
                }
            }
            i = end_inner.saturating_add(1);
            continue;
        }
        i += 1;
    }

    (theorems, lemmas, sorries, exploits)
}

/// Count user-declared `axiom` keyword tokens (`VC004`) outside comments and string/char literals.
#[must_use]
pub fn count_lean_user_axioms(src: &str) -> usize {
    let text = strip_lean_comments_and_literals(src);
    text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
        .filter(|&tok| tok == "axiom")
        .count()
}

/// Scan a Lean 4 proof directory for `.lean` files, counting `theorem`/`lemma` declarations,
/// `sorry` placeholders (`VC002`), kernel-bypass exploit tokens (`VC003`), and user-declared
/// `axiom` statements (`VC004`), and computing deterministic per-file and Merkle SHA-256 digests.
#[must_use]
pub fn scan_lean_dir(lean_dir: &Path) -> LeanScanReport {
    if !lean_dir.is_dir() {
        return LeanScanReport {
            lean_dir_present: false,
            files: Vec::new(),
            total_theorems: 0,
            total_lemmas: 0,
            total_sorry_tokens: 0,
            total_exploit_tokens: 0,
            total_axiom_tokens: 0,
            merkle_sha256: sha256_hex(b""),
        };
    }

    let mut paths = Vec::new();
    collect_files_with_ext(lean_dir, "lean", &[".lake", "build"], &mut paths);

    let mut files = Vec::with_capacity(paths.len());
    for p in paths {
        let Ok(raw) = fs::read(&p) else {
            continue;
        };
        let norm = normalize_lf_bytes(&raw);
        let digest = sha256_hex(&norm);
        let text = String::from_utf8_lossy(&norm);
        let (theorem_count, lemma_count, sorry_count, exploit_token_count) =
            count_lean_declarations_and_exploits(&text);
        let axiom_count = count_lean_user_axioms(&text);
        let rel_path = to_posix_rel_path(lean_dir, &p);
        files.push(LeanFileDigest {
            rel_path,
            sha256: digest,
            theorem_count,
            lemma_count,
            sorry_count,
            exploit_token_count,
            axiom_count,
        });
    }

    files.sort_by(|a, b| a.rel_path.cmp(&b.rel_path));

    let mut merkle_manifest = String::new();
    let mut total_theorems = 0usize;
    let mut total_lemmas = 0usize;
    let mut total_sorry_tokens = 0usize;
    let mut total_exploit_tokens = 0usize;
    let mut total_axiom_tokens = 0usize;

    for f in &files {
        total_theorems += f.theorem_count;
        total_lemmas += f.lemma_count;
        total_sorry_tokens += f.sorry_count;
        total_exploit_tokens += f.exploit_token_count;
        total_axiom_tokens += f.axiom_count;
        let _ = writeln!(merkle_manifest, "{}:{}", f.rel_path, f.sha256);
    }

    LeanScanReport {
        lean_dir_present: true,
        files,
        total_theorems,
        total_lemmas,
        total_sorry_tokens,
        total_exploit_tokens,
        total_axiom_tokens,
        merkle_sha256: sha256_hex(merkle_manifest.as_bytes()),
    }
}

pub fn default_workspace_root() -> PathBuf {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .unwrap_or(manifest_dir)
        .to_path_buf()
}

/// Build the full [`VerificationCertificate`] across `lean_dir`, `crates_dir`, and all 10
/// runtime differential self-tests.
#[must_use]
pub fn build_certificate(
    lean_dir: Option<&Path>,
    crates_dir: Option<&Path>,
) -> VerificationCertificate {
    let ws_root = default_workspace_root();

    let resolved_lean = match lean_dir {
        Some(p) => p.to_path_buf(),
        None => {
            let cwd_lean = PathBuf::from("lean");
            if cwd_lean.is_dir() {
                cwd_lean
            } else {
                ws_root.join("lean")
            }
        }
    };

    let resolved_crates = match crates_dir {
        Some(p) => p.to_path_buf(),
        None => {
            let cwd_crates = PathBuf::from("crates");
            if cwd_crates.is_dir() {
                cwd_crates
            } else {
                ws_root.join("crates")
            }
        }
    };

    let lean = scan_lean_dir(&resolved_lean);
    let rust = scan_crates_dir(&resolved_crates);
    let self_tests = run_all_self_tests();

    let all_tests_passed = self_tests.iter().all(|t| t.passed);
    let all_passed = all_tests_passed
        && rust.crates_dir_present
        && rust.total_forbidden_tokens == 0
        && lean.total_sorry_tokens == 0
        && lean.total_exploit_tokens == 0
        && lean.total_axiom_tokens == 0;

    let root_payload = format!(
        "vericore:{}\nlean_merkle:{}\ncrates_merkle:{}\ntheorems:{}\nlemmas:{}\nsorry:{}\nlean_exploits:{}\nlean_axioms:{}\nrust_forbidden:{}\nself_tests_passed:{}\n",
        env!("CARGO_PKG_VERSION"),
        lean.merkle_sha256,
        rust.merkle_sha256,
        lean.total_theorems,
        lean.total_lemmas,
        lean.total_sorry_tokens,
        lean.total_exploit_tokens,
        lean.total_axiom_tokens,
        rust.total_forbidden_tokens,
        all_tests_passed,
    );
    let certificate_merkle_sha256 = sha256_hex(root_payload.as_bytes());

    VerificationCertificate {
        lean,
        rust,
        self_tests,
        certificate_merkle_sha256,
        all_passed,
    }
}

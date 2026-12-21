#!/usr/bin/env python3
# Copyright 2026 Zuhal Karadavut
# SPDX-License-Identifier: Apache-2.0

"""Enforce 2-line Apache-2.0 SPDX headers and pure LF line endings across source files."""

from __future__ import annotations

import argparse
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

EXCLUDED_DIRS = {
    ".git",
    "target",
    ".lake",
    "node_modules",
}

HEADER_LINES: dict[str, tuple[str, str]] = {
    ".rs": (
        "// Copyright 2026 Zuhal Karadavut",
        "// SPDX-License-Identifier: Apache-2.0",
    ),
    ".h": (
        "// Copyright 2026 Zuhal Karadavut",
        "// SPDX-License-Identifier: Apache-2.0",
    ),
    ".c": (
        "// Copyright 2026 Zuhal Karadavut",
        "// SPDX-License-Identifier: Apache-2.0",
    ),
    ".cpp": (
        "// Copyright 2026 Zuhal Karadavut",
        "// SPDX-License-Identifier: Apache-2.0",
    ),
    ".js": (
        "// Copyright 2026 Zuhal Karadavut",
        "// SPDX-License-Identifier: Apache-2.0",
    ),
    ".lean": (
        "-- Copyright 2026 Zuhal Karadavut",
        "-- SPDX-License-Identifier: Apache-2.0",
    ),
    ".py": (
        "# Copyright 2026 Zuhal Karadavut",
        "# SPDX-License-Identifier: Apache-2.0",
    ),
    ".css": (
        "/* Copyright 2026 Zuhal Karadavut */",
        "/* SPDX-License-Identifier: Apache-2.0 */",
    ),
}


def should_skip(rel_parts: tuple[str, ...]) -> bool:
    if any(part in EXCLUDED_DIRS for part in rel_parts):
        return True
    if len(rel_parts) >= 2 and rel_parts[0] == "web" and rel_parts[1] == "dist":
        return True
    return False


def iter_source_files() -> list[pathlib.Path]:
    files: list[pathlib.Path] = []
    for path in sorted(REPO_ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(REPO_ROOT)
        if should_skip(rel.parts):
            continue
        if path.suffix in HEADER_LINES:
            files.append(path)
    return files


def has_valid_header(text: str, ext: str) -> bool:
    line1, line2 = HEADER_LINES[ext]
    lines = text.split("\n")
    if ext == ".py" and lines and lines[0].startswith("#!"):
        return len(lines) >= 3 and lines[1] == line1 and lines[2] == line2
    return len(lines) >= 2 and lines[0] == line1 and lines[1] == line2


def apply_header_and_lf(raw: bytes, ext: str) -> bytes:
    text = raw.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    line1, line2 = HEADER_LINES[ext]

    # Normalize multi-line CSS SPDX comment block if present
    if ext == ".css" and text.startswith("/*\n * Copyright 2026 Zuhal Karadavut\n * SPDX-License-Identifier: Apache-2.0\n */\n"):
        rest = text.split("*/\n", 1)[1].lstrip("\n")
        text = f"{line1}\n{line2}\n\n{rest}"

    if has_valid_header(text, ext):
        return text.encode("utf-8")

    if ext == ".py" and text.startswith("#!"):
        first_nl = text.find("\n")
        if first_nl == -1:
            shebang, body = text, ""
        else:
            shebang, body = text[:first_nl], text[first_nl + 1 :].lstrip("\n")
        fixed = f"{shebang}\n{line1}\n{line2}\n\n{body}"
    else:
        body = text.lstrip("\n")
        fixed = f"{line1}\n{line2}\n\n{body}"
    return fixed.encode("utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fix",
        action="store_true",
        help="Automatically prepend missing 2-line SPDX headers and normalize CRLF to LF.",
    )
    args = parser.parse_args()

    files = iter_source_files()
    errors: list[str] = []
    fixed_count = 0

    for path in files:
        rel = path.relative_to(REPO_ROOT).as_posix()
        raw = path.read_bytes()
        if args.fix:
            updated = apply_header_and_lf(raw, path.suffix)
            if updated != raw:
                path.write_bytes(updated)
                fixed_count += 1
            raw = updated

        if b"\r" in raw:
            errors.append(f"{rel}: contains CR (\\r) bytes; expected pure LF (\\n)")
            continue

        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            errors.append(f"{rel}: invalid UTF-8 ({exc})")
            continue

        if not has_valid_header(text, path.suffix):
            l1, l2 = HEADER_LINES[path.suffix]
            errors.append(f"{rel}: missing 2-line SPDX header ({l1!r} / {l2!r})")

    if args.fix:
        print(f"[check_spdx] updated {fixed_count} file(s) across {len(files)} source files.")

    if errors:
        for err in errors:
            print(f"[check_spdx] ERROR: {err}", file=sys.stderr)
        print(
            f"[check_spdx] FAILED: {len(errors)} violation(s) across {len(files)} source files.",
            file=sys.stderr,
        )
        return 1

    print(
        f"[check_spdx] PASS: verified 2-line Apache-2.0 SPDX headers and LF endings across {len(files)} source files."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

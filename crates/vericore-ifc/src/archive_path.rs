// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Lexical archive entry path and relative symlink escape validator (`SonarSource/sonar-scanner-cargo#83`).

use std::fmt;

/// Archive extraction path and symlink validation error (`SonarSource/sonar-scanner-cargo#83`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArchivePathError {
    EmptyPath,
    NullByte,
    AbsolutePath,
    WindowsDriveOrUncPrefix,
    ParentDirTraversal,
    SymlinkTargetEmpty,
    SymlinkTargetAbsolute,
    SymlinkTargetEscapesRoot,
}

impl fmt::Display for ArchivePathError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyPath => write!(f, "archive entry path is empty"),
            Self::NullByte => write!(f, "archive path contains NUL byte"),
            Self::AbsolutePath => write!(f, "archive entry path is absolute"),
            Self::WindowsDriveOrUncPrefix => {
                write!(f, "archive path contains Windows drive or UNC prefix")
            }
            Self::ParentDirTraversal => write!(f, "archive entry path contains '..' traversal"),
            Self::SymlinkTargetEmpty => write!(f, "archive symlink target is empty"),
            Self::SymlinkTargetAbsolute => {
                write!(f, "archive symlink target is absolute or prefixed")
            }
            Self::SymlinkTargetEscapesRoot => {
                write!(f, "archive symlink target escapes extraction root")
            }
        }
    }
}

impl std::error::Error for ArchivePathError {}

fn has_drive_or_unc_prefix(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    if bytes.len() >= 2
        && ((bytes[0] == b'\\' && bytes[1] == b'\\') || (bytes[0] == b'/' && bytes[1] == b'/'))
    {
        return true;
    }
    if bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':' {
        return true;
    }
    if let Some(first_seg) = raw.split(['/', '\\']).next() {
        if first_seg.contains(':') {
            return true;
        }
    }
    false
}

/// Validate and normalize an untrusted archive entry path and optional symlink target
/// (`SonarSource/sonar-scanner-cargo#83`).
///
/// Rejects NUL bytes, leading `/` or `\`, Windows drive/UNC prefixes (`C:\...`, `\\host\share`),
/// any `..` traversal component in `entry_path`, absolute symlink targets, and relative symlink
/// targets whose lexical resolution from the entry's parent directory escapes the extraction root.
pub fn validate_archive_entry_path(
    entry_path: &str,
    symlink_target: Option<&str>,
) -> Result<String, ArchivePathError> {
    if entry_path.as_bytes().contains(&0) {
        return Err(ArchivePathError::NullByte);
    }
    if entry_path.is_empty() {
        return Err(ArchivePathError::EmptyPath);
    }
    if has_drive_or_unc_prefix(entry_path) {
        return Err(ArchivePathError::WindowsDriveOrUncPrefix);
    }
    if entry_path.starts_with('/') || entry_path.starts_with('\\') {
        return Err(ArchivePathError::AbsolutePath);
    }

    let mut clean_parts: Vec<&str> = Vec::new();
    for seg in entry_path.split(['/', '\\']) {
        match seg {
            "" | "." => {}
            ".." => return Err(ArchivePathError::ParentDirTraversal),
            other => {
                if other.contains(':') {
                    return Err(ArchivePathError::WindowsDriveOrUncPrefix);
                }
                clean_parts.push(other);
            }
        }
    }

    if clean_parts.is_empty() {
        return Err(ArchivePathError::EmptyPath);
    }

    if let Some(target) = symlink_target {
        if target.as_bytes().contains(&0) {
            return Err(ArchivePathError::NullByte);
        }
        if target.is_empty() {
            return Err(ArchivePathError::SymlinkTargetEmpty);
        }
        if has_drive_or_unc_prefix(target) || target.starts_with('/') || target.starts_with('\\') {
            return Err(ArchivePathError::SymlinkTargetAbsolute);
        }

        // Entry resides at `clean_parts[0..len - 1] / clean_parts[len - 1]`; resolve target from parent dir.
        let mut depth = clean_parts.len() - 1;
        for seg in target.split(['/', '\\']) {
            match seg {
                "" | "." => {}
                ".." => {
                    if depth == 0 {
                        return Err(ArchivePathError::SymlinkTargetEscapesRoot);
                    }
                    depth -= 1;
                }
                other => {
                    if other.contains(':') {
                        return Err(ArchivePathError::SymlinkTargetAbsolute);
                    }
                    depth += 1;
                }
            }
        }
    }

    Ok(clean_parts.join("/"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn archive_entry_path_hardening_blocks_traversal_drives_and_escaping_symlinks() {
        assert_eq!(
            validate_archive_entry_path("./bin/sonar-scanner", None),
            Ok("bin/sonar-scanner".into())
        );
        assert_eq!(
            validate_archive_entry_path("lib/current/libfoo.so", Some("../v1/libfoo.so")),
            Ok("lib/current/libfoo.so".into())
        );

        assert_eq!(
            validate_archive_entry_path("../etc/passwd", None),
            Err(ArchivePathError::ParentDirTraversal)
        );
        assert_eq!(
            validate_archive_entry_path("a/b/../../..", None),
            Err(ArchivePathError::ParentDirTraversal)
        );
        assert_eq!(
            validate_archive_entry_path("/etc/shadow", None),
            Err(ArchivePathError::AbsolutePath)
        );
        assert_eq!(
            validate_archive_entry_path("C:\\Windows\\System32\\cmd.exe", None),
            Err(ArchivePathError::WindowsDriveOrUncPrefix)
        );
        assert_eq!(
            validate_archive_entry_path("\\\\evil\\share\\payload.dll", None),
            Err(ArchivePathError::WindowsDriveOrUncPrefix)
        );
        assert_eq!(
            validate_archive_entry_path("sub/link", Some("../../etc/passwd")),
            Err(ArchivePathError::SymlinkTargetEscapesRoot)
        );
        assert_eq!(
            validate_archive_entry_path("sub/link", Some("/etc/passwd")),
            Err(ArchivePathError::SymlinkTargetAbsolute)
        );
        assert_eq!(
            validate_archive_entry_path("sub/link\0hidden", None),
            Err(ArchivePathError::NullByte)
        );
    }
}

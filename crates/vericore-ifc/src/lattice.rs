// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Four-point confidentiality lattice, capability bitmasks, wildcard globs, and MCP policy types.

use std::fmt;

/// Four-point confidentiality lattice ordered `Public < Internal < Confidential < Secret`
/// (`DelegatedMcpIfc.Label`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConfLabel {
    Public = 0,
    Internal = 1,
    Confidential = 2,
    Secret = 3,
}

impl ConfLabel {
    pub const ALL: [Self; 4] = [
        Self::Public,
        Self::Internal,
        Self::Confidential,
        Self::Secret,
    ];

    /// Numeric rank in `0..=3`.
    #[must_use]
    pub const fn rank(self) -> u8 {
        self as u8
    }

    /// Lattice order check `self <= target` (information at `self` may flow to `target`).
    #[must_use]
    pub const fn flows_to(self, target: Self) -> bool {
        (self as u8) <= (target as u8)
    }

    /// Least upper bound (`join`).
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        if (self as u8) >= (other as u8) {
            self
        } else {
            other
        }
    }

    /// Greatest lower bound (`meet`).
    #[must_use]
    pub const fn meet(self, other: Self) -> Self {
        if (self as u8) <= (other as u8) {
            self
        } else {
            other
        }
    }

    /// Parse case-insensitive confidentiality label name.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "public" | "pub" => Some(Self::Public),
            "internal" | "int" => Some(Self::Internal),
            "confidential" | "conf" => Some(Self::Confidential),
            "secret" | "sec" => Some(Self::Secret),
            _ => None,
        }
    }
}

impl fmt::Display for ConfLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Public => write!(f, "Public"),
            Self::Internal => write!(f, "Internal"),
            Self::Confidential => write!(f, "Confidential"),
            Self::Secret => write!(f, "Secret"),
        }
    }
}

/// Named standard MCP capabilities mapped to distinct bit positions (`DelegatedMcpIfc.Cap`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cap {
    ReadRepo = 0,
    WriteRepo = 1,
    OpenIssue = 2,
    CreatePr = 3,
    MergePr = 4,
    ManageWorkflow = 5,
    NetworkExec = 6,
    DelegateSpawn = 7,
}

impl Cap {
    pub const ALL: [Self; 8] = [
        Self::ReadRepo,
        Self::WriteRepo,
        Self::OpenIssue,
        Self::CreatePr,
        Self::MergePr,
        Self::ManageWorkflow,
        Self::NetworkExec,
        Self::DelegateSpawn,
    ];

    #[must_use]
    pub const fn bit_index(self) -> u32 {
        self as u32
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().replace('-', "_").as_str() {
            "read_repo" | "readrepo" | "read" => Some(Self::ReadRepo),
            "write_repo" | "writerepo" | "write" => Some(Self::WriteRepo),
            "open_issue" | "openissue" | "issue" => Some(Self::OpenIssue),
            "create_pr" | "createpr" | "pr" => Some(Self::CreatePr),
            "merge_pr" | "mergepr" | "merge" => Some(Self::MergePr),
            "manage_workflow" | "manageworkflow" | "workflow" => Some(Self::ManageWorkflow),
            "network_exec" | "networkexec" | "net" => Some(Self::NetworkExec),
            "delegate_spawn" | "delegatespawn" | "spawn" => Some(Self::DelegateSpawn),
            _ => None,
        }
    }
}

/// Finite capability bitmask (`DelegatedMcpIfc.CapSet`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CapSet(pub u64);

impl CapSet {
    pub const EMPTY: Self = Self(0);
    pub const ALL_STANDARD: Self = Self(0xFF);

    #[must_use]
    pub const fn from_mask(mask: u64) -> Self {
        Self(mask)
    }

    #[must_use]
    pub const fn of_cap(cap: Cap) -> Self {
        Self(1u64 << cap.bit_index())
    }

    #[must_use]
    pub fn of_slice(caps: &[Cap]) -> Self {
        let mut acc = Self::EMPTY;
        for &c in caps {
            acc = acc.union(Self::of_cap(c));
        }
        acc
    }

    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[must_use]
    pub const fn inter(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[must_use]
    pub const fn has_cap(self, cap: Cap) -> bool {
        (self.0 & (1u64 << cap.bit_index())) != 0
    }

    /// Decidable capability inclusion `self subseteq other`.
    #[must_use]
    pub const fn is_subset_of(self, other: Self) -> bool {
        (self.0 & other.0) == self.0
    }
}

/// Wildcard glob matcher supporting `*` (zero or more chars) and `?` (any single char),
/// mirroring `DelegatedMcpIfc.globMatch`.
#[must_use]
pub fn glob_match(pattern: &str, text: &str) -> bool {
    let p: Vec<char> = pattern.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let mut dp = vec![false; t.len() + 1];
    dp[0] = true;

    for &pc in &p {
        if pc == '*' {
            for j in 1..=t.len() {
                dp[j] = dp[j] || dp[j - 1];
            }
        } else {
            for j in (1..=t.len()).rev() {
                dp[j] = dp[j - 1] && (pc == '?' || pc == t[j - 1]);
            }
            dp[0] = false;
        }
    }
    dp[t.len()]
}

/// Policy rule action effect (`Allow`, `Ask`, `Deny`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleEffect {
    Allow,
    Ask,
    Deny,
}

/// Operational impact tier used for outsider untrusted-steering gating.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Impact {
    Low,
    High,
}

/// MCP tool invocation descriptor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolCall {
    pub server: String,
    pub tool: String,
    pub resource: String,
}

impl ToolCall {
    #[must_use]
    pub fn new(
        server: impl Into<String>,
        tool: impl Into<String>,
        resource: impl Into<String>,
    ) -> Self {
        Self {
            server: server.into(),
            tool: tool.into(),
            resource: resource.into(),
        }
    }
}

/// Resource confidentiality mapping for an MCP server and resource glob pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceLabelRule {
    pub server_glob: String,
    pub resource_glob: String,
    pub label: ConfLabel,
}

/// First-match MCP security policy rule (`DelegatedMcpIfc.Rule`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyRule {
    pub server_glob: String,
    pub tool_glob: String,
    pub effect: RuleEffect,
    pub required_caps: CapSet,
    pub reads: bool,
    pub writes: bool,
    pub outsider: bool,
    pub impact: Impact,
}

/// Complete declarative MCP gateway policy.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Policy {
    pub resources: Vec<ResourceLabelRule>,
    pub rules: Vec<PolicyRule>,
}

impl Policy {
    #[must_use]
    pub fn resolve_resource_label(&self, call: &ToolCall) -> Option<ConfLabel> {
        for r in &self.resources {
            if glob_match(&r.server_glob, &call.server)
                && glob_match(&r.resource_glob, &call.resource)
            {
                return Some(r.label);
            }
        }
        None
    }

    #[must_use]
    pub fn first_matching_rule(&self, call: &ToolCall) -> Option<&PolicyRule> {
        self.rules.iter().find(|r| {
            glob_match(&r.server_glob, &call.server) && glob_match(&r.tool_glob, &call.tool)
        })
    }
}

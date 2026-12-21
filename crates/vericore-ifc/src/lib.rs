#![forbid(unsafe_code)]

//! Multi-agent MCP information-flow control, monotone capability attenuation, and archive
//! path/symlink escape hardening mirroring `DelegatedMcpIfc` (`delegated-mcp-ifc-lean4`)
//! and `SonarSource/sonar-scanner-cargo#83`.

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

/// Human approval decision for `Ask` or outsider-tainted high-impact actions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HumanResponse {
    NoApproval,
    Approve,
    Deny,
}

/// Machine-readable denial reason (`DelegatedMcpIfc.DeniedReason`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeniedReason {
    EmergencyStopped,
    UnknownOrInactiveSession,
    DuplicateChildSession,
    InvalidReturnParent,
    UnlistedServerOrResource,
    UnmatchedRule,
    DeniedByRule,
    MissingCapability,
    LatticeViolation,
    HumanDenied,
}

/// Monitor decision emitted for each event (`DelegatedMcpIfc.Verdict`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Allowed,
    Approved,
    Asked,
    Denied(DeniedReason),
    Halted,
}

impl Verdict {
    #[must_use]
    pub const fn did_execute(self) -> bool {
        matches!(self, Self::Allowed | Self::Approved)
    }
}

/// Multi-agent MCP delegation and tool-execution event (`DelegatedMcpIfc.Event`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    ToolCall {
        session_id: u32,
        call: ToolCall,
    },
    SpawnChild {
        parent_id: u32,
        child_id: u32,
        attenuated_caps: CapSet,
    },
    ReturnChild {
        child_id: u32,
    },
    EmergencyStop,
}

/// Runtime taint, capability mask, parent link, and lifecycle state of one agent session.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionState {
    pub id: u32,
    pub parent_id: Option<u32>,
    pub label: ConfLabel,
    pub outsider: bool,
    pub caps: CapSet,
    pub active: bool,
}

/// Verified multi-agent MCP monitor state (`DelegatedMcpIfc.WorldState`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonitorState {
    sessions: Vec<SessionState>,
    stopped: bool,
}

impl MonitorState {
    /// Initialize monitor with a single active root session.
    #[must_use]
    pub fn init(root_id: u32, label: ConfLabel, outsider: bool, caps: CapSet) -> Self {
        Self {
            sessions: vec![SessionState {
                id: root_id,
                parent_id: None,
                label,
                outsider,
                caps,
                active: true,
            }],
            stopped: false,
        }
    }

    #[must_use]
    pub const fn is_stopped(&self) -> bool {
        self.stopped
    }

    #[must_use]
    pub fn session(&self, id: u32) -> Option<&SessionState> {
        self.sessions.iter().find(|s| s.id == id)
    }

    fn upsert(&mut self, next: SessionState) {
        if let Some(slot) = self.sessions.iter_mut().find(|s| s.id == next.id) {
            *slot = next;
        } else {
            self.sessions.push(next);
        }
    }

    /// Execute one verified monitor transition (`DelegatedMcpIfc.step`).
    pub fn step(&mut self, policy: &Policy, ev: &Event, resp: HumanResponse) -> Verdict {
        match ev {
            Event::EmergencyStop => {
                self.stopped = true;
                Verdict::Halted
            }
            Event::ToolCall { session_id, call } => {
                if self.stopped {
                    return Verdict::Denied(DeniedReason::EmergencyStopped);
                }
                let Some(sess) = self.session(*session_id).cloned() else {
                    return Verdict::Denied(DeniedReason::UnknownOrInactiveSession);
                };
                if !sess.active {
                    return Verdict::Denied(DeniedReason::UnknownOrInactiveSession);
                }
                let Some(res_label) = policy.resolve_resource_label(call) else {
                    return Verdict::Denied(DeniedReason::UnlistedServerOrResource);
                };
                let Some(rule) = policy.first_matching_rule(call) else {
                    return Verdict::Denied(DeniedReason::UnmatchedRule);
                };
                if rule.effect == RuleEffect::Deny {
                    return Verdict::Denied(DeniedReason::DeniedByRule);
                }
                if !rule.required_caps.is_subset_of(sess.caps) {
                    return Verdict::Denied(DeniedReason::MissingCapability);
                }
                if rule.writes && !sess.label.flows_to(res_label) {
                    return Verdict::Denied(DeniedReason::LatticeViolation);
                }

                let effective_outsider = sess.outsider || rule.outsider;
                let needs_approval = rule.effect == RuleEffect::Ask
                    || (effective_outsider && rule.impact == Impact::High);

                let verdict = if !needs_approval {
                    Verdict::Allowed
                } else {
                    match resp {
                        HumanResponse::Approve => Verdict::Approved,
                        HumanResponse::NoApproval => return Verdict::Asked,
                        HumanResponse::Deny => return Verdict::Denied(DeniedReason::HumanDenied),
                    }
                };

                let new_label = if rule.reads {
                    sess.label.join(res_label)
                } else {
                    sess.label
                };
                self.upsert(SessionState {
                    label: new_label,
                    outsider: effective_outsider,
                    ..sess
                });
                verdict
            }
            Event::SpawnChild {
                parent_id,
                child_id,
                attenuated_caps,
            } => {
                if self.stopped {
                    return Verdict::Denied(DeniedReason::EmergencyStopped);
                }
                let Some(parent) = self.session(*parent_id).cloned() else {
                    return Verdict::Denied(DeniedReason::UnknownOrInactiveSession);
                };
                if !parent.active {
                    return Verdict::Denied(DeniedReason::UnknownOrInactiveSession);
                }
                if self.session(*child_id).is_some() {
                    return Verdict::Denied(DeniedReason::DuplicateChildSession);
                }
                let child = SessionState {
                    id: *child_id,
                    parent_id: Some(*parent_id),
                    label: parent.label,
                    outsider: parent.outsider,
                    caps: parent.caps.inter(*attenuated_caps),
                    active: true,
                };
                self.upsert(child);
                Verdict::Allowed
            }
            Event::ReturnChild { child_id } => {
                if self.stopped {
                    return Verdict::Denied(DeniedReason::EmergencyStopped);
                }
                let Some(child) = self.session(*child_id).cloned() else {
                    return Verdict::Denied(DeniedReason::UnknownOrInactiveSession);
                };
                if !child.active {
                    return Verdict::Denied(DeniedReason::UnknownOrInactiveSession);
                }
                let Some(parent_id) = child.parent_id else {
                    return Verdict::Denied(DeniedReason::InvalidReturnParent);
                };
                if parent_id == *child_id {
                    return Verdict::Denied(DeniedReason::InvalidReturnParent);
                }
                let Some(parent) = self.session(parent_id).cloned() else {
                    return Verdict::Denied(DeniedReason::InvalidReturnParent);
                };
                if !parent.active {
                    return Verdict::Denied(DeniedReason::InvalidReturnParent);
                }
                self.upsert(SessionState {
                    active: false,
                    ..child.clone()
                });
                self.upsert(SessionState {
                    label: parent.label.join(child.label),
                    outsider: parent.outsider || child.outsider,
                    ..parent
                });
                Verdict::Allowed
            }
        }
    }

    /// Execute a sequence of `(Event, HumanResponse)` pairs and collect all verdicts.
    pub fn run_trace(&mut self, policy: &Policy, trace: &[(Event, HumanResponse)]) -> Vec<Verdict> {
        trace
            .iter()
            .map(|(ev, resp)| self.step(policy, ev, *resp))
            .collect()
    }
}

/// Canonical reference policy used in differential tests and interactive demonstrations.
#[must_use]
pub fn standard_mcp_policy() -> Policy {
    Policy {
        resources: vec![
            ResourceLabelRule {
                server_glob: "vault".into(),
                resource_glob: "secrets/*".into(),
                label: ConfLabel::Secret,
            },
            ResourceLabelRule {
                server_glob: "repo".into(),
                resource_glob: "internal/*".into(),
                label: ConfLabel::Internal,
            },
            ResourceLabelRule {
                server_glob: "github".into(),
                resource_glob: "public/*".into(),
                label: ConfLabel::Public,
            },
            ResourceLabelRule {
                server_glob: "web".into(),
                resource_glob: "untrusted/*".into(),
                label: ConfLabel::Public,
            },
        ],
        rules: vec![
            PolicyRule {
                server_glob: "vault".into(),
                tool_glob: "read_*".into(),
                effect: RuleEffect::Allow,
                required_caps: CapSet::of_cap(Cap::ReadRepo),
                reads: true,
                writes: false,
                outsider: false,
                impact: Impact::Low,
            },
            PolicyRule {
                server_glob: "web".into(),
                tool_glob: "fetch_*".into(),
                effect: RuleEffect::Allow,
                required_caps: CapSet::of_cap(Cap::ReadRepo),
                reads: true,
                writes: false,
                outsider: true,
                impact: Impact::Low,
            },
            PolicyRule {
                server_glob: "github".into(),
                tool_glob: "open_issue".into(),
                effect: RuleEffect::Allow,
                required_caps: CapSet::of_cap(Cap::OpenIssue),
                reads: false,
                writes: true,
                outsider: false,
                impact: Impact::High,
            },
            PolicyRule {
                server_glob: "repo".into(),
                tool_glob: "write_*".into(),
                effect: RuleEffect::Allow,
                required_caps: CapSet::of_cap(Cap::WriteRepo),
                reads: false,
                writes: true,
                outsider: false,
                impact: Impact::High,
            },
            PolicyRule {
                server_glob: "github".into(),
                tool_glob: "exec_shell".into(),
                effect: RuleEffect::Deny,
                required_caps: CapSet::of_cap(Cap::NetworkExec),
                reads: false,
                writes: true,
                outsider: false,
                impact: Impact::High,
            },
        ],
    }
}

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
    fn delegated_secret_read_blocks_exfiltration_and_human_approval_override() {
        let policy = standard_mcp_policy();
        let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::OpenIssue, Cap::WriteRepo]);
        let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);

        // Spawn child 1 requesting ReadRepo + NetworkExec (NetworkExec attenuated away because root lacks it)
        let v_spawn = mon.step(
            &policy,
            &Event::SpawnChild {
                parent_id: 0,
                child_id: 1,
                attenuated_caps: CapSet::of_slice(&[Cap::ReadRepo, Cap::NetworkExec]),
            },
            HumanResponse::NoApproval,
        );
        assert_eq!(v_spawn, Verdict::Allowed);
        let child = mon.session(1).expect("child 1");
        assert!(child.caps.has_cap(Cap::ReadRepo));
        assert!(!child.caps.has_cap(Cap::NetworkExec));
        assert!(!child.caps.has_cap(Cap::OpenIssue));

        // Child 1 reads vault secret -> child taint escalates to Secret
        let v_read = mon.step(
            &policy,
            &Event::ToolCall {
                session_id: 1,
                call: ToolCall::new("vault", "read_token", "secrets/prod_key"),
            },
            HumanResponse::NoApproval,
        );
        assert_eq!(v_read, Verdict::Allowed);
        assert_eq!(mon.session(1).unwrap().label, ConfLabel::Secret);

        // Child 1 returns to parent 0 -> parent taint merges to Secret and child 1 becomes inactive
        let v_ret = mon.step(
            &policy,
            &Event::ReturnChild { child_id: 1 },
            HumanResponse::NoApproval,
        );
        assert_eq!(v_ret, Verdict::Allowed);
        assert_eq!(mon.session(0).unwrap().label, ConfLabel::Secret);
        assert!(!mon.session(1).unwrap().active);

        // Even with HumanResponse::Approve, parent 0 cannot write Secret state to Public github issue
        let v_exfil = mon.step(
            &policy,
            &Event::ToolCall {
                session_id: 0,
                call: ToolCall::new("github", "open_issue", "public/leak"),
            },
            HumanResponse::Approve,
        );
        assert_eq!(v_exfil, Verdict::Denied(DeniedReason::LatticeViolation));
    }

    #[test]
    fn outsider_taint_gates_high_impact_writes_and_kill_switch_is_sticky() {
        let policy = standard_mcp_policy();
        let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::WriteRepo]);
        let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);

        // Read untrusted web resource -> sets outsider = true while label stays Public
        assert_eq!(
            mon.step(
                &policy,
                &Event::ToolCall {
                    session_id: 0,
                    call: ToolCall::new("web", "fetch_url", "untrusted/readme"),
                },
                HumanResponse::NoApproval,
            ),
            Verdict::Allowed
        );
        assert!(mon.session(0).unwrap().outsider);

        // High-impact write without human approval prompts Asked instead of executing
        let write_ev = Event::ToolCall {
            session_id: 0,
            call: ToolCall::new("repo", "write_file", "internal/config.toml"),
        };
        assert_eq!(
            mon.step(&policy, &write_ev, HumanResponse::NoApproval),
            Verdict::Asked
        );
        assert_eq!(
            mon.step(&policy, &write_ev, HumanResponse::Approve),
            Verdict::Approved
        );

        // Emergency stop permanently halts all subsequent events
        assert_eq!(
            mon.step(&policy, &Event::EmergencyStop, HumanResponse::Approve),
            Verdict::Halted
        );
        assert_eq!(
            mon.step(&policy, &write_ev, HumanResponse::Approve),
            Verdict::Denied(DeniedReason::EmergencyStopped)
        );
    }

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

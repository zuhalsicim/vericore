// Copyright 2026 Zuhal Karadavut
// SPDX-License-Identifier: Apache-2.0

//! Multi-agent MCP delegation monitor, taint propagation, and kill-switch transitions.

use crate::lattice::{
    Cap, CapSet, ConfLabel, Impact, Policy, PolicyRule, ResourceLabelRule, RuleEffect, ToolCall,
};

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn delegated_secret_read_blocks_exfiltration_and_human_approval_override() {
        let policy = standard_mcp_policy();
        let root_caps = CapSet::of_slice(&[Cap::ReadRepo, Cap::OpenIssue, Cap::WriteRepo]);
        let mut mon = MonitorState::init(0, ConfLabel::Public, false, root_caps);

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

        let v_ret = mon.step(
            &policy,
            &Event::ReturnChild { child_id: 1 },
            HumanResponse::NoApproval,
        );
        assert_eq!(v_ret, Verdict::Allowed);
        assert_eq!(mon.session(0).unwrap().label, ConfLabel::Secret);
        assert!(!mon.session(1).unwrap().active);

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

        assert_eq!(
            mon.step(&policy, &Event::EmergencyStop, HumanResponse::Approve),
            Verdict::Halted
        );
        assert_eq!(
            mon.step(&policy, &write_ev, HumanResponse::Approve),
            Verdict::Denied(DeniedReason::EmergencyStopped)
        );
    }
}

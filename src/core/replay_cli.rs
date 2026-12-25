//! Both binaries consume one complete request before reading a file or
//! reporting a result. None of these operations may invoke discovery.
use crate::{elab, lf, lf_parse};

const RULE_TREE: &str = "--rule-tree";
const VERIFY_RULE_TREE: &str = "--verify-rule-tree";
const VERIFY: &str = "--verify-proof";
const COMPILE: &str = "--compile-proof";
const EVENTS: &str = "--events";
const VERIFY_EVENTS: &str = "--verify-events";
pub const USAGE: &str = "((--verify-proof | --compile-proof | --events | --verify-events ROWS) CERTIFICATE | --rule-tree FAMILY | --verify-rule-tree FAMILY PLAN | (--verify-schedule | --verify-coverage | --verify-output-coverage) FAMILY PLAN [--evidence CERTIFICATE]) [--steps N] FILE";

enum Projection {
    Schedule,
    Inputs,
    Outputs,
}

impl Projection {
    fn parse(flag: &str) -> Option<Self> {
        match flag {
            "--verify-schedule" => Some(Self::Schedule),
            "--verify-coverage" => Some(Self::Inputs),
            "--verify-output-coverage" => Some(Self::Outputs),
            _ => None,
        }
    }
}

pub fn selects(arg: &str) -> bool {
    matches!(
        arg,
        RULE_TREE | VERIFY_RULE_TREE | VERIFY | COMPILE | EVENTS | VERIFY_EVENTS
    ) || Projection::parse(arg).is_some()
}

enum Action<'a> {
    Verify(&'a str),
    Compile(&'a str),
    Events {
        rows: Option<&'a str>,
        proof: &'a str,
    },
    Projection {
        kind: Projection,
        family: &'a str,
        plan: &'a str,
    },
    RuleTree {
        family: &'a str,
        plan: Option<&'a str>,
    },
}

fn verify_projection(path: &str, expected: &str, kind: &str) -> Result<(), String> {
    let supplied = std::fs::read_to_string(path).map_err(|_| format!("cannot read {kind}"))?;
    if expected != supplied {
        return Err(format!("{kind} differs from checked declarations"));
    }
    Ok(())
}

pub fn run(args: Vec<String>) -> Result<(), String> {
    let mut source = None;
    let mut action = None;
    let mut budget = None;
    let mut evidence = None;
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        let mut next = || args.next().filter(|s| !s.starts_with('-')).ok_or(USAGE);
        match arg {
            flag if selects(flag) && action.is_none() => {
                action = Some(match flag {
                    VERIFY => Action::Verify(next()?),
                    COMPILE => Action::Compile(next()?),
                    EVENTS | VERIFY_EVENTS => Action::Events {
                        rows: (flag == VERIFY_EVENTS).then(&mut next).transpose()?,
                        proof: next()?,
                    },
                    RULE_TREE | VERIFY_RULE_TREE => Action::RuleTree {
                        family: next()?,
                        plan: (flag == VERIFY_RULE_TREE).then(next).transpose()?,
                    },
                    _ => Action::Projection {
                        kind: Projection::parse(flag).ok_or(USAGE)?,
                        family: next()?,
                        plan: next()?,
                    },
                });
            }
            "--evidence" if evidence.is_none() => evidence = Some(next()?),
            "--steps" if budget.is_none() => {
                budget = Some(next()?.parse().map_err(|_| USAGE)?);
            }
            _ if source.is_none() && !arg.starts_with('-') => source = Some(arg),
            _ => return Err(USAGE.into()),
        }
    }
    let (Some(path), Some(action)) = (source, action) else {
        return Err(USAGE.into());
    };
    if evidence.is_some() && !matches!(action, Action::Projection { .. }) {
        return Err(USAGE.into());
    }
    let raw = std::fs::read_to_string(path).map_err(|_| format!("cannot read {}", path))?;
    let modules = lf_parse::Modules::load(path, &raw)?;
    let proof_text = |path: &str| std::fs::read_to_string(path).map_err(|_| "cannot read proof");
    let budget = budget.unwrap_or(1_000_000);
    let result = match action {
        Action::Verify(proof) => {
            let n = lf_parse::replay(&modules, &raw, &proof_text(proof)?, budget)?;
            format!(
                "verified {} LF obligation{}\n",
                n,
                if n == 1 { "" } else { "s" }
            )
        }
        Action::Compile(proof) => {
            lf_parse::compile_proof(&modules, &raw, &proof_text(proof)?, budget)?
        }
        Action::Events { proof, rows } => {
            let events = rows
                .map(std::fs::read_to_string)
                .transpose()
                .map_err(|_| "cannot read events")?;
            lf_parse::events::run(
                &modules,
                &raw,
                &proof_text(proof)?,
                events.as_deref(),
                budget,
            )?
        }
        Action::Projection { kind, family, plan } => {
            let text = evidence.map(proof_text).transpose()?;
            let (input, mut k) = modules.checked(budget)?.projection(&raw, text.as_deref())?;
            let relation = input.resolved(family.to_owned())?;
            let (label, expected) = match kind {
                Projection::Schedule => ("schedule", elab::coverage::schedule(&mut k, &relation)?),
                Projection::Inputs => {
                    ("input coverage", elab::coverage::export(&mut k, &relation)?)
                }
                Projection::Outputs => (
                    "output coverage",
                    elab::coverage::outputs(&mut k, &relation)?,
                ),
            };
            verify_projection(plan, &expected, label)?;
            format!("verified {label} projection\n")
        }
        Action::RuleTree { family, plan } => {
            let mut k = lf::Kernel::new(budget);
            let mut input = lf_parse::Parser::new(&raw)?;
            modules.prepare(&mut input, &mut k)?;
            input.run(&mut k, false)?;
            let relation = input.resolved(family.to_string())?;
            let tree = elab::coverage::export_rule_tree(&mut k, &relation)?;
            if let Some(path) = plan {
                verify_projection(path, &tree, "rule tree")?;
                "verified rule-tree projection\n".into()
            } else {
                tree
            }
        }
    };
    print!("{result}");
    Ok(())
}

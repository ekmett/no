//! One invocation, one source and one certificate. Both binaries consume
//! the whole command before reading a file or reporting a result.
use crate::lf_parse;

const VERIFY: &str = "--verify-proof";
const COMPILE: &str = "--compile-proof";
const EVENTS: &str = "--events";
const VERIFY_EVENTS: &str = "--verify-events";
pub const USAGE: &str = "(--verify-proof | --compile-proof | --events | --verify-events ROWS) CERTIFICATE [--steps N] FILE";

pub fn selects(arg: &str) -> bool {
    matches!(arg, VERIFY | COMPILE | EVENTS | VERIFY_EVENTS)
}

pub fn run(args: Vec<String>) -> Result<(), String> {
    let mut source = None;
    let mut proof = None;
    let mut action = String::new();
    let mut rows = None;
    let mut budget = None;
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            flag if selects(flag) && proof.is_none() => {
                action = arg;
                if action == VERIFY_EVENTS {
                    rows = Some(args.next().filter(|s| !s.starts_with('-')).ok_or(USAGE)?);
                }
                proof = Some(args.next().filter(|s| !s.starts_with('-')).ok_or(USAGE)?);
            }
            "--steps" if budget.is_none() => {
                budget = Some(args.next().ok_or(USAGE)?.parse().map_err(|_| USAGE)?);
            }
            _ if source.is_none() && !arg.starts_with('-') => source = Some(arg),
            _ => return Err(USAGE.into()),
        }
    }
    let (Some(path), Some(proof)) = (source, proof) else {
        return Err(USAGE.into());
    };
    let raw = std::fs::read_to_string(&path).map_err(|_| format!("cannot read {}", path))?;
    let modules = lf_parse::Modules::load(&path, &raw)?;
    let contents = std::fs::read_to_string(proof).map_err(|_| "cannot read proof".to_string())?;
    let budget = budget.unwrap_or(1_000_000);
    let result = match action.as_str() {
        VERIFY => {
            let n = lf_parse::replay(&modules, &raw, &contents, budget)?;
            format!(
                "verified {} LF obligation{}\n",
                n,
                if n == 1 { "" } else { "s" }
            )
        }
        COMPILE => lf_parse::compile_proof(&modules, &raw, &contents, budget)?,
        EVENTS | VERIFY_EVENTS => {
            let events = rows
                .map(std::fs::read_to_string)
                .transpose()
                .map_err(|_| "cannot read events")?;
            lf_parse::events::run(&modules, &raw, &contents, events.as_deref(), budget)?
        }
        _ => return Err(USAGE.into()),
    };
    print!("{result}");
    Ok(())
}

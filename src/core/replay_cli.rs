//! One invocation, one source and one certificate. Both binaries consume
//! the whole command before reading a file or reporting a result.
use crate::lf_parse;

const VERIFY: &str = "--verify-proof";
const COMPILE: &str = "--compile-proof";
pub const USAGE: &str = "(--verify-proof | --compile-proof) CERTIFICATE [--steps N] FILE";

pub fn selects(arg: &str) -> bool {
    matches!(arg, VERIFY | COMPILE)
}

pub fn run(args: Vec<String>) -> Result<(), String> {
    let mut source = None;
    let mut proof = None;
    let mut compile = false;
    let mut budget = None;
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            VERIFY | COMPILE if proof.is_none() => {
                compile = arg == COMPILE;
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
    if compile {
        print!(
            "{}",
            lf_parse::compile_proof(&modules, &raw, &contents, budget.unwrap_or(1_000_000))?
        );
        return Ok(());
    }
    let n = lf_parse::replay(&modules, &raw, &contents, budget.unwrap_or(1_000_000))?;
    println!(
        "verified {} LF obligation{}",
        n,
        if n == 1 { "" } else { "s" }
    );
    Ok(())
}

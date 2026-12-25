//! Public, full-data replay at a characteristic selected after the record.
mod opening;
mod record;
mod tape;
use opening::Producer;

const HELP: &str = "no-replay [--audit-padding ROWS] PLAN RECORD
no-replay --bounds PLAN [ROOT_BUDGET]
no-replay --boundary PLAN RECORD
no-replay --commit PLAN RECORD NEW_NONCE
no-replay --trace PLAN RECORD NONCE
no-replay --verify-link ROOT PLAN RECORD NONCE TRACE
no-replay --prove-fri [--stats] ROOT PLAN RECORD NONCE NEW_PROOF
no-replay --prove-fri-reference ROOT PLAN RECORD NONCE NEW_PROOF
no-replay --verify-fri ROOT STATEMENT PROOF
no-replay --verify-projection ROOT PLAN RECORD NONCE STATEMENT PROOF
--boundary checks one $values record and emits its $boundary.
Commit, trace, proof and verification commands accept either opening.
FRI checks sampled arithmetic rows and folds. Both forms reveal the whole record. NO_JOBS sets the replay worker cap.";

fn run(args: &[String]) -> Result<(), String> {
    let report = match args {
        [op] if matches!(op.as_str(), "--help" | "-h") => HELP.to_owned(),
        [op, plan] if op == "--bounds" => opening::bounds(plan, "1")?,
        [op, plan, trials] if op == "--bounds" => opening::bounds(plan, trials)?,
        [op, plan, record] if op == "--boundary" => opening::boundary(plan, record)?,
        [op, plan, record, nonce] if op == "--commit" => opening::commit(plan, record, nonce)?,
        [op, plan, record, nonce] if op == "--trace" => opening::trace(plan, record, nonce, None)?,
        [op, flags @ .., root, plan, record, nonce, proof]
            if op == "--prove-fri" && (flags.is_empty() || flags == ["--stats"]) =>
        {
            let producer = Producer::Tape {
                stats: !flags.is_empty(),
            };
            opening::prove_fri(root, plan, record, nonce, proof, producer)?
        }
        [op, root, plan, record, nonce, proof] if op == "--prove-fri-reference" => {
            opening::prove_fri(root, plan, record, nonce, proof, Producer::Horner)?
        }
        [op, root, public, proof] if op == "--verify-fri" => {
            opening::verify_fri(root, public, proof, None)?
        }
        [op, root, plan, record, nonce, public, proof] if op == "--verify-projection" => {
            opening::verify_fri(root, public, proof, Some((plan, record, nonce)))?
        }
        [op, root, plan, record, nonce, trace] if op == "--verify-link" => {
            opening::trace(plan, record, nonce, Some((root, trace)))?
        }
        [op, rows, plan, record] if op == "--audit-padding" => {
            let n = rows.parse().map_err(|_| "expected nonnegative row count")?;
            return record::run(plan, record, Some(n));
        }
        [plan, record] if !plan.starts_with("--") => return record::run(plan, record, None),
        _ => {
            eprintln!("{HELP}");
            std::process::exit(2);
        }
    };
    println!("{report}");
    Ok(())
}

fn main() {
    if let Err(e) = run(&std::env::args().skip(1).collect::<Vec<_>>()) {
        eprintln!("rejected: {e}");
        std::process::exit(1)
    }
}

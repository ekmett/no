//! Public integer replay and late-field proof experiments.
use no_proof::{verify_fri, Layout, Plan, Producer, VerificationOrder, MAX_PROOF_BYTES};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
};

const HELP: &str = "no-replay [--audit-padding ROWS] PLAN RECORD
no-replay --audit-delta PLAN REVISIONS
no-replay --bounds PLAN [ROOT_BUDGET]
no-replay --magnitudes PLAN
no-replay --boundary PLAN RECORD
no-replay --commit PLAN RECORD NEW_NONCE
no-replay --verify-exact ROOT PLAN RECORD NONCE
no-replay --trace PLAN RECORD NONCE
no-replay --verify-link ROOT PLAN RECORD NONCE TRACE
no-replay --prove-fri [--stats] [--expanded] ROOT PLAN RECORD NONCE NEW_PROOF
no-replay --prove-fri-reference [--expanded] ROOT PLAN RECORD NONCE NEW_PROOF
no-replay --verify-fri ROOT STATEMENT PROOF
no-replay --verify-projection ROOT PLAN RECORD NONCE STATEMENT PROOF
--boundary checks one $values record and emits its $boundary.
Fresh products are reconstructed. Products of two witnesses keep their rows.
Commit, trace, proof and linked verification accept full or compact openings.
Both reveal the whole record.
--verify-exact checks the independently pinned ROOT and every integer gate.
It needs no field, trace or FRI proof. The source LF judgment is unchecked.
The default layout commits residual rows. --expanded commits all ring gates.
Pin ROOT and STATEMENT independently for both FRI checks.
--verify-fri checks the FRI transcript only (sampled composition, folds and
terminal value). It checks no plan or integer opening.
--verify-projection also checks the opening against ROOT and the five
outside evaluations against the plan's projected rows. For $values, it checks
side comparisons and omitted definitions exactly and uses sampled FRI checks
for retained ring gates. For $boundary, it checks every integer gate exactly.
PLAN RECORD replays every integer gate exactly on full records without a proof.
NO_JOBS sets the replay worker cap.";

fn ioerr(e: io::Error) -> String {
    e.to_string()
}

fn plan(path: &str) -> Result<Plan, String> {
    Plan::parse(&read(path)?)
}

fn read(path: &str) -> Result<String, String> {
    fs::read_to_string(path).map_err(ioerr)
}

fn nonce(secret: &str) -> Result<[u8; 32], String> {
    let mut nonce = [0; 32];
    let mut input = File::open(secret).map_err(ioerr)?;
    input
        .read_exact(&mut nonce)
        .map_err(|_| "expected 32 nonce bytes")?;
    if input.read(&mut [0]).map_err(ioerr)? != 0 {
        return Err("expected 32 nonce bytes".into());
    }
    Ok(nonce)
}

fn pin(text: &str) -> Result<[u8; 32], String> {
    let root = blake3::Hash::from_hex(text).map_err(|_| "invalid integer commitment")?;
    if text != root.to_hex().as_str() {
        return Err("noncanonical integer commitment".into());
    }
    Ok(*root.as_bytes())
}

fn proof(path: &str) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|f| f.take(MAX_PROOF_BYTES as u64 + 1).read_to_end(&mut bytes))
        .map_err(ioerr)?;
    Ok(bytes)
}

fn commit(path: &str, input: &str, secret: &str) -> Result<String, String> {
    let graph = plan(path)?;
    let opening = graph.opening(&read(input)?)?;
    let mut nonce = [0; 32];
    File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut nonce))
        .map_err(ioerr)?;
    let root = opening.commitment(&nonce)?;
    let mut options = OpenOptions::new();
    options.create_new(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    options
        .open(secret)
        .and_then(|mut f| f.write_all(&nonce))
        .map_err(|e| format!("cannot create fresh nonce file: {e}"))?;
    Ok(blake3::Hash::from_bytes(root).to_hex().to_string())
}

fn magnitudes(path: &str) -> Result<String, String> {
    use std::fmt::Write as _;
    let mut report = String::from(
        "exact_dag assumes=bounded_inputs,exact_definitions,prior_literal_comparisons",
    );
    for (id, wire) in plan(path)?.forward_magnitudes()?.into_iter().enumerate() {
        write!(
            report,
            "\nwire={id} source={:?} bits={}",
            wire.source, wire.bits
        )
        .unwrap();
        if let Some(limit) = wire.limit {
            write!(
                report,
                " limit_bits={} limit_gate={}",
                limit.bits, limit.gate
            )
            .unwrap();
        }
    }
    Ok(report)
}

fn run(args: &[String]) -> Result<(), String> {
    let report = match args {
        [op] if matches!(op.as_str(), "--help" | "-h") => HELP.to_owned(),
        [op, path] if op == "--bounds" => plan(path)?.bounds(1)?,
        [op, path, trials] if op == "--bounds" => plan(path)?.bounds(
            trials
                .parse()
                .map_err(|_| "expected a positive 64-bit root budget")?,
        )?,
        [op, path, record] if op == "--boundary" => plan(path)?.boundary(&read(record)?)?,
        [op, path, record, secret] if op == "--commit" => commit(path, record, secret)?,
        [op, root, path, record, secret] if op == "--verify-exact" => {
            let root = pin(root)?;
            plan(path)?
                .opening(&read(record)?)?
                .verify_exact(root, &nonce(secret)?)?;
            "verified pinned integer opening, all integer gates checked exactly".into()
        }
        [op, path, record, secret] if op == "--trace" => plan(path)?
            .record(&read(record)?)?
            .trace(&nonce(secret)?, None)?,
        [op, flags @ .., root, path, record, secret, output]
            if matches!(op.as_str(), "--prove-fri" | "--prove-fri-reference") =>
        {
            let mut layout = Layout::Residual;
            let mut stats = false;
            for flag in flags {
                match flag.as_str() {
                    "--expanded" if layout == Layout::Residual => layout = Layout::Expanded,
                    "--stats" if op == "--prove-fri" && !stats => stats = true,
                    _ => return Err("unknown or duplicate proof option".into()),
                }
            }
            let producer = if op == "--prove-fri" {
                Producer::Tape { stats }
            } else {
                Producer::Horner
            };
            let result = plan(path)?.opening(&read(record)?)?.prove(
                pin(root)?,
                &nonce(secret)?,
                layout,
                producer,
            )?;
            File::create_new(output)
                .and_then(|mut f| f.write_all(&result.proof))
                .map_err(ioerr)?;
            if let Some(stats) = result.stats {
                eprintln!("{stats}")
            }
            result.statement
        }
        [op, root, public, input] if op == "--verify-fri" => {
            verify_fri(pin(root)?, public, &proof(input)?, None)?
        }
        [op, root, path, record, secret, public, input] if op == "--verify-projection" => {
            plan(path)?.opening(&read(record)?)?.verify_projection(
                pin(root)?,
                &nonce(secret)?,
                public,
                &proof(input)?,
                VerificationOrder::DigestFirst,
            )?
        }
        [op, root, path, record, secret, trace] if op == "--verify-link" => {
            plan(path)?.record(&read(record)?)?.trace(
                &nonce(secret)?,
                Some((pin(root)?, &fs::read(trace).map_err(ioerr)?)),
            )?
        }
        [op, path, records] if op == "--audit-delta" => plan(path)?.audit_delta(&read(records)?)?,
        [op, path] if op == "--magnitudes" => magnitudes(path)?,
        [op, rows, path, record] if op == "--audit-padding" => {
            let n = rows.parse().map_err(|_| "expected nonnegative row count")?;
            plan(path)?.replay(&read(record)?, Some(n))?
        }
        [path, record] if !path.starts_with("--") => plan(path)?.replay(&read(record)?, None)?,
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

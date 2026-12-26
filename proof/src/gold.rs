//! Fresh proof files for the opt-in sampled agreement experiment.
use no_proof::{
    gold::{self, Mode},
    Plan,
};
use std::{
    fs::{File, OpenOptions},
    io::{Read, Write},
};

const HELP: &str = "no-gold prove MODE PLAN VALUES NEW_PROOF
no-gold verify MODE PLAN PROOF
Experimental sampled proof of existence of a satisfying NO-NAT-1 assignment.
PLAN is the exact public plan. VALUES is one full $values record.
Choose MODE independently for verification, plain or padded.
Plain uses one v1 packet per prime, with exactly cap + 1 distinct primes.
Padded uses one salted v3 packet and requires a zero retained divisor cap.
Both modes may disclose witness data. No zero-knowledge guarantee.
Requires comparison lowering and at most 2^18 early rows. Assumes binding
hashes and the challenge, agreement and FRI sampling hypotheses.
Does not verify a source-language derivation.";

fn read(path: &str, limit: usize) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    File::open(path)
        .and_then(|f| f.take(limit as u64 + 1).read_to_end(&mut buf))
        .map_err(|e| e.to_string())?;
    if buf.len() > limit {
        return Err("oversized input".into());
    }
    Ok(buf)
}

fn text(path: &str, limit: usize) -> Result<String, String> {
    String::from_utf8(read(path, limit)?).map_err(|_| "invalid UTF-8".into())
}

fn run(args: &[String]) -> Result<(), String> {
    let (profile, public, witness, path) = match args {
        [op] if matches!(op.as_str(), "-h" | "--help") => {
            println!("{HELP}");
            return Ok(());
        }
        [op, mode, plan, values, out] if op == "prove" => (mode, plan, Some(values), out),
        [op, mode, plan, proof] if op == "verify" => (mode, plan, None, proof),
        _ => return Err(HELP.into()),
    };
    let mode = match profile.as_str() {
        "plain" => Mode::Plain,
        "padded" => Mode::Padded,
        _ => return Err("expected plain or padded".into()),
    };
    let plan = Plan::parse(&text(public, 256 << 10)?)?;
    if let Some(values) = witness {
        let proof = gold::prove(&plan, mode, &text(values, 1 << 20)?)?;
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        options
            .open(path)
            .and_then(|mut f| f.write_all(&proof))
            .map_err(|e| format!("cannot write fresh proof file: {e}"))?;
        println!(
            "wrote experimental {profile} proof, {} bytes. Proofs can disclose witness data.",
            proof.len()
        );
    } else {
        gold::verify_reader(&plan, mode, File::open(path).map_err(|e| e.to_string())?)?;
        println!("accepted experimental {profile} assignment existence proof under hash binding and sampling assumptions");
    }
    Ok(())
}

fn main() {
    if let Err(e) = run(&std::env::args().skip(1).collect::<Vec<_>>()) {
        eprintln!("rejected: {e}");
        std::process::exit(1)
    }
}

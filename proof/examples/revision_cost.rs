//! Compare the real tape prover under different checked predecessors.
//! With no arguments, hold the target assignment, nonce and proof fixed.
//! With PLAN RECORD..., replay each opening in order on a retained tape.
//! The fixed nonce is for local comparisons only.
use no_proof::{field::Field, verify_fri, Layout, Plan, Producer, VerificationOrder};
use std::{
    fmt::Write as _,
    path::{Path, PathBuf},
    time::Instant,
};

const NONCE: [u8; 32] = [13; 32];
const REPS: usize = 7;
const PREVIOUS: [&str; 4] = ["same", "sparse", "dense", "unused"];

const MODES: usize = PREVIOUS.len() + 2;

fn median(mut samples: [u128; REPS]) -> u128 {
    samples.sort_unstable();
    samples[REPS / 2]
}

fn measure(n: usize, nonlinear: bool) -> Result<(), String> {
    // Public scale products can all disappear. A private scale keeps
    // exactly the same products in the committed trace.
    let scale = if nonlinear { "v" } else { "k 3" };
    let mut source = format!("NO-NAT-1 512\n{scale}\nv\n");
    for i in 0..n {
        let (x, y) = (2 * i + 2, 2 * i + 3);
        writeln!(source, "v\nv\nmul {x} 0 {y}\nlt {x} {y}").unwrap();
    }
    // The first output and a claimed complement must sum to a public
    // constant. Both summands change in sparse and dense revisions.
    let zeros = "0".repeat(140);
    writeln!(source, "v\nk 9{zeros}\nadd 3 {} {}", 2 * n + 2, 2 * n + 3).unwrap();
    let plan = Plan::parse(&source)?;
    let full = |case: &str| {
        let mut line = String::from(if nonlinear { "$values 3" } else { "$values" });
        write!(line, " {}", usize::from(case == "unused")).unwrap();
        for i in 0..n {
            let changed = case == "dense" || case == "sparse" && i == 0;
            let x = 2 * i + 1 + usize::from(changed);
            write!(line, " {x}{zeros} {}{zeros}", x * 3).unwrap();
        }
        let complement = if matches!(case, "sparse" | "dense") {
            3
        } else {
            6
        };
        write!(line, " {complement}{zeros}").unwrap();
        line
    };
    let current = full("same");
    let record = plan.record(&current)?;
    let root = record.root(&NONCE);
    let prime_attempts = Field::select(&root)?.attempts;
    let reference = record.prove(root, &NONCE, Producer::Horner)?;
    verify_fri(
        root,
        &reference.statement,
        &reference.proof,
        Some((plan.record(&current)?, &NONCE)),
    )?;
    for encoding in ["full", "compact"] {
        let encode = |record: String| {
            if encoding == "full" {
                Ok(record)
            } else {
                plan.boundary(&record)
            }
        };
        let target = encode(current.clone())?;
        let mut prior = Vec::new();
        for case in PREVIOUS {
            let text = encode(full(case))?;
            prior.push((plan.record(&text)?.root(&NONCE), text));
        }
        let mut session = plan.prover()?;
        let mut times = [[0u128; REPS]; MODES];
        let mut refused = [[0u128; REPS]; PREVIOUS.len()];
        let mut wrong = root;
        wrong[0] ^= 1;
        let mut counts = [(0, 0, 0); MODES];
        let layout = Layout::Residual;
        for r in 0..=REPS {
            for offset in 0..times.len() {
                let mode = (r + offset) % times.len();
                if mode >= 2 {
                    let (pin, text) = &prior[mode - 2];
                    session.prove(*pin, &NONCE, layout, text)?;
                    // Reach the end of exact checking and hashing, but
                    // leave the predecessor intact for the timed retry.
                    let old = (session.parsed_words(), session.exact_reused());
                    let start = Instant::now();
                    let failed = session.prove(wrong, &NONCE, layout, &target);
                    let elapsed = start.elapsed().as_nanos();
                    assert_eq!(failed.err().as_deref(), Some("integer commitment mismatch"));
                    assert_eq!((session.parsed_words(), session.exact_reused()), old);
                    if r > 0 {
                        refused[mode - 2][r - 1] = elapsed;
                    }
                }
                let start = Instant::now();
                let proof = match mode {
                    0 => plan.record(&target)?.prove(
                        root,
                        &NONCE,
                        Producer::Tape { stats: false },
                    )?,
                    1 => plan.prover()?.prove(root, &NONCE, layout, &target)?,
                    _ => session.prove(root, &NONCE, layout, &target)?,
                };
                let elapsed = start.elapsed().as_nanos();
                if mode >= 2 {
                    counts[mode] = (
                        session.parsed_words(),
                        session.exact_reused(),
                        session.retained_bytes(),
                    );
                }
                assert_eq!(proof.statement, reference.statement);
                assert!(proof.proof == reference.proof);
                if r > 0 {
                    times[mode][r - 1] = elapsed;
                }
            }
        }
        let medians = times.map(median);
        for (i, prior) in PREVIOUS.into_iter().enumerate() {
            let (parsed, reused, bytes) = counts[i + 2];
            assert_eq!(
                reused,
                match prior {
                    "sparse" => 2 * n - 2,
                    "dense" => 0,
                    _ => 2 * n + 1,
                }
            );
            let supplied = if encoding == "full" { 2 } else { 1 };
            assert_eq!(
                parsed,
                match prior {
                    "same" => 0,
                    "sparse" => supplied + 1,
                    "dense" => supplied * n + 1,
                    "unused" => 1,
                    _ => unreachable!(),
                }
            );
            println!("{n},{nonlinear},{encoding},{prime_attempts},{prior},{parsed},{reused},{bytes},{},{},{},{}",medians[0],medians[1],medians[i+2],median(refused[i]));
        }
    }
    Ok(())
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn replay(plan: &Path, records: &[PathBuf]) -> Result<(), String> {
    if records.is_empty() {
        return Err("usage: revision_cost [PLAN RECORD ...]".into());
    }
    let plan = Plan::parse(&read(plan)?)?;
    let mut session = plan.prover()?;
    for (i, path) in records.iter().enumerate() {
        let input = read(path)?;
        let (record, root) = plan.opening(&input)?.record_and_commitment(&NONCE)?;
        let tape = session.prove(root, &NONCE, Layout::Residual, &input)?;
        let reference = record.prove(root, &NONCE, Producer::Horner)?;
        if tape.statement != reference.statement || tape.proof != reference.proof {
            return Err(format!(
                "{}: tape and Horner proofs disagree",
                path.display()
            ));
        }
        verify_fri(root, &tape.statement, &tape.proof, None)?;
        plan.opening(&input)?.verify_projection(
            root,
            &NONCE,
            &tape.statement,
            &tape.proof,
            VerificationOrder::DigestFirst,
        )?;
        println!(
            "revision={} parsed_words={} exact_reused={} retained_bytes={} proof_bytes={}",
            i + 1,
            session.parsed_words(),
            session.exact_reused(),
            session.retained_bytes(),
            tape.proof.len()
        );
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let files: Vec<_> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    if let Some((plan, records)) = files.split_first() {
        return replay(plan, records);
    }

    println!("products,nonlinear,encoding,prime_attempts,previous,parsed_words,exact_reused,retained_bytes,direct_ns,cold_ns,reused_ns,rejected_ns");
    measure(1024, false)?;
    measure(128, true)
}

//! Bench-only observation of the real decoder walk. A decoder owns
//! the requests for one attempt. Only a persistent removal delivers them.
use super::{walk, Draw, Mode, Tape, Walk};
use crate::{
    discovery,
    json::quote,
    lf::Kernel,
    lf_parse::{compile_proof, Modules},
};
use std::{
    cell::RefCell,
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

const SOURCE: &str = "square : int -> type = z => not (lt z 0) & ne z 3 & lt z 10.\n\
    %query square (int_mul (sub X 126) (sub X 126)).\n";

pub(super) type Request = (usize, Vec<u32>, usize);

struct Terminal {
    requests: Vec<Request>,
    address: String,
    low: String,
    high: Option<String>,
    mass: (u64, usize),
    answer: String,
}

#[derive(Default)]
struct Observed {
    terminals: Vec<Terminal>,
    draw: Option<String>,
}

thread_local! {
    static ACTIVE: RefCell<Option<Observed>> = const { RefCell::new(None) };
}

pub(super) fn requests() -> Option<Vec<Request>> {
    ACTIVE.with_borrow(|log| log.is_some().then(Vec::new))
}

pub(super) fn commit(
    requests: Vec<Request>,
    bits: &[u8],
    lo: &[u8],
    hi: Option<&[u8]>,
    mass: (u64, usize),
    answer: &str,
) {
    let binary = |xs: &[u8]| String::from_utf8(xs.to_vec()).unwrap();
    ACTIVE.with_borrow_mut(|log| {
        log.as_mut().unwrap().terminals.push(Terminal {
            requests,
            address: binary(bits),
            low: binary(lo),
            high: hi.map(binary),
            mass,
            answer: answer.to_owned(),
        })
    });
}

pub(super) fn selected(seed: u64, size: usize, rank: usize, slot: usize, tape: &Tape) {
    ACTIVE.with_borrow_mut(|log| {
        if let Some(observed) = log {
            // A direct census can also reach emit without a range walk.
            if observed.terminals.is_empty() {
                return;
            }
            assert!(observed.draw.is_none());
            let (used, word, left) = (tape.used, tape.word, tape.left);
            // Draw from a private copy of the generator, as in bit_tape.
            // This covers all words, even across rejected public ranks.
            let mut rng = Draw(seed);
            let words: Vec<_> = (0..used.div_ceil(64)).map(|_| rng.word()).collect();
            observed.draw = Some(format!(
                r#""words":{words:?},"size":{size},"rank":{rank},"slot":{slot},"used":{used},"word":{word},"left":{left}"#
            ));
        }
    });
}

// Use exactly the LF compiler behind no-check. Compile after the walk
// so the observer cannot affect the pool, checker or checkpoint cost.
fn graph(claim: &str) -> String {
    let text = compile_proof(&Modules::default(), SOURCE, claim, 1_000_000).unwrap();
    quote(&text)
}

fn sample(mode: &Walk, budget: usize) -> Result<String, String> {
    let mut kernel = Kernel::new(1_000_000);
    let mut parser = discovery::parser(SOURCE)?;
    parser.run(&mut kernel, false)?;
    let program = parser.into_program().0;
    let mut pool = kernel.pool().clone();
    assert!(ACTIVE.replace(Some(Observed::default())).is_none());
    let result = walk(
        mode,
        &program,
        &program.queries[0],
        &mut pool,
        budget,
        true,
        Some(&mut kernel),
    );
    // Never publish a partial walk or reuse it for a later attempt.
    let observed = ACTIVE.take().unwrap();
    let selected = result?.ok_or("expected proof")?;
    let draw = observed.draw.ok_or("missing public draw")?;
    let mut text = format!(
        r#"{{"source":{},"claim":{},"selected":{},{draw},"terminals":["#,
        quote(SOURCE),
        quote(selected.trim_end()),
        graph(&selected)
    );
    for (i, term) in observed.terminals.iter().enumerate() {
        if i != 0 {
            text.push(',');
        }
        let graph = if term.answer == "no_answer\n" {
            "null".to_string()
        } else {
            graph(&term.answer)
        };
        let hi = term.high.as_deref().map_or("null".to_string(), quote);
        write!(
            text,
            r#"{{"bits":{},"low":{},"high":{hi},"width":{},"depth":{},"graph":{graph},"steps":["#,
            quote(&term.address),
            quote(&term.low),
            term.mass.0,
            term.mass.1
        )
        .unwrap();
        for (j, (count, weights, index)) in term.requests.iter().enumerate() {
            if j != 0 {
                text.push(',');
            }
            write!(
                text,
                r#"{{"count":{count},"weights":{weights:?},"index":{index}}}"#
            )
            .unwrap();
        }
        text.push_str("]}");
    }
    text.push_str("]}");
    Ok(text)
}

#[test]
#[ignore = "compare committed range decisions and first LF proof with Lean"]
fn compare() -> Result<(), String> {
    let mut input = String::new();
    for cold in [false, true] {
        for weights in [vec![], vec![("4", 1)], vec![("4", 3), ("128", 5)]] {
            let mode = Walk {
                mode: Mode::Answers,
                finite: true,
                weights: weights
                    .into_iter()
                    .map(|(k, v)| (k.to_owned(), v))
                    .collect(),
                seed: 1,
                adaptive: false,
                mutate: false,
                log: true,
                cold,
            };
            assert!(sample(&mode, 1).is_err());
            writeln!(input, "{}", sample(&mode, 1_000_000)?).unwrap();
        }
    }
    let mut child = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "RangeEvidenceCases.lean",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .map_err(|e| e.to_string())?;
    assert!(child.wait().map_err(|e| e.to_string())?.success());
    Ok(())
}

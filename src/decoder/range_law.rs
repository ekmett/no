//! Bench-only observation of the real decoder walk. A decoder owns
//! the requests for one attempt. Only a persistent removal delivers them.
use super::{answers, solver, walk, Draw, Mode, Tape, Walk};
use crate::{
    discovery,
    json::quote,
    lf::Kernel,
    lf_parse::{compile_proof, Modules},
};
use std::{
    cell::RefCell,
    collections::BTreeMap,
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

const SOURCE: &str = "square : int -> type = z => not (lt z 0) & ne z 3 & lt z 10\n\
    %query square (int_mul (sub X 126) (sub X 126))\n";

pub(super) type Request = (usize, Vec<u32>, usize);

#[derive(Debug, PartialEq, Eq)]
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
    deck: Option<Deck>,
    all: bool,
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

// These are test-only lookups. The ordinary permutation returns
// just names, and its slots belong to the shrinking vector of keys.
struct Deck {
    names: BTreeMap<String, (usize, usize)>,
    saved: Vec<String>,
    steps: Vec<String>,
    used: usize,
}

pub(super) fn retaining() -> bool {
    ACTIVE.with_borrow(|o| o.as_ref().is_some_and(|log| log.all))
}

pub(super) fn retained(keys: impl Iterator<Item = (String, usize)>, saved: Vec<String>) {
    ACTIVE.with_borrow_mut(|log| {
        let Some(log) = log else {
            return;
        };
        let names = keys
            .enumerate()
            .map(|(r, (k, i))| (k, (r, i)))
            .collect::<BTreeMap<_, _>>();
        assert_eq!(names.len(), saved.len());
        let deck = Deck {
            names,
            saved,
            steps: Vec::new(),
            used: 0,
        };
        assert!(log.deck.replace(deck).is_none());
    });
}

pub(super) fn step(n: usize, slot: usize, tape: &Tape) {
    ACTIVE.with_borrow_mut(|log| {
        // Only an actual table emission installs the deck. In particular
        // a provisional ranked scan that later fails contributes nothing.
        if let Some(d) = log.as_mut().and_then(|o| o.deck.as_mut()) {
            let (used, word, left) = (tape.used, tape.word, tape.left);
            d.used += used;
            d.steps.push(format!(
                r#""size":{n},"live":{slot},"used":{used},"word":{word},"left":{left}"#
            ));
        }
    });
}

// Compile and replay each graph independently, after the walk. Each
// check answers the single query. It cannot certify exhaustiveness.
fn graph(source: &str, claim: &str) -> String {
    let text = compile_proof(&Modules::default(), source, claim, 1_000_000).unwrap();
    let mut statement = Modules::default().statement(source, 1_000_000).unwrap();
    assert_eq!(statement.replay(&text).unwrap(), 1);
    quote(&text)
}

fn collect(
    source: &str,
    mode: &Walk,
    budget: usize,
    all: bool,
) -> Result<(Observed, String), String> {
    let source = if all {
        source.replace("%query ", "%query all ")
    } else {
        source.to_owned()
    };
    let mut kernel = Kernel::new(1_000_000);
    let mut parser = discovery::parser(&source)?;
    parser.run(&mut kernel, false)?;
    let (program, objects, _) = parser.into_program();
    let mut pool = kernel.pool().clone();
    assert!(ACTIVE
        .replace(Some(Observed {
            all,
            ..Observed::default()
        }))
        .is_none());
    let result = walk(
        mode,
        (&program, &objects),
        &program.queries[0],
        &mut pool,
        budget,
        !all,
        &mut kernel,
    );
    // Never publish a partial walk or reuse it for a later attempt.
    let observed = ACTIVE.take().unwrap();
    if result.is_err() {
        assert!(observed.draw.is_none() && observed.deck.is_none());
    }
    Ok((observed, result?.ok_or("expected a nonempty census")?))
}

fn sample(mode: &Walk, budget: usize) -> Result<String, String> {
    let (observed, selected) = collect(SOURCE, mode, budget, false)?;
    let (all, names) = collect(SOURCE, mode, budget, true)?;
    assert_eq!(observed.terminals, all.terminals);
    let mut deck = all.deck.ok_or("missing complete permutation")?;
    assert_eq!(deck.steps.len(), names.lines().count());
    let mut rng = Draw(mode.seed);
    let words: Vec<_> = (0..deck.used.div_ceil(64)).map(|_| rng.word()).collect();
    let mut order = String::new();
    for (name, step) in names.lines().zip(deck.steps) {
        let (rank, slot) = deck
            .names
            .remove(name)
            .ok_or("unexpected or repeated key")?;
        // The arrival ordinal stays fixed. A second swap_remove here
        // would invalidate the ordinal of the moved proof.
        let claim = std::mem::take(&mut deck.saved[slot]);
        let proof = graph(SOURCE, &claim);
        if !order.is_empty() {
            order.push(',');
        }
        write!(
            order,
            r#"{{{step},"rank":{rank},"slot":{slot},"name":{},"claim":{},"graph":{proof}}}"#,
            quote(name),
            quote(claim.trim_end())
        )
        .unwrap();
    }
    assert!(deck.names.is_empty() && deck.saved.iter().all(String::is_empty));
    let draw = observed.draw.ok_or("missing public draw")?;
    let mut text = format!(
        r#"{{"source":{},"claim":{},"selected":{},{draw},"allWords":{words:?},"order":[{order}],"terminals":["#,
        quote(SOURCE),
        quote(selected.trim_end()),
        graph(SOURCE, &selected)
    );
    for (i, term) in observed.terminals.iter().enumerate() {
        if i != 0 {
            text.push(',');
        }
        let graph = if term.answer == "no_answer\n" {
            "null".to_string()
        } else {
            graph(SOURCE, &term.answer)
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

// A ranked all-answers scan may choose any checked private completion.
// Compare each canonical graph only where the hidden field is unique.
fn ranked(mode: &Walk) -> Result<(), String> {
    for bound in [1, 2] {
        let source = format!(
            "p : int -> int -> type\n\
            c : (0 x h : int) ->
              lt -3 x -> lt x 3 -> lt -{bound} h -> lt h {bound} -> p x x\n\
            %query p X X"
        );
        let (fallback, order) = collect(&source, mode, 1_000_000, true)?;
        let deck = fallback.deck.unwrap();
        let all = source.replace("%query ", "%query all ");
        // No retained claim covers an exhaustive query, and a single
        // query cannot be discharged by concatenating certificates.
        let example = &deck.saved[0];
        let modules = Modules::default();
        assert!(modules.statement(&all, 1_000_000)?.replay(example).is_err());
        assert!(modules
            .statement(&source, 1_000_000)?
            .replay(&example.repeat(2))
            .is_err());
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(&all)?;
        parser.run(&mut k, false)?;
        let program = parser.into_program().0;
        let q = &program.queries[0];
        let mut pool = k.pool().clone();
        let solver::Census::Ranked(mut plan) =
            solver::census_plan(&program, q, &mut pool, false, Some((&k, 1_000_000)))
        else {
            return Err("expected a ranked rectangle".into());
        };
        let mut claims = Vec::new();
        let issued = answers::all(
            &mut k,
            q,
            &program,
            &mut pool,
            mode.seed,
            plan.size(),
            |pool, i, expected| {
                let (claim, _) = plan.row(&program, q, pool, i, expected)?;
                claims.push(claim.clone());
                Ok(claim)
            },
        )?;
        assert_eq!(issued.as_deref(), Some(order.as_str()));
        assert_eq!(claims.len(), deck.saved.len());
        for (name, claim) in order.lines().zip(claims) {
            let (_, slot) = deck.names[name];
            let direct = graph(&source, &claim);
            let retained = graph(&source, &deck.saved[slot]);
            if bound == 1 {
                assert_eq!(direct, retained);
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "compare committed range decisions and LF selections with Lean"]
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
            if !cold && mode.weights.is_empty() {
                ranked(&mode)?;
            }
            for all in [false, true] {
                assert!(collect(SOURCE, &mode, 1, all).is_err());
            }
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

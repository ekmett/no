//! Pass the immediate output of Kernel::data_step to the Lean graph
//! reader, before further beta, projection or arithmetic reductions.
use super::*;
use crate::lf_parse::{events, Modules, Parser, Scope};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

const BUDGET: usize = 100_000;

enum Alternative<'a> {
    Witness(&'a str),
    Partial,
    Normal,
}

fn graph(k: &mut Kernel, ty: Id, t: Id) -> Result<String, String> {
    let mut g = evidence::Graph::new(&Scope::default());
    let goal = g.root(k, ty)?;
    let value = g.root(k, t)?;
    writeln!(g.text, "bind use {goal} {value}").unwrap();
    Ok(g.text)
}

fn probe(
    input: &mut String,
    signature: &str,
    lhs: &str,
    expected: &str,
    alternatives: &[Alternative<'_>],
) -> Result<(), String> {
    let modules = Modules::default();
    let source = format!("{signature} %synth use : nat.");
    let mut claim = modules.statement(&source, BUDGET)?;
    let before = claim.compile_proof(&format!("use = {lhs}."))?;
    let rows = events::run(&modules, &source, &before, None, BUDGET)?;

    let mut k = Kernel::new(BUDGET);
    let mut parser = Parser::new(signature)?;
    parser.run(&mut k, false)?;
    let mut reader = evidence::Reader::new(
        before.strip_prefix(evidence::HEADER).unwrap(),
        &Scope::default(),
    );
    let (ty, original) = reader.judgment(&mut k)?;
    k.check_closed(original, ty, true)?;
    let App(f, h) = k.node(original) else {
        return Err("expected a saturated case".into());
    };
    let prefix = k.whnf(f)?;
    let raw = k.data_step(prefix, h)?.ok_or("missing method")?;
    let after = graph(&mut k, ty, raw)?;
    let answer = parser.witness(&mut k, "use", ty, &format!("use = {expected}."))?;
    let normal = k.normal(original, ty, true)?.term;
    assert!(k.equal(original, answer)? && k.syntax_equal(raw, answer)?);
    assert!(k.syntax_equal(normal, answer)?);
    for alternative in alternatives {
        let other = match alternative {
            Alternative::Witness(body) => {
                // Neutral handlers retain enough information for replay.
                assert_eq!(after, graph(&mut k, ty, answer)?);
                assert_eq!(claim.replay(&after)?, 1);
                let term = parser.witness(&mut k, "use", ty, &format!("use = {body}."))?;
                let candidate = graph(&mut k, ty, term)?;
                assert_eq!(claim.replay(&candidate)?, 1);
                candidate
            }
            Alternative::Partial => {
                let App(prefix, _) = k.node(raw) else {
                    return Err("expected a final field".into());
                };
                let short = graph(&mut k, ty, prefix)?;
                assert!(claim.replay(&short).is_err());
                short
            }
            // A projected inline pair can lose an annotation. Even its
            // correct normal form must fail as a one-step output.
            Alternative::Normal => graph(&mut k, ty, normal)?,
        };
        assert_ne!(after, other);
        write!(input, "{source}\n\n{before}\n{rows}\n{after}\n{other}\n").unwrap();
    }
    Ok(())
}

#[test]
#[ignore = "compare ordinary case steps with independent Lean graph judgments"]
fn case_steps() -> Result<(), String> {
    use Alternative::*;

    let mut input = String::new();
    // Swapping these two fields preserves typing but changes the result.
    let one = "%data only : type where two : nat -o nat -o only. %end. h : nat -o nat -o nat.";
    probe(
        &mut input,
        one,
        "only_case {nat} (two 4 3) h",
        "h 4 3",
        &[Witness("h 3 4")],
    )?;
    let choices = "%data marker : type where mark : marker. %end.
        %data choice : type where red : choice. green : choice. blue : choice. %end.
        h : nat & (nat & nat).";
    for (ctor, result, other) in [
        ("red", "fst h", "fst (snd h)"),
        ("green", "fst (snd h)", "snd (snd h)"),
        ("blue", "snd (snd h)", "fst h"),
    ] {
        probe(
            &mut input,
            choices,
            &format!("choice_case {{nat}} {ctor} h"),
            result,
            &[Witness(other)],
        )?;
    }
    let pack = "%data pack : type where box : pi (0 a : type). a -o pack. %end.
        openBox : pi (0 a : type). a -o nat.";
    probe(
        &mut input,
        pack,
        "pack_case {nat} (box nat 7) openBox",
        "openBox nat 7",
        &[Witness("openBox nat 8")],
    )?;
    // Named values keep this graph in Core. The identity checks at both
    // grades, so even swapping the erased types or changing just one
    // arrow grade gives a well-typed but incorrect immediate reduct.
    let parcel = "x : nat. y : nat. %data parcel : type where
        seal : pi (0 r s : type). r -o nat -> nat -o parcel. empty : parcel. %end.
        h : (pi (0 r s : type). r -o nat -> nat -o nat) & nat.";
    probe(
        &mut input,
        parcel,
        "parcel_case {nat} (seal (nat -o nat) (nat -> nat) (n => n) x y) h",
        "fst h (nat -o nat) (nat -> nat) (n => n) x y",
        &[
            Witness("fst h (nat -> nat) (nat -o nat) (n => n) x y"),
            Witness("fst h (nat -> nat) (nat -> nat) (n => n) x y"),
            Witness("fst h (nat -o nat) (nat -> nat) (n => n) y x"),
            Partial,
        ],
    )?;
    let packet = "%data packet : nat -> type where
      send : pi (0 i : nat). (nat -o nat) -> (nat -o nat) -o packet (add i 1).
      none : packet 0. %end.";
    let subject = "(send 1 (n => n) (m => m))";
    let handler = "<i f g => f (g 4), 0>";
    for index in ["add 1 1", "2", "mul 1 2"] {
        probe(
            &mut input,
            packet,
            &format!("packet_case {{nat}} {{{index}}} {subject} {handler}"),
            "4",
            &[Normal],
        )?;
    }
    let mut child = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "CaseMethodCases.lean",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
    Ok(())
}

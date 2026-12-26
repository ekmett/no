use super::*;
use crate::decoder::Mode;
use crate::lf_parse::{replay, Signature};

fn paid(text: &str, depth: Depth, bits: &str, steps: usize) -> Result<String, String> {
    let mut k = Kernel::new(crate::DEFAULT_STEPS);
    let mut p = crate::discovery::parser(text)?;
    let (name, ty) = p.synthesis_goal(&mut k, Signature::General)?;
    let mode = Walk {
        mode: Mode::Address(bits.into()),
        finite: false,
        weights: Default::default(),
        seed: 0,
        adaptive: false,
        mutate: false,
        log: false,
        cold: false,
    };
    walk(
        &mut k,
        p.candidates(),
        (&name, ty),
        &mode,
        steps,
        false,
        depth,
    )
}

// There is exactly one head at each unfinished node. Exhaustion reaches
// the cutoff without handing a deep proof to the kernel for rechecking.
fn forced_paths() -> Result<(), String> {
    let depth = Depth(crate::lf::MAX_CHECK_DEPTH);
    let fuel = crate::DEFAULT_STEPS;
    let proof = "a : type\nnext : a -o a\n%synth go : a";
    let witness = "a : type\nnext : a -o a\np : a -> type\nr : type\n\
        mk : (0 x : a) -> p x -o r\n%synth go : r";
    for src in [proof, witness] {
        assert_eq!(paid(src, depth, "-", fuel)?, "- [0/1, 1/1) unresolved\n");
        assert_eq!(paid(src, depth, "-", 1)?, "- [0/1, 1/1) budget_exhausted\n");
    }
    let dead = "a : type\nb : type\nwrong : b -o b\n%synth go : a";
    assert_eq!(paid(dead, Depth(0), "-", fuel)?, "- [0/1, 1/1) no_answer\n");

    let mut k = Kernel::new(fuel);
    crate::discovery::parser("a : type\nseed : a\nnext : a -o a")?.run(&mut k, false)?;
    let mut term = k.lookup("seed")?;
    let next = k.lookup("next")?;
    for _ in 0..crate::lf::MAX_CHECK_DEPTH - 1 {
        term = k.push(App(next, term));
    }
    assert_eq!(
        display(&mut k, term)?.matches("next").count(),
        crate::lf::MAX_CHECK_DEPTH - 1
    );
    Ok(())
}

#[test]
fn forced_paths_use_heap_frames() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(forced_paths)
        .unwrap()
        .join()
        .unwrap()
        .unwrap();
}

fn ordinary(text: &str, depth: Depth, fuel: usize) -> Result<(String, usize), String> {
    let mut k = Kernel::new(crate::DEFAULT_STEPS);
    let mut p = crate::discovery::parser(text)?;
    let (_, ty) = p.synthesis_goal(&mut k, Signature::General)?;
    let mut left = fuel;
    let answer = k.trial(&mut left, |k| {
        let before = k.push(Decide);
        match search(k, p.candidates(), ty, depth) {
            Ok(answer) => Ok(answer.text),
            Err(reason) => {
                assert_eq!(k.push(Decide), before + 1);
                Ok(reason)
            }
        }
    })?;
    Ok((answer, fuel - left))
}

#[test]
fn deepen_after_rejected_continuations() -> Result<(), String> {
    let goal = "a : type\nseed : a\nnext : a -o a\np : a -> type\nr : type\n\
        pb : p (next (next (next (next seed))))\n\
        mk : (0 x : a) -> p x -o r\n%synth go : r";
    let old = Depth::default();
    let deeper = Depth(5);
    let fuel = crate::DEFAULT_STEPS;
    let (miss, spent) = ordinary(goal, old, fuel)?;
    assert!(miss.starts_with("unresolved"));
    let (term, total) = ordinary(goal, deeper, fuel)?;
    assert_eq!(term, "mk (next (next (next (next seed)))) pb");
    assert!(total > spent);
    assert_eq!(ordinary(goal, deeper, total - 1)?.0, "budget_exhausted\n");
    assert_eq!(ordinary(goal, deeper, total + 1)?.0, term);
    assert!(paid(goal, old, "1111", fuel)?.ends_with(" no_answer\n"));
    assert!(paid(goal, deeper, "1111", fuel)?.ends_with(&format!(" go = {term}\n")));
    let short = goal.replace("next seed", "seed");
    assert_eq!(
        ordinary(&short, old, fuel)?,
        ordinary(&short, deeper, fuel)?
    );
    Ok(())
}

#[test]
fn deepening_preserves_a_local_given() -> Result<(), String> {
    let text = "%use foundation\n%class action a where\n  seed : a\n  step : a -o a\n\
        %synth go : {0 a : type, w d : action a}. refine a (x => eq a x (step (step (step (step seed)))))";
    let fuel = crate::DEFAULT_STEPS;
    assert!(ordinary(text, Depth::default(), fuel)?
        .0
        .starts_with("unresolved"));
    let (term, _) = ordinary(text, Depth(5), fuel)?;
    assert!(term.contains("step (step (step (step seed)))"));
    assert!(paid(text, Depth(5), "011110", fuel)?.ends_with(&format!(" go = {term}\n")));
    Ok(())
}

#[test]
fn depth_selects_one_fixed_paid_tree() -> Result<(), String> {
    let text = "a : type\nstop : a\nagain : a -o a\n%synth go : a";
    let fuel = crate::DEFAULT_STEPS;
    let old = paid(text, Depth::default(), "11111", fuel)?;
    assert!(old.starts_with("1111 [15/16, 16/16) go = "));
    assert!(paid(text, Depth(5), "1111", fuel)?.ends_with(" need_bit 2\n"));
    let deep = paid(text, Depth(5), "11111", fuel)?;
    assert!(deep.starts_with("11111 [31/32, 32/32) go = "));
    assert_eq!(deep.matches("again").count(), 5);
    Ok(())
}

#[test]
fn ordinary_short_keeps_flexible_results_and_local_givens() -> Result<(), String> {
    let fuel = crate::DEFAULT_STEPS;
    for (f, target) in [
        ("value : token -o nat", "int"),
        ("alias : type = token -o answer\nvalue : alias", "answer"),
        ("value : {0 a : type}. a -o answer", "answer"),
        (
            "offer : type = token & (token -o answer)\n%apply offer = snd\nvalue : offer",
            "answer",
        ),
    ] {
        let text = format!("token : type\nz : token\nanswer : type\n{f}\n%synth go : {target}");
        let mut parser = crate::discovery::parser(&text)?;
        crate::discovery::run(&mut parser, &mut Kernel::new(fuel), false, Some(Depth(0)))?;
        assert_eq!(parser.certificates, "go = value z\n");
    }
    let given = "token : type\n%class action a where\n  step : token -o token -o a\n\
        %synth go : {0 a : type, w d : action a}. token -o token -o a";
    let term = ordinary(given, Depth(0), fuel)?.0;
    assert!(term.split_whitespace().any(|word| word == "step"));
    let proof = format!("go = {term}\n");
    assert_eq!(replay(&Default::default(), given, &proof, fuel)?, 1);
    Ok(())
}

#[test]
fn short_indexed_premises_keep_widening_and_void() -> Result<(), String> {
    let depth = Depth::default();
    let fuel = crate::DEFAULT_STEPS;
    let prefix = "idx : type\ntoken : idx -> type\nresult : idx -> type\n";
    let elim = "elim : {0 n : idx} -> token n -o (0 p : idx -> type) ->";
    for (want, have) in [("int", "nat"), ("void", "void")] {
        let text = format!(
            "{prefix}{elim} {want} -o p n\n\
             %synth go : (0 n : idx) -> token n -o {have} -o result n"
        );
        let term = ordinary(&text, depth, fuel)?.0;
        let proof = format!("go = {term}\n");
        assert_eq!(replay(&Default::default(), &text, &proof, fuel)?, 1);
        assert_eq!(
            paid(&text, depth, "-", fuel)?,
            format!("- [0/1, 1/1) {proof}")
        );
    }

    // Both values work, in declaration order. The natural uses an
    // inferred widening. Neither hit may bypass the decoder.
    let text = format!(
        "{prefix}small : nat\nlarge : int\n{elim} int -o p n\n\
         %synth go : (0 n : idx) -> token n -o result n"
    );
    assert_eq!(paid(&text, depth, "-", fuel)?, "- [0/1, 1/1) need_bit 2\n");
    let first = ordinary(&text, depth, fuel)?.0;
    for (i, name) in ["small", "large"].into_iter().enumerate() {
        let answer = paid(&text, depth, &i.to_string(), fuel)?;
        let interval = format!("{i} [{i}/2, {}/2) ", i + 1);
        let proof = answer.strip_prefix(&interval).expect("one half per choice");
        assert_eq!(proof.split_whitespace().last(), Some(name));
        assert_eq!(replay(&Default::default(), &text, proof, fuel)?, 1);
        if i == 0 {
            assert_eq!(proof, format!("go = {first}\n"));
        }
    }
    Ok(())
}

#[test]
fn linear_retry_fuel_is_monotone() -> Result<(), String> {
    // fm consumes the b needed by finish. The alternative fr leaves a
    // shared suffix of independent a ports. Its feasibility work used to
    // depend on the residual fuel, so one extra tick could lose a proof.
    let suffix = "a -o ".repeat(8);
    let text = format!(
        "a : type\nb : type\nc : type\nz : type\nout : type\n\
        fm : b -o c\nfr : z -o c\nfinish : c -o b -o {suffix}out\n\
        %synth go : b -o z -o {suffix}out"
    );
    let depth = Depth::default();
    let (answer, used) = ordinary(&text, depth, crate::DEFAULT_STEPS)?;
    assert!(answer.contains("finish (fr "));
    for left in [used - 1, used, used + 1, used + 2, 2 * used] {
        let (term, cost) = ordinary(&text, depth, left)?;
        if left <= used {
            assert_eq!(term, "budget_exhausted\n");
        } else {
            assert_eq!(term, answer);
            assert_eq!(cost, used);
        }
    }
    Ok(())
}

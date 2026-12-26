use super::*;
use crate::decoder::Mode;
use crate::lf_parse::Signature;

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

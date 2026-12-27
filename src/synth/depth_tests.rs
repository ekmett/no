use super::*;
use crate::decoder::{Mode, Walk};
use crate::lf_parse::replay;

fn paid(text: &str, depth: Depth, bits: &str, steps: usize) -> Result<String, String> {
    let mut k = Kernel::new(crate::DEFAULT_STEPS);
    let mut p = crate::discovery::parser(text)?;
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
    let output = crate::cli::Output::Decode {
        walk: mode,
        proof: None,
    };
    crate::discovery::entry(&mut p, &mut k, &output, true, false, Some(depth), steps)?
        .ok_or_else(|| "expected synthesis".into())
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
    let mut k = Kernel::new(fuel);
    let mut p = crate::discovery::parser(text)?;
    let answer = match crate::discovery::run(&mut p, &mut k, false, Some(depth)) {
        Ok(()) => p
            .certificates
            .trim()
            .split_once(" = ")
            .unwrap()
            .1
            .to_string(),
        Err(_) if k.remaining_steps() == 0 => "budget_exhausted\n".into(),
        Err(reason) => reason,
    };
    Ok((answer, fuel - k.remaining_steps()))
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
    // Changing the fixed tree can change its cost. A shallower proof
    // remains reachable at every sufficient depth.
    assert_eq!(
        ordinary(&short, old, fuel)?.0,
        ordinary(&short, deeper, fuel)?.0
    );
    Ok(())
}

#[test]
fn deepening_preserves_a_local_given() -> Result<(), String> {
    let text = "%use foundation\n%class action a where\n  seed : a\n  step : a -o a\n\
        %synth go : {0 a : type}, [action a]. refine a (x => eq a x (step (step (step (step seed)))))";
    let fuel = crate::DEFAULT_STEPS;
    assert!(ordinary(text, Depth::default(), fuel)?
        .0
        .starts_with("unresolved"));
    let (term, _) = ordinary(text, Depth(5), fuel)?;
    assert!(term.contains("step (step (step (step seed)))"));
    assert!(paid(text, Depth(5), "11110", fuel)?.ends_with(&format!(" go = {term}\n")));
    Ok(())
}

#[test]
fn depth_selects_one_fixed_paid_tree() -> Result<(), String> {
    let text = "a : type\nstop : a\nagain : a -o a\n%synth go : a";
    let fuel = crate::DEFAULT_STEPS;
    let old = paid(text, Depth::default(), "11111", fuel)?;
    assert!(old.starts_with("11111 [31/32, 32/32) go = "));
    assert!(paid(text, Depth(5), "11111", fuel)?.ends_with(" need_bit 2\n"));
    let deep = paid(text, Depth(5), "111111", fuel)?;
    assert!(deep.starts_with("111111 [63/64, 64/64) go = "));
    assert_eq!(deep.matches("again").count(), 6);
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
        %synth go : {0 a : type}, [action a]. token -o token -o a";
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

// Both the short-application probe and shared LF resolution can produce
// "pack witness". It owns a single leaf. Its sibling needs a nested
// derivation and leaves the same (empty) residual, so both must survive.
#[test]
fn shared_operands_and_short_spines_have_disjoint_addresses() -> Result<(), String> {
    let prefix = "a : type\ntoken : type -> type\npack : {0 t : type}. token t -o nat\n\
        witness : token a\nsource : type\nstart : source\nmore : source -o token a\n\
        higher : (a -o a) -o nat\n%synth chosen : nat\n";
    let fuel = crate::DEFAULT_STEPS;
    for (bits, interval, term) in [
        ("00", "[0/4, 1/4)", "pack witness"),
        ("01", "[1/4, 2/4)", "pack (more start)"),
        ("1", "[1/2, 2/2)", "higher (x => x)"),
    ] {
        let text =
            format!("{prefix}valid : nat -> type\nok : valid ({term})\ncheck : valid chosen = ok");
        let answer = format!("{bits} {interval} chosen = {term}\n");
        for src in [prefix, &text] {
            assert_eq!(paid(src, Depth::default(), bits, fuel)?, answer);
        }
        assert_eq!(ordinary(&text, Depth::default(), fuel)?.0, term);
        assert_eq!(
            replay(
                &Default::default(),
                &text,
                &format!("chosen = {term}\n"),
                fuel
            )?,
            1
        );
    }
    Ok(())
}

// Eta contraction changes the LF graph. A function at any telescope
// prefix and a lambda with the same behavior are separate leaves.
#[test]
fn neutral_and_introduced_functions_both_replay() -> Result<(), String> {
    let src = "a : type\nb : type\n%synth apply : (1 f : a -o b, 1 x : a) -> b";
    let fuel = crate::DEFAULT_STEPS;
    for (i, term) in ["f => f", "f x => f x"].into_iter().enumerate() {
        let proof = format!("apply = {term}\n");
        assert!(paid(src, Depth::default(), &i.to_string(), fuel)?.ends_with(&proof));
        assert_eq!(replay(&Default::default(), src, &proof, fuel)?, 1);
    }
    assert_eq!(ordinary(src, Depth::default(), fuel)?.0, "f x => f x");
    Ok(())
}

// Eligibility is a property of the reduced family at the current
// subgoal. Both paths need the same nested, inferred token argument.
#[test]
fn resolution_survives_aliases_and_open_premises() -> Result<(), String> {
    let prefix = "a : type\ntoken : type -> type\nsource : type\nmore : source -o token a\n\
        pack : {0 t : type}. token t -o nat\nhigher : (a -o a) -o nat\n";
    let fuel = crate::DEFAULT_STEPS;
    for (signature, ty, term) in [
        (
            "start : source\nalias : type = nat",
            "alias",
            "pack (more start)",
        ),
        ("", "source -o nat", "x => pack (more x)"),
        (
            "out : type\nwrap : nat -o out",
            "source -o out",
            "x => wrap (pack (more x))",
        ),
    ] {
        let text = format!(
            "{prefix}{signature}\n%synth chosen : {ty}\n\
            valid : ({ty}) -> type\nok : valid ({term})\nuse : valid chosen = ok"
        );
        let proof = format!("chosen = {term}\n");
        assert_eq!(replay(&Default::default(), &text, &proof, fuel)?, 1);
        assert_eq!(ordinary(&text, Depth::default(), fuel)?.0, term);
        assert_eq!(
            paid(&text, Depth::default(), "0", fuel)?,
            format!("0 [0/2, 1/2) {proof}")
        );
    }
    Ok(())
}

#[test]
fn later_operands_determine_earlier_binders() -> Result<(), String> {
    let prefix = "a : type\ntoken : type -> type\ntag : token a\nout : type\n";
    let fuel = crate::DEFAULT_STEPS;
    // A raw type marker cannot be a searchable local. The last field
    // determines the first binder, which then consumes its argument.
    let text = format!("{prefix}rule : {{0 t : type}}. (t -o a) -o token t -o out\n%synth r : out");
    let answer = ordinary(&text, Depth::default(), fuel)?.0;
    let proof = format!("r = {answer}\n");
    assert_eq!(replay(&Default::default(), &text, &proof, fuel)?, 1);
    assert_eq!(
        paid(&text, Depth::default(), "-", fuel)?,
        format!("- [0/1, 1/1) {proof}")
    );
    // The same permutation must apply when checking for overlap with a
    // short call, otherwise the first proof would appear twice.
    let text = format!(
        "{prefix}x : a\nrule : {{0 t : type}}. t -o token t -o out\n\
        higher : (a -o a) -o out\n%synth r : out"
    );
    assert_eq!(
        paid(&text, Depth::default(), "0", fuel)?,
        "0 [0/2, 1/2) r = rule x tag\n"
    );
    assert!(paid(&text, Depth::default(), "1", fuel)?.contains("r = higher "));
    Ok(())
}

#[test]
fn postponed_fields_reconstruct_in_declaration_order() -> Result<(), String> {
    let text = "a : type\nb : type\nleft : type -> type\nright : type -> type\n\
        l : left a\nr : right b\nout : type\n\
        rule : {0 t u : type}. (t -o a) -o (u -o b) -o left t -o right u -o out\n\
        %synth chosen : out";
    let fuel = crate::DEFAULT_STEPS;
    let proof = format!("chosen = {}\n", ordinary(text, Depth::default(), fuel)?.0);
    assert!(proof.ends_with(" l r\n"));
    assert_eq!(replay(&Default::default(), text, &proof, fuel)?, 1);
    let unknown = "out : type\nrule : {0 t : type}. (t -o t) -o out\n%synth chosen : out";
    assert_eq!(
        paid(unknown, Depth::default(), "-", fuel)?,
        "- [0/1, 1/1) unresolved\n"
    );
    Ok(())
}

#[test]
fn nested_resolution_spends_the_parent_height() -> Result<(), String> {
    let text = "a : type\ntoken : type -> type\nsource : type\nmore : source -o token a\n\
        pack : {0 t : type}. token t -o nat\nhigher : (a -o a) -o nat\n\
        out : type\nwrap : nat -o out\n%synth chosen : source -o out";
    let fuel = crate::DEFAULT_STEPS;
    assert!(ordinary(text, Depth(1), fuel)?.0.starts_with("unresolved"));
    assert_eq!(
        paid(text, Depth(1), "-", fuel)?,
        "- [0/1, 1/1) unresolved\n"
    );
    let term = "x => wrap (pack (more x))";
    assert_eq!(ordinary(text, Depth(2), fuel)?.0, term);
    assert_eq!(
        paid(text, Depth(2), "0", fuel)?,
        format!("0 [0/2, 1/2) chosen = {term}\n")
    );
    Ok(())
}

#[test]
fn unavailable_heads_do_not_split_a_depth_cutoff() -> Result<(), String> {
    let text = "a : type\ntoken : type -> type\nsource : type\n\
        r : source -> source -> source -> token a\n\
        s : source -> source -> source -> token a\n\
        pack : {0 t : type}. token t -> nat\nhigher : (a -o a) -o nat\n\
        %synth chosen : source -> nat";
    let fuel = crate::DEFAULT_STEPS;
    for (bits, head) in [("00", "r"), ("01", "s")] {
        assert_eq!(
            paid(text, Depth(1), bits, fuel)?,
            "0 [0/2, 1/2) unresolved\n"
        );
        let proof = format!("chosen = x => pack ({head} x x x)\n");
        assert!(paid(text, Depth(2), bits, fuel)?.ends_with(&proof));
        assert_eq!(replay(&Default::default(), text, &proof, fuel)?, 1);
    }
    Ok(())
}

#[test]
fn probe_and_replay_the_same_explicit_argument() -> Result<(), String> {
    let text = "out : type\nrule : {0 t : type}. (t -o t) -o out\n%synth chosen : out";
    let fuel = crate::DEFAULT_STEPS;
    let mut k = Kernel::new(fuel);
    let mut parser = crate::discovery::parser(text)?;
    let (_, goal) = parser.synthesis_goal(&mut k, crate::lf_parse::Signature::General)?;
    let rule = k.lookup("rule")?;
    let var = k.push(Var(0));
    let identity = k.lambda("x".into(), var);
    let pair = k.push(With(NAT, INT));
    let mut graphs = HashSet::new();
    for (ty, spelling) in [(NAT, "nat"), (INT, "int"), (pair, "(nat & int)")] {
        let head = k.push(App(rule, ty));
        let raw = k.push(App(head, identity));
        let mut written = HashSet::new();
        let mut s = Search::new(&mut k, parser.candidates(), &mut written);
        assert!(Target::Proof(goal).probe(&mut s, raw)?.is_none());
        s.written.insert(head);
        assert!(Target::Proof(goal).probe(&mut s, raw)?.is_some());
        let term = s.elaborate(raw, goal)?;
        s.k.check_closed(term, goal, true)?;
        let proof = format!("chosen = {}\n", s.display(raw)?);
        assert_eq!(proof, format!("chosen = rule {{{spelling}}} (x => x)\n"));
        let graph = crate::lf_parse::compile_proof(&Default::default(), text, &proof, fuel)?;
        assert_eq!(replay(&Default::default(), text, &graph, fuel)?, 1);
        assert!(graphs.insert(graph));
    }
    Ok(())
}

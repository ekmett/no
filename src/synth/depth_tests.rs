use super::*;
use crate::decoder::{Mode, Walk};
use crate::lf_parse::replay;

fn paid(text: &str, depth: Depth, bits: &str, steps: usize) -> Result<String, String> {
    decode(text, depth, Mode::Address(bits.into()), false, steps)
}

fn decode(
    text: &str,
    depth: Depth,
    mode: Mode,
    finite: bool,
    steps: usize,
) -> Result<String, String> {
    let mut k = Kernel::new(crate::DEFAULT_STEPS);
    let mut p = crate::discovery::parser(text)?;
    let mode = Walk {
        mode,
        finite,
        ..Walk::ordinary()
    };
    let output = crate::cli::Output::Decode {
        walk: mode,
        proof: None,
    };
    crate::discovery::entry(&mut p, &mut k, &output, true, None, Some(depth), steps)?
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
        pb : p (next (next (next (next (next seed)))))\n\
        mk : (0 x : a) -> p x -o r\n%synth go : r";
    let old = Depth::default();
    let deeper = Depth(5);
    let fuel = crate::DEFAULT_STEPS;
    let (miss, spent) = ordinary(goal, old, fuel)?;
    assert!(miss.starts_with("unresolved"));
    let (term, total) = ordinary(goal, deeper, fuel)?;
    assert_eq!(term, "mk (next (next (next (next (next seed))))) pb");
    assert!(total > spent);
    assert_eq!(ordinary(goal, deeper, total - 1)?.0, "budget_exhausted\n");
    assert_eq!(ordinary(goal, deeper, total + 1)?.0, term);
    assert!(paid(goal, old, "1111", fuel)?.ends_with(" no_answer\n"));
    assert!(paid(goal, deeper, "11111", fuel)?.ends_with(&format!(" go = {term}\n")));
    let short = goal.replace("next seed", "seed");
    let expected = "mk (next (next (next (next seed)))) pb";
    assert_eq!(ordinary(&short, old, fuel)?.0, expected);
    assert!(paid(&short, old, "1111", fuel)?.ends_with(&format!(" go = {expected}\n")));
    replay(
        &Default::default(),
        &short,
        &format!("go = {expected}\n"),
        fuel,
    )?;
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
        %synth go : {0 a : type}, [action a]. refine a (x => eq a x (step (step (step (step (step seed))))))";
    let fuel = crate::DEFAULT_STEPS;
    assert!(ordinary(text, Depth::default(), fuel)?
        .0
        .starts_with("unresolved"));
    let (term, _) = ordinary(text, Depth(5), fuel)?;
    assert!(term.contains("step (step (step (step (step seed))))"));
    assert!(paid(text, Depth(5), "11111", fuel)?.ends_with(&format!(" go = {term}\n")));
    let short = text.replace("step seed", "seed");
    let (term, _) = ordinary(&short, Depth::default(), fuel)?;
    assert!(term.contains("step (step (step (step seed)))"));
    assert!(paid(&short, Depth::default(), "1111", fuel)?.ends_with(&format!(" go = {term}\n")));
    replay(&Default::default(), &short, &format!("go = {term}\n"), fuel)?;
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
        let term = ordinary(&text, Depth(0), fuel)?.0;
        let proof = format!("go = {term}\n");
        assert_eq!(
            paid(&text, Depth(0), "-", fuel)?,
            format!("- [0/1, 1/1) {proof}")
        );
        let original = crate::lf_parse::compile_proof(&Default::default(), &text, &proof, fuel)?;
        let (graphs, _) = graph_rows(&text, depth)?;
        assert!(graphs.contains(&original));
        if want == "void" {
            // The source may also instantiate the erased parameter of
            // the Church encoding of void explicitly.
            assert_eq!(graphs.len(), 2);
        }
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
    let (reached, open) = replay_bodies(prefix, Depth(1), Some(12))?;
    assert!(open > 0);
    assert!(reached.contains_key(&checked(prefix, "0")?));
    let reached: HashSet<_> = reached
        .into_iter()
        .filter(|(_, rhs)| !rhs.bytes().all(|b| b.is_ascii_digit()))
        .map(|(graph, _)| graph)
        .collect();
    assert_eq!(reached.len(), 3);
    for term in ["pack witness", "pack (more start)", "higher (x => x)"] {
        let text =
            format!("{prefix}valid : nat -> type\nok : valid ({term})\ncheck : valid chosen = ok");
        assert!(reached.contains(&checked(prefix, term)?));
        let expected = checked(&text, term)?;
        assert_eq!(
            replay_rows(&text, Depth(1), Some(12))?.0,
            HashSet::from([expected.clone()])
        );
        assert_eq!(
            checked(&text, &ordinary(&text, Depth(1), fuel)?.0)?,
            expected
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
        let expected = checked(&text, term)?;
        assert_eq!(
            checked(&text, &ordinary(&text, Depth(2), fuel)?.0)?,
            expected
        );
        let (reached, open) = replay_rows(&text, Depth(2), (ty == "alias").then_some(12))?;
        assert!(open > 0);
        assert_eq!(reached, HashSet::from([expected]));
    }
    Ok(())
}

#[test]
fn later_operands_determine_earlier_binders() -> Result<(), String> {
    let prefix = "a : type\ntoken : type -> type\ntag : token a\nout : type\n";
    let fuel = crate::DEFAULT_STEPS;
    // A raw type marker cannot be a searchable local. The last field
    // determines the first binder, which then consumes its argument.
    let text =
        format!("{prefix}rule : {{0 t : type}}. (t -o a) -o token t -o out\n%synth chosen : out");
    let answer = ordinary(&text, Depth(1), fuel)?.0;
    assert_eq!(
        graphs(&text, Depth(1))?,
        HashSet::from([checked(&text, &answer)?])
    );
    // The same permutation must apply when checking for overlap with a
    // short call, otherwise the first proof would appear twice.
    let text = format!(
        "{prefix}x : a\nrule : {{0 t : type}}. t -o token t -o out\n\
         higher : (a -o a) -o out\n%synth chosen : out"
    );
    assert_eq!(
        graphs(&text, Depth(1))?,
        HashSet::from([
            checked(&text, "rule x tag")?,
            checked(&text, "higher (x => x)")?
        ])
    );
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
    let unknown =
        "out : type\nrule : {0 f : type -> type}. (f nat -o f nat) -o out\n%synth chosen : out";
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
    let expected = checked(text, term)?;
    assert_eq!(checked(text, &ordinary(text, Depth(2), fuel)?.0)?, expected);
    assert_eq!(graphs(text, Depth(2))?, HashSet::from([expected]));
    Ok(())
}

#[test]
fn unavailable_heads_do_not_split_a_depth_cutoff() -> Result<(), String> {
    for (sort, index) in [("nat", "0"), ("type", "a")] {
        let rule = format!("source -> source -> source -> token {index}");
        let with_one = format!(
            "a : type\ntoken : {sort} -> type\nsource : type\nr : {rule}\n\
            pack : {{0 t : {sort}}}. token t -> nat\nhigher : (a -o a) -o nat\n\
            %synth chosen : source -> nat"
        );
        let with_two = with_one.replace("pack :", &format!("s : {rule}\npack :"));
        let other = "x => higher (y => y)";
        let (one, one_open) = graph_rows(&with_one, Depth(1))?;
        let (two, two_open) = graph_rows(&with_two, Depth(1))?;
        // Adding an over-height producer neither creates a proof nor
        // subdivides a cutoff. The type case also has an open size tail.
        assert!(one_open > 0);
        assert_eq!(one_open, two_open);
        assert_eq!(one, HashSet::from([checked(&with_one, other)?]));
        assert_eq!(two, HashSet::from([checked(&with_two, other)?]));
        let (deeper, _) = graph_rows(&with_two, Depth(2))?;
        let mut expected = two;
        for head in ["r", "s"] {
            expected.insert(checked(&with_two, &format!("x => pack ({head} x x x)"))?);
        }
        assert_eq!(deeper, expected);
    }
    Ok(())
}

#[test]
fn erased_arguments_preserve_the_callers_resources() -> Result<(), String> {
    let base = "a:type\nb:type\nc:type\nf:a -o c\n";
    for (domain, ty, term) in [
        ("a", "a -o b", "x => take x x"),
        ("c", "a -o b", "x => take (f x) x"),
        ("a -o c", "a -o b", "x => take (y => f x) x"),
        ("a -o a", "a -o b", "x => take (y => x) x"),
        ("c", "(0 v:a) -> a -o b", "v x => take (f v) x"),
    ] {
        let src = format!("{base}take:(0 erased:{domain}) -> a -o b\n%synth chosen:{ty}");
        let graph = checked(&src, term)?;
        for height in [1, 2] {
            assert!(
                graph_rows(&src, Depth(height))?.0.contains(&graph),
                "{term} at {height}"
            );
        }
    }
    // An unrestricted operand has live demands even though it also
    // cannot consume a linear variable of the caller.
    let src = format!("{base}take:c -> a -o b\n%synth chosen:a -o b");
    assert!(checked(&src, "x => take (f x) x").is_err());
    assert!(ordinary(&src, Depth(2), crate::DEFAULT_STEPS)?
        .0
        .starts_with("unresolved"));
    Ok(())
}

// An eligible higher-order peer does not increase a direct rule's
// height. The last short application is available at the boundary.
#[test]
fn direct_premises_inherit_their_height() -> Result<(), String> {
    let text = "a : type\nb : type\nc : type\nu : type\nout : type\nsource : c\n\
        f : c -o b\ng : b -o a\nmake : a -o out\nmark : (u -o b) -o out\n%synth chosen : out";
    let fuel = crate::DEFAULT_STEPS;
    for depth in [Depth(0), Depth(1)] {
        assert!(ordinary(text, depth, fuel)?.0.starts_with("unresolved"));
        assert!(paid(text, depth, "0", fuel)?.ends_with(" unresolved\n"));
    }
    let term = "make (g (f source))";
    assert_eq!(ordinary(text, Depth(2), fuel)?.0, term);
    assert!(paid(text, Depth(2), "0", fuel)?.ends_with(&format!("chosen = {term}\n")));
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
        assert!(Target(goal).probe(&mut s, raw)?.is_none());
        s.written.insert(head);
        assert!(Target(goal).probe(&mut s, raw)?.is_some());
        let term = s.elaborate(raw, goal)?;
        s.k.check_closed(term, goal, true)?;
        let proof = format!("chosen = {}\n", s.display(raw)?);
        let graph = crate::lf_parse::compile_proof(&Default::default(), text, &proof, fuel)?;
        assert_eq!(
            graph,
            checked(text, &format!("rule {{{spelling}}} (other => other)"))?
        );
        assert_eq!(replay(&Default::default(), text, &graph, fuel)?, 1);
        assert!(graphs.insert(graph));
    }
    Ok(())
}

fn checked(src: &str, rhs: &str) -> Result<String, String> {
    crate::lf_parse::compile_proof(
        &Default::default(),
        src,
        &format!("chosen = {rhs}\n"),
        crate::DEFAULT_STEPS,
    )
}

// The discovery order, local binder names and concrete addresses can
// change. The measured obligations are distinct replayable proof graphs
// and a nonempty remainder for unsupported types.
fn graph_rows(src: &str, depth: Depth) -> Result<(HashSet<String>, usize), String> {
    replay_rows(src, depth, None)
}

fn replay_rows(
    src: &str,
    depth: Depth,
    bits: Option<usize>,
) -> Result<(HashSet<String>, usize), String> {
    let (bodies, open) = replay_bodies(src, depth, bits)?;
    Ok((bodies.into_keys().collect(), open))
}

// At a root scalar site there are infinitely many literals. Demand an
// explicit cutoff while checking every reached interval as before.
fn replay_bodies(
    src: &str,
    depth: Depth,
    bits: Option<usize>,
) -> Result<(std::collections::HashMap<String, String>, usize), String> {
    let fuel = crate::DEFAULT_STEPS;
    let rows = decode(src, depth, Mode::Tree(bits.unwrap_or(24)), true, fuel)?;
    let rows = if bits.is_some() {
        rows.strip_suffix("depth_exhausted\n")
            .expect("expected a live literal continuation")
    } else {
        &rows
    };
    let mut graphs = std::collections::HashMap::new();
    let mut open = 0;
    for row in rows.split_inclusive('\n') {
        if row.trim() == "unresolved" {
            open += 1;
            continue;
        }
        let (bits, range) = row.split_once(" [").expect("expected a bounded interval");
        let (_, proof) = range.split_once(") ").expect("expected a branch outcome");
        assert_eq!(
            decode(src, depth, Mode::Address(bits.into()), true, fuel)?,
            row
        );
        if proof.trim() == "unresolved" {
            open += 1;
            continue;
        }
        let graph = crate::lf_parse::compile_proof(&Default::default(), src, proof, fuel)?;
        let (_, rhs) = proof.trim().split_once(" = ").expect("expected a binding");
        assert!(
            graphs.insert(graph, rhs.to_owned()).is_none(),
            "duplicate proof at {row}"
        );
    }
    Ok((graphs, open))
}

fn graphs(src: &str, depth: Depth) -> Result<HashSet<String>, String> {
    let (graphs, open) = graph_rows(src, depth)?;
    assert!(open > 0);
    Ok(graphs)
}

#[test]
fn unconstrained_erased_types_keep_an_open_remainder() -> Result<(), String> {
    let src = "out : type\nrule : {0 t : type}. (t -o t) -o out\n%synth chosen : out";
    let reached = graphs(src, Depth(1))?;
    for ty in ["nat", "int", "out"] {
        assert!(reached.contains(&checked(src, &format!("rule {{{ty}}} (v => v)"))?));
    }
    Ok(())
}

#[test]
fn type_constructors_share_the_remaining_height() -> Result<(), String> {
    let src = "out : type\nfactory : {0 t : type}. out\n%synth chosen : out";
    assert!(graphs(src, Depth(0))?.is_empty());
    let atoms = graphs(src, Depth(1))?;
    let expanded = graphs(src, Depth(2))?;
    assert!(atoms.is_subset(&expanded));
    let n = atoms.len();
    assert_eq!(expanded.len(), n + n + 3 * n * n);
    for ty in ["not (nat)", "(nat & int)", "(int -o nat)", "(nat -> int)"] {
        let proof = checked(src, &format!("factory {{{ty}}}"))?;
        assert!(!atoms.contains(&proof) && expanded.contains(&proof));
    }
    // The remaining constructor can belong to either slot, never both.
    let pair = src.replace("0 t :", "0 t u :");
    let both = graphs(&pair, Depth(2))?;
    assert_eq!(both.len(), n * n + 2 * n * (expanded.len() - n));
    assert!(both.contains(&checked(&pair, "factory {not (nat)} {int}")?));
    assert!(both.contains(&checked(&pair, "factory {nat} {not (int)}")?));
    assert!(!both.contains(&checked(&pair, "factory {not (nat)} {not (int)}")?));
    Ok(())
}

#[test]
fn indexed_types_preserve_closed_choices_and_inferred_graphs() -> Result<(), String> {
    let prefix = "a : type\nx : a\ny : a\nout : type\n";
    let goal = "make : {0 t : type}. out\n%synth chosen : out";
    let old = format!("{prefix}{goal}");
    let src = format!("{prefix}p : a -> type\npair : a -> a -> type\n{goal}");
    let mut expected = graphs(&old, Depth(2))?;
    for term in ["make {p x}", "make {p y}"] {
        expected.insert(checked(&src, term)?);
    }
    // One spare step admits every unary application but no binary one.
    assert_eq!(graphs(&src, Depth(2))?, expected);

    let src = "a : type\nx : a\np : a -> type\nv : p x\nout : type\n\
               take : {0 t : type}. t -o out\n%synth chosen : out";
    let graph = checked(src, "take {p x} v")?;
    assert_eq!(graph, checked(src, "take v")?);
    // graph_rows rejects duplicate addresses for one checked graph.
    assert!(graphs(src, Depth(2))?.contains(&graph));
    Ok(())
}

#[test]
fn later_checks_choose_a_visible_type_at_the_original_scope() -> Result<(), String> {
    let prefix = "out : type\nrule : {0 t : type}. (t -o t) -o out\n";
    let fuel = crate::DEFAULT_STEPS;
    for (ty, term) in [
        ("out", "rule {int} (v => v)"),
        ("(0 a : type) -> out", "b => rule {b} (v => v)"),
    ] {
        let src = format!(
            "{prefix}%synth chosen : {ty}\nrequires : ({ty}) -> type\n\
            ok : requires ({term})\nlater : requires chosen = ok"
        );
        let expected = checked(&src, term)?;
        assert_eq!(checked(&src, &ordinary(&src, Depth(1), fuel)?.0)?, expected);
        assert_eq!(graphs(&src, Depth(1))?, HashSet::from([expected]));
    }
    let forced = "out : type -> type\nrule : {0 t u : type}. out t\n%synth chosen : out int";
    let answers = graphs(forced, Depth(1))?;
    for ty in ["int", "nat"] {
        assert!(answers.contains(&checked(forced, &format!("rule {{int}} {{{ty}}}"))?));
    }
    Ok(())
}

#[test]
fn implicit_replay_requires_a_reachable_identical_graph() -> Result<(), String> {
    // A later operand determines the first callback's parameter.
    // Both callbacks are checked in reverse but emitted in order.
    let src =
        "p : type -> type\nz : type\nout : type\nl : z\nr : z\npLeft : p nat\npRight : p nat\n\
        rule : {0 t : type}. (t -> z) -o (z -> p t) -o out\n%synth chosen : out";
    let mut expected = HashSet::new();
    for left in ["l", "r"] {
        for right in ["pLeft", "pRight"] {
            let inferred = checked(src, &format!("rule (a => {left}) (b => {right})"))?;
            let explicit = checked(src, &format!("rule {{nat}} (i => {left}) (j => {right})"))?;
            assert_eq!(inferred, explicit);
            expected.insert(inferred);
        }
    }
    assert_eq!(graphs(src, Depth(1))?, expected);
    let other = "p : type -> type\nz : type\nout : type\nvalue : z\n\
        rule : {0 t : type}. (p t -> z) -o out\n%synth chosen : out";
    let reached = graphs(other, Depth(1))?;
    for ty in ["nat", "int"] {
        assert!(reached.contains(&checked(other, &format!("rule {{{ty}}} (v => value)"))?));
    }
    Ok(())
}

#[test]
fn later_free_slot_retains_the_required_earlier_argument() -> Result<(), String> {
    let src = "item : type\ntoken : type -> type\nx : token item\n\
        read : {0 a b : type}. token a -o nat\n%synth use : nat";
    let fuel = crate::DEFAULT_STEPS;
    let answer = ordinary(src, Depth(1), fuel)?.0;
    let (leaves, _) = replay_rows(src, Depth(1), Some(12))?;
    for rhs in [answer.as_str(), "read {item} {int} x"] {
        let graph = crate::lf_parse::compile_proof(
            &Default::default(),
            src,
            &format!("use = {rhs}\n"),
            fuel,
        )?;
        assert!(leaves.contains(&graph));
    }
    assert_eq!(
        replay(&Default::default(), src, &format!("use = {answer}\n"), fuel)?,
        1
    );
    Ok(())
}

// The domain tag t says where an index can come from. It is the
// producer, not the occurrence of t, that determines the actual index.
#[test]
fn rigid_domains_distinguish_fixed_and_polymorphic_producers() -> Result<(), String> {
    let prefix = "a : type\ntag : type -> type\nout : type\n";
    let goal = "rule : {0 t : type}. tag t -o out\n%synth chosen : out";
    let fuel = crate::DEFAULT_STEPS;
    for fixed in ["w : tag a", "alias : type = tag a\nw : alias"] {
        let text = format!("{prefix}{fixed}\n{goal}");
        assert_eq!(
            paid(&text, Depth(1), "-", fuel)?,
            "- [0/1, 1/1) chosen = rule w\n"
        );
    }
    for phantom in [
        "w : {0 s : type}. tag s",
        "wrap : type -> type = s => tag s\nw : {0 s : type}. wrap s",
    ] {
        let text = format!("{prefix}{phantom}\nfixed : tag a\n{goal}");
        let reached = graphs(&text, Depth(1))?;
        assert!(reached.contains(&checked(&text, "rule fixed")?));
        for t in ["nat", "int", "a"] {
            assert!(reached.contains(&checked(&text, &format!("rule {{{t}}} w"))?));
        }
    }
    Ok(())
}

#[test]
fn product_goals_keep_implicit_slots_in_unapplied_results() -> Result<(), String> {
    let base = "key : type\ndone : key -> type\n";
    let implicit = "{0 k : key} -> done k";
    let explicit = "(0 k : key) -> done k";
    for (head, goal, term) in [
        (implicit, explicit, "k => post {k}"),
        (explicit, implicit, "k => post k"),
    ] {
        let src = format!("{base}post : {head}\n%synth chosen : {goal}");
        let bare = checked(&src, "post")?;
        let expanded = checked(&src, term)?;
        assert_ne!(bare, expanded);
        for depth in [Depth(0), Depth::default()] {
            let (paths, _) = graph_rows(&src, depth)?;
            assert!(paths.contains(&bare));
            let winner = ordinary(&src, depth, crate::DEFAULT_STEPS)?.0;
            assert!(paths.contains(&checked(&src, &winner)?));
            if depth != Depth(0) || head == implicit {
                assert!(paths.contains(&expanded));
            }
        }
    }

    // A preceding argument may have been written or inferred.
    let partial = format!(
        "{base}prefix : type\nv : prefix\npost : prefix -o {implicit}\n%synth chosen : {explicit}"
    );
    let inferred = "t : type -> type\nentry : {0 a : type, 0 i : a} -> t a\n\
        %synth chosen : (0 i : nat) -> t nat";
    for (src, body) in [(partial.as_str(), "post v"), (inferred, "entry {nat}")] {
        let graph = checked(src, body)?;
        assert!(graph_rows(src, Depth(0))?.0.contains(&graph));
    }
    let found = ordinary(inferred, Depth(0), crate::DEFAULT_STEPS)?.0;
    assert_eq!(
        checked(inferred, &found)?,
        checked(inferred, "entry {nat}")?
    );

    // A braced callback needs its inferred prefix. Here the prefix
    // itself contains an application with an inferred implicit type.
    let nested = "u : type\nx : u\np : {0 a : type}. a -> type\ntag : type -> type\n\
        lift : {0 a : type}, {0 r : a -o a}. tag a\n%synth chosen : tag (p x)";
    let proof = checked(nested, "lift {p x} {i => i}")?;
    assert!(graph_rows(nested, Depth(1))?.0.contains(&proof));

    let reject = "a : type\nb : type\nr : type\npost : {0 x : a} -> r\n";
    for ty in ["(0 x : b) -> r", "(1 x : a) -> r"] {
        let source = format!("{reject}%synth chosen : {ty}");
        assert!(checked(&source, "post").is_err());
        // A braced operand may need one backward step to reject.
        assert!(matches!(
            paid(&source, Depth(0), "-", crate::DEFAULT_STEPS)?.as_str(),
            "- [0/1, 1/1) no_answer\n" | "- [0/1, 1/1) unresolved\n"
        ));
        assert_eq!(
            paid(&source, Depth(1), "-", crate::DEFAULT_STEPS)?,
            "- [0/1, 1/1) no_answer\n"
        );
    }
    Ok(())
}

#[test]
fn erased_choices_do_not_make_product_carriers() -> Result<(), String> {
    let src = "a : type\nb : type\nc : type\ny : b\nz : c\n\
        %class clock t where\n  pulse : t -o t\n\
        %instance clock a where\n  pulse x = x\n\
        result : type\ntake : (0 p : b & c) -> b -o result\n%synth chosen : b -o result";
    let (paths, open) = graph_rows(src, Depth(2))?;
    assert_eq!(open, 0);
    assert_eq!(
        paths,
        HashSet::from([
            checked(src, "x => take <x,z> x")?,
            checked(src, "x => take <y,z> x")?
        ])
    );
    // A method can still return a pair when its carrier is an atom.
    let returns_pair = "a : type\nz : a\n%class clock t where\n  twice : t -o t & t\n\
        %instance clock a where\n  twice x = <x,x>\n%synth chosen : a & a";
    assert!(graph_rows(returns_pair, Depth(1))?
        .0
        .contains(&checked(returns_pair, "twice z")?));
    Ok(())
}

#[test]
fn rigid_locals_keep_their_level_and_class_methods_keep_their_arity() -> Result<(), String> {
    let class = "%class clock t where\n  pulse : t -o t\n";
    for (ty, answer) in [
        ("(0 a : type, 1 x : a, 0 b : type) -> a", "a x b => x"),
        (
            "(0 a : type, 1 f : a -o a, 0 b : type, 1 x : a) -> a",
            "a f b x => f x",
        ),
        (
            "(0 a : type, 1 o : a & a, 0 b : type) -> a",
            "a o b => snd o",
        ),
    ] {
        let src = format!("%synth chosen : {ty}");
        let expected = checked(&src, answer)?;
        let plain = graph_rows(&src, Depth(0))?.0;
        assert!(plain.contains(&expected));
        let with_class = format!("{class}{src}");
        assert_eq!(graph_rows(&with_class, Depth(0))?.0, plain);
    }
    let local = format!("{class}%synth chosen : {{0 a : type}}, [clock a]. a -o a");
    let alias = format!(
        "a:type\nb:type = a\n{class}%instance clock a where\n  pulse x = x\n%synth chosen : b -o b"
    );
    for (src, expanded) in [(&local, "a x => pulse x"), (&alias, "x => pulse x")] {
        let outputs = graph_rows(src, Depth(1))?.0;
        for spelling in ["pulse", expanded] {
            assert!(outputs.contains(&checked(src, spelling)?));
        }
    }
    Ok(())
}

#[test]
fn short_spines_survive_backward_matching() -> Result<(), String> {
    let read = "a:type\nb:type\ntoken:type -> type\nx:a\nf:token (a -o b)\n\
        read:{0 t:type}. token t -o t\n";
    let chain = "u0:type\nw0:b -o u0\nu1:type\nw1:u0 -o u1\nu2:type\nw2:u1 -o u2\n\
        u3:type\nw3:u2 -o u3\n";
    let fuel = crate::DEFAULT_STEPS;
    for (src,at,term) in [
        (format!("{read}%synth chosen:b"),0,"read f x"),
        ("item : type -> type\nv : item nat\nget : {0 t : type}. item t -o t\n%synth chosen : int".into(),0,"get v"),
        (format!("{read}{chain}%synth chosen:u3"),4,"w3 (w2 (w1 (w0 (read f x))))"),
        ("a:type\nb:type\ntake:(0 erased:a) -> a -o b\n%synth chosen:a -o b".into(),0,"x => take x x"),
        ("p:nat -> type\npick:(0 n:nat) -> p n\nz:nat=0\n%synth chosen:p 0".into(),0,"pick z"),
    ] {
        let expected = checked(&src,term)?;
        for depth in at..=at+2 {
            let (leaves,_) = replay_rows(&src,Depth(depth), src.ends_with("chosen : int").then_some(12))?;
            assert!(leaves.contains(&expected),"{term} at {depth}");
            let result = ordinary(&src,Depth(depth),fuel)?.0;
            assert!(leaves.contains(&checked(&src,&result)?));
        }
    }
    Ok(())
}

#[test]
fn a_rigid_preference_keeps_every_polymorphic_application() -> Result<(), String> {
    let src = "a:type\nb:type\nx:a\nident:{0 t:type}.t -o t\nf:a -o b\n%synth chosen:b";
    let direct = checked(src, "f x")?;
    let extended = checked(src, "ident f x")?;
    let (short, _) = graph_rows(src, Depth(0))?;
    assert!(short.contains(&extended));
    for n in [1, 2] {
        let (longer, _) = graph_rows(src, Depth(n))?;
        assert!(short.is_subset(&longer));
        let first = ordinary(src, Depth(n), crate::DEFAULT_STEPS)?.0;
        assert_eq!(checked(src, &first)?, direct);
    }
    Ok(())
}

#[test]
fn dependent_fields_share_proof_introductions() -> Result<(), String> {
    let cases = [
        ("p : lt 1 2 -> type\nyes : p decide\nuse : (0 e : lt 1 2) -> p e -o out\n%synth chosen : out",
         "use decide yes"),
        ("p : (a & a) -> type\nok : (0 v : a) -> p <v,v>\nuse : (1 w : a & a) -> p w -o out\n%synth chosen : a -o out",
         "v => use <v,v> (ok v)"),
        ("p : (a + b) -> type\nok : (0 v : a) -> p (inl v)\nuse : (0 e : a + b) -> p e -o a -o out\n%synth chosen : a -o out",
         "v => use (inl v) (ok v) v"),
        ("p : (a -o a) -> type\nok : p (v => v)\nuse : (0 e : a -o a) -> p e -o out\n%synth chosen : out",
         "use (v => v) ok"),
        ("x : a\ny : b\np : (a + b) -> type\nno : not (p (inr y))\n%synth chosen : not ((0 w : a + b) -> p w)",
         "counter (inr y) no"),
    ];
    for (input, expected) in cases {
        let src = format!("a : type\nb : type\nout : type\n{input}");
        let graph = checked(&src, expected)?;
        let (answer, _) = ordinary(&src, Depth::default(), crate::DEFAULT_STEPS)?;
        assert_eq!(checked(&src, &answer)?, graph, "{src}");
        assert!(
            graph_rows(&src, Depth::default())?.0.contains(&graph),
            "{src}"
        );
    }
    Ok(())
}

#[test]
fn a_later_check_selects_the_original_dependent_choice() -> Result<(), String> {
    let src = "a : type\nb : type\nx : a\ny : b\nout : type\nholds : (a + b) -> type\n\
        left : holds (inl x)\nright : holds (inr y)\n\
        join : (0 w : a + b) -> holds w -o out\n%synth chosen : out";
    let left = checked(src, "join (inl x) left")?;
    let right = checked(src, "join (inr y) right")?;
    let depth = Depth::default();
    let fuel = crate::DEFAULT_STEPS;
    let constrained = format!("{src}\nrequired : out -> type\nok : required (join (inr y) right)\nlaw : required chosen = ok");
    let row = decode(&constrained, depth, Mode::Tree(8), true, fuel)?;
    assert_eq!(row.lines().count(), 1);
    let bits = row.split_once(" [").unwrap().0;
    for input in [src, constrained.as_str()] {
        assert_eq!(
            decode(input, depth, Mode::Address(bits.into()), true, fuel)?,
            row
        );
    }
    assert_eq!(
        graph_rows(src, depth)?.0,
        HashSet::from([left, right.clone()])
    );
    assert_eq!(
        graph_rows(&constrained, depth)?.0,
        HashSet::from([right.clone()])
    );
    let (answer, _) = ordinary(&constrained, depth, fuel)?;
    assert_eq!(checked(&constrained, &answer)?, right);
    Ok(())
}

#[test]
fn nested_eliminator_consumes_the_remaining_height() -> Result<(), String> {
    let pre = "idx:type\ntoken:idx -> type\nresult:idx -> type\n\
        elim:{0 n:idx}. token n -o (0 p:idx -> type) -> p n\nout:type\n";
    let arg = "(0 n:idx) -> token n -o result n";
    let proof = "make (n t => elim t (i => result i))";
    for rule in [
        format!("(0 x:{arg}) -> out"),
        format!("({arg}) -o out"),
        format!("({arg}) -> out"),
    ] {
        let src = format!("{pre}make : {rule}\n%synth chosen:out");
        let graph = checked(&src, proof)?;
        let fuel = crate::DEFAULT_STEPS;
        assert!(ordinary(&src, Depth(1), fuel)?.0.starts_with("unresolved"));
        assert_eq!(checked(&src, &ordinary(&src, Depth(2), fuel)?.0)?, graph);
        assert!(graph_rows(&src, Depth(2))?.0.contains(&graph));
    }
    Ok(())
}

#[test]
fn indexed_arguments_keep_their_continuations() -> Result<(), String> {
    let pre = "idx:type\ntoken:idx -> type\nresult:idx -> type\n\
        elim:{0 n:idx}. token n -o (0 p:idx -> type) -> p n\nout:type\n";
    let arg = "(0 n:idx) -> token n -o result n";
    let f = "(n y => elim y (i => result i))";
    let dep = format!(
        "{pre}p:({arg}) -> type\nvalid:p {f}\nmake:(1 x:{arg}) -> p x -o out\n%synth chosen:out"
    );
    let ctr = format!("{pre}no:not out\n%synth chosen:not ((f:{arg}) -> out)");
    for (src, term) in [
        (dep, format!("make {f} valid")),
        (ctr, format!("counter {f} no")),
    ] {
        let graph = checked(&src, &term)?;
        assert!(ordinary(&src, Depth(1), crate::DEFAULT_STEPS)?
            .0
            .starts_with("unresolved"));
        assert!(graph_rows(&src, Depth(2))?.0.contains(&graph));
    }
    Ok(())
}

#[test]
fn indexed_overlap_compares_completed_graphs() -> Result<(), String> {
    let src="token:type -> type\nend:type\nz:end\nuse:{0 a:type}. token a -o (0 p:type -> type) -> end -o a\n\
        %synth chosen:(0 a b c:type) -> token a -o a";
    let (graphs, _) = graph_rows(src, Depth(2))?;
    for motive in ["i", "a", "b", "c"] {
        assert!(graphs.contains(&checked(
            src,
            &format!("a b c x => use x (i => {motive}) z")
        )?));
    }
    Ok(())
}

#[test]
fn indexed_subgoals_can_take_a_further_step() -> Result<(), String> {
    let src = "a:type\nb:type\nc:type\nz:a\nf:a -o b\ng:b -o c\n\
        idx:type\ntoken:idx -> type\nresult:idx -> type\n\
        elim:{0 n:idx}. token n -o (0 p:idx -> type) -> c -o p n\nout:type\n\
        make:((0 n:idx) -> token n -o result n) -o out\n%synth chosen:out";
    let graph = checked(src, "make (n x => elim x (i => result i) (g (f z)))")?;
    assert!(ordinary(src, Depth(2), crate::DEFAULT_STEPS)?
        .0
        .starts_with("unresolved"));
    assert!(graph_rows(src, Depth(3))?.0.contains(&graph));
    Ok(())
}

#[test]
fn indexed_motives_overlap_with_explicit_type_choices() -> Result<(), String> {
    let src = "token:type -> type -> type\n\
        use:{0 a b : type}. token a b -o (0 f:type -> type) -> b\n\
        %synth chosen:(0 a b:type) -> token a b -o b";
    let (graphs, _) = graph_rows(src, Depth(1))?;
    for value in ["i", "a", "b"] {
        assert!(graphs.contains(&checked(
            src,
            &format!("a b x => use {{a}} x (i => {value})")
        )?));
    }
    Ok(())
}

#[test]
fn an_eliminator_can_erase_its_input() -> Result<(), String> {
    let src = "idx:type\ntoken:idx -> type\nresult:idx -> type\n\
        elim:{0 n:idx}. (0 t:token n) -> (0 p:idx -> type) -> p n\n\
        out:type\nmake:((0 n:idx) -> (0 t:token n) -> result n) -o out\n%synth chosen:out";
    let graph = checked(src, "make (n x => elim x (i => result i))")?;
    assert!(graph_rows(src, Depth(2))?.0.contains(&graph));
    let live = src.replacen("(0 t:token n) ->", "token n -o", 1);
    let fuel = crate::DEFAULT_STEPS;
    assert_eq!(checked(src, &ordinary(src, Depth(2), fuel)?.0)?, graph);
    assert_eq!(
        decode(&live, Depth(2), Mode::Tree(8), true, fuel)?,
        "no_answer\n"
    );
    Ok(())
}

#[test]
fn progressive_search_charges_the_complete_path() -> Result<(), String> {
    let mut chain = String::from("t0:type\nz:t0\n");
    for i in 1..=15 {
        chain.push_str(&format!("t{i}:type\nstep{i}:t{} -o t{i}\n", i - 1));
    }
    let probe = |src: &str, fuel: usize, depth| -> Result<_, String> {
        let mut k = Kernel::new(fuel);
        let mut p = crate::discovery::parser(src)?;
        crate::discovery::run(&mut p, &mut k, false, depth)?;
        Ok((p.certificates, fuel - k.remaining_steps()))
    };
    let forced = format!("{chain}%synth chosen:t15");
    let max = Depth(crate::lf::MAX_CHECK_DEPTH);
    let fuel = crate::DEFAULT_STEPS;
    // On a forced path progressive search pays for exactly one pass.
    assert_eq!(
        probe(&forced, fuel, None)?,
        probe(&forced, fuel, Some(max))?
    );

    // Strictly finishing each shallow layer first would have to
    // revisit an exponentially growing set before reaching a proof.
    for i in 1..=15 {
        chain.push_str(&format!("other{i}:t{} -o t{i}\n", i - 1));
    }
    let src = format!("{chain}%synth chosen:t15");
    let (term, price) = probe(&src, fuel, None)?;
    assert_eq!(replay(&Default::default(), &src, &term, fuel)?, 1);
    assert!(probe(&src, price - 1, None).is_err());
    for allowance in [price + 1, price + 1024, 2 * fuel] {
        assert_eq!(probe(&src, allowance, None)?, (term.clone(), price));
    }
    Ok(())
}

#[test]
fn abstracting_an_index_preserves_shared_arguments() -> Result<(), String> {
    let height = 8192;
    let mut k = Kernel::new(crate::DEFAULT_STEPS);
    let add = k.lookup("add")?;
    let mut term = k.push(Var(2));
    for _ in 0..height {
        let partial = k.push(App(add, term));
        term = k.push(App(partial, term));
    }
    let mut written = HashSet::new();
    let source = Candidates {
        objects: &[],
        scope: &Default::default(),
    };
    let mut search = Search::new(&mut k, source, &mut written);
    for (index, expected) in [(2, 0), (1, 3)] {
        let before = search.k.remaining_steps();
        let mut body = search.abstract_index(term, index)?.unwrap();
        // Two applications per level, a single add and one free variable.
        assert_eq!(before - search.k.remaining_steps(), 2 * height + 2);
        for _ in 0..height {
            let App(partial, right) = search.k.node(body) else {
                panic!()
            };
            let App(f, left) = search.k.node(partial) else {
                panic!()
            };
            assert_eq!((f, left), (add, right));
            body = left;
        }
        assert!(matches!(search.k.node(body),Var(i) if i == expected));
    }
    let lambda = search.k.lambda("j".into(), term);
    assert_eq!(search.abstract_index(lambda, 2)?, None);
    search.k.charge(search.k.remaining_steps() - height);
    assert_eq!(
        search.abstract_index(term, 2).unwrap_err(),
        "LF step budget exhausted"
    );
    Ok(())
}

#[test]
fn an_index_motive_shifts_both_outer_and_inner_locals() -> Result<(), String> {
    let src =
        "idx:type\njoin:idx -> idx -> idx\ntoken:idx -> type\nresult:idx -> idx -> idx -> type\n\
        elim:{0 n:idx}. token n -o (0 p:idx -> type) -> p n\n\
        %synth chosen:(0 a n b:idx) -> token n -o result (join a n) (join n b) b";
    let expected = checked(
        src,
        "a n b x => elim x (i => result (join a i) (join i b) b)",
    )?;
    let depth = Depth::default();
    let (term, _) = ordinary(src, depth, crate::DEFAULT_STEPS)?;
    assert_eq!(checked(src, &term)?, expected);
    assert!(graph_rows(src, depth)?.0.contains(&expected));
    Ok(())
}

#[test]
fn literal_support_distinguishes_values_and_proofs() -> Result<(), String> {
    // Both arguments are checked in declaration order. A repeated wide
    // number and different spellings of 37 still contribute one leaf each.
    let wide = format!("1{}", "0".repeat(90));
    let prefix = format!("p : nat -> nat -> type\nf : p 37 {wide}\ng : p {wide} 037\n");
    let src = format!("{prefix}%synth chosen : nat");
    assert_eq!(ordinary(&src, Depth(0), crate::DEFAULT_STEPS)?.0, "37");
    let src = format!("{prefix}alias : nat = add 30 7\n%synth chosen : int");
    let expected = ["alias", "37", &wide]
        .into_iter()
        .map(|body| checked(&src, body))
        .collect::<Result<HashSet<_>, _>>()?;
    assert_eq!(expected.len(), 3);
    let (leaves, _) = replay_rows(&src, Depth(0), Some(8))?;
    assert!(expected.is_subset(&leaves));
    assert!(leaves.contains(&checked(&src, "0")?));
    assert!(leaves.contains(&checked(&src, "-0")?));
    Ok(())
}

#[test]
fn literal_support_uses_the_whole_continuation() -> Result<(), String> {
    let fuel = crate::DEFAULT_STEPS;
    let facts = "p : nat -> type\na : p 9\nb : p 37\nc : p 37\nq : nat -> type\nonly : q 37\n";
    for tail in [
        "%query p n\n%query q n",
        "%synth matched : p n\n%synth required : q n",
    ] {
        let src = format!("{facts}%synth n : nat\n{tail}");
        use crate::cli::{Output, ProofFormat};
        let prove = |output| -> Result<String, String> {
            let mut parser = crate::discovery::parser(&src)?;
            crate::discovery::entry(
                &mut parser,
                &mut Kernel::new(fuel),
                &output,
                true,
                None,
                Some(Depth(0)),
                fuel,
            )?
            .ok_or_else(|| "expected a checked sequence".into())
        };
        let text = prove(Output::Proof(ProofFormat::Text))?;
        assert!(text.starts_with("n = 37\n"), "{text}");
        assert_eq!(replay(&Default::default(), &src, &text, fuel)?, 3);
        // Two different proofs of p 37 remain after the q constraint.
        let rows = decode(&src, Depth(0), Mode::Tree(8), true, fuel)?;
        let mut accepted = HashSet::new();
        for bits in rows
            .lines()
            .filter_map(|line| line.split_once(" [0b").map(|(b, _)| b))
        {
            let walk = Walk {
                mode: Mode::Address(bits.into()),
                finite: true,
                ..Walk::ordinary()
            };
            let text = prove(Output::Decode {
                walk,
                proof: Some(ProofFormat::Text),
            })?;
            let graph = crate::lf_parse::compile_proof(&Default::default(), &src, &text, fuel)?;
            assert!(accepted.insert(graph));
        }
        assert_eq!(accepted.len(), 2);
    }
    Ok(())
}

#[test]
fn literal_operands_share_the_checked_application_path() -> Result<(), String> {
    let pre = "p : int -> type\npx : p 37\nout : type\nwrap : int -o out\n";
    for (goal, term) in [("out", "wrap 37"), ("nat -o out", "x => wrap x")] {
        let src = format!("{pre}%synth chosen : {goal}");
        let graph = checked(&src, term)?;
        for depth in [Depth(0), Depth(1)] {
            assert_eq!(graph_rows(&src, depth)?.0, HashSet::from([graph.clone()]));
        }
    }
    Ok(())
}

#[test]
fn literal_support_respects_the_checked_prefix() -> Result<(), String> {
    let src = "%import shelf\n%open shelf\n%synth chosen : nat\nlate : p 17";
    let modules = crate::lf_parse::Modules::resolve("entry", src, |name| {
        let unit = match name {
            "vault" => "hidden : nat -> type\nsecret : hidden 5\nfn : nat -> nat",
            "shelf" => concat!(
                "%import vault\np : nat -> type\npublicFact : p 37\n",
                "privateFact : vault::hidden 11\nnested : p (vault::fn 13)\n",
                "f : nat -> nat\nother : p (f 41)",
            ),
            _ => unreachable!(),
        };
        Ok(unit.into())
    })?;
    let mut k = Kernel::new(crate::DEFAULT_STEPS);
    let mut parser = crate::discovery::parser(src)?;
    modules.prepare(&mut parser, &mut k)?;
    let mut req = parser.synthesis(&mut k, false)?.unwrap();
    let mut left = req.remaining();
    let mut atoms = Vec::new();
    req.follow(&mut left, false, |k, goal| {
        let crate::lf_parse::Obligation::Fill(source, _) = goal else {
            panic!()
        };
        let source = source.candidates();
        let mut written = HashSet::new();
        let mut search = Search::new(k, source, &mut written);
        for &a in search.naturals()?.iter() {
            atoms.push(search.k.render(a, 1));
        }
        Ok(None)
    })?;
    assert_eq!(atoms, ["37", "41"]);
    Ok(())
}

#[test]
fn written_numbers_supply_operands_in_both_search_forms() -> Result<(), String> {
    let src = "p : nat -> type\nq : nat -> type\nk : (0 n : nat) -> p 3 -o q 0\n%synth chosen : p 3 -o q 0";
    let forms = ["k 3", "k 0", "x => k 3 x", "x => k 0 x"];
    let expected = forms
        .iter()
        .map(|term| checked(src, term))
        .collect::<Result<HashSet<_>, _>>()?;
    for d in [Depth(0), Depth(1)] {
        let (got, open) = graph_rows(src, d)?;
        assert_eq!(got, expected);
        assert!(open > 0);
        // A dependent field is determined by the input type.
        let pinned = src.replace("p 3 -o q 0\n", "p n -o q 0\n");
        let (got, open) = graph_rows(&pinned, d)?;
        assert_eq!(
            got,
            HashSet::from([checked(&pinned, "k 3")?, checked(&pinned, "x => k 3 x")?])
        );
        assert_eq!(open, 0);
    }
    // A prior argument instantiates the domain of the numeric slot.
    let late = "tag : type -> type\nhi : tag nat\nq : nat -> type\n\
        k : {0 a : type}. tag a -> (0 n : a) -> q 37\n%synth chosen : q 37";
    assert_eq!(
        graphs(late, Depth(0))?,
        HashSet::from([checked(late, "k hi 37")?])
    );
    // The shadowing local must be spent. Arithmetic can still
    // introduce arbitrary literals while passing that input once.
    let linear = "q : nat -> type\ni : nat\nk : nat -o q 3\n%synth chosen : (1 i : nat) -> q 3";
    let extra = checked(linear, "x => k (add x 129)")?;
    for d in [Depth(0), Depth(1)] {
        let (got, open) = graph_rows(linear, d)?;
        assert_eq!(
            got,
            HashSet::from([checked(linear, "k")?, checked(linear, "x => k x")?])
        );
        assert!(!got.contains(&extra));
        assert!(open > 0);
    }
    Ok(())
}

#[test]
fn written_numbers_do_not_come_from_inference_or_reduction() -> Result<(), String> {
    let prefix = "p : nat -> type\nq : nat -> type\n";
    for (sig, term) in [
        (
            "shape : type = p 9\nx : shape\nr : {0 n : nat}. p n -> type\n\
           k : nat -> r x\n%synth chosen : r x",
            "k 9",
        ),
        (
            "k : nat -> q 37\n%synth chosen : q (let x : nat = 37 in x)",
            "k 37",
        ),
        (
            "out : type\nk : nat -> out\n%synth chosen : out\nlater : p 37",
            "k 37",
        ),
    ] {
        let src = format!("{prefix}{sig}");
        checked(&src, term)?;
        let report = decode(&src, Depth(1), Mode::Tree(4), true, crate::DEFAULT_STEPS)?;
        assert!(
            report
                .lines()
                .all(|line| line == "no_answer" || line.ends_with("unresolved")),
            "{src}: {report}"
        );
    }
    // Reduction exposes a numeric result. The written operand does
    // not give 37 a short literal address.
    let digit = format!("{prefix}digit : nat -> type = x => nat\n%synth chosen : digit 37");
    let early = replay_rows(&digit, Depth(1), Some(4))?.0;
    assert_eq!(
        early,
        HashSet::from([
            checked(&digit, "0")?,
            checked(&digit, "1")?,
            checked(&digit, "2")?
        ])
    );
    assert!(replay_rows(&digit, Depth(1), Some(12))?
        .0
        .contains(&checked(&digit, "37")?));
    let src = format!("{prefix}k : nat -> q 38\n%synth chosen : q (add 37 1)");
    assert_eq!(
        graphs(&src, Depth(1))?,
        HashSet::from([checked(&src, "k 37")?, checked(&src, "k 1")?])
    );
    Ok(())
}

#[test]
fn operand_numbers_append_to_distinct_prior_values() -> Result<(), String> {
    let src = "p : nat -> type\nq : nat -> type\nprev : p 8\nalso : p 8\nagain : p 3\n\
        k : nat -> q (add 3 0)\n%synth chosen : q (add 3 0)";
    for d in [Depth(0), Depth(1)] {
        let reached = graphs(src, d)?;
        assert_eq!(reached.len(), 3);
        let rows = decode(src, d, Mode::Tree(8), true, crate::DEFAULT_STEPS)?;
        let mut ordered = rows
            .lines()
            .filter_map(|row| row.split_once(") chosen = "))
            .collect::<Vec<_>>();
        ordered.sort_by_key(|&(prefix, _)| prefix);
        assert_eq!(
            ordered.into_iter().map(|(_, rhs)| rhs).collect::<Vec<_>>(),
            ["k 8", "k 3", "k 0"]
        );
    }
    Ok(())
}

#[test]
fn root_literals_skip_existing_values_but_retain_named_proofs() -> Result<(), String> {
    let src =
        "p : nat -> type\nzero : p 0\ntwo : p 2\nother : p 2\nalias : nat = 1\n%synth chosen : nat";
    // Three finite alternatives and the literal branch. Seven bits
    // leave five for the first seven ranks outside {0, 2}.
    let (leaves, _) = replay_rows(src, Depth(0), Some(7))?;
    let mut expected = HashSet::from([checked(src, "alias")?]);
    for n in 0..=8 {
        expected.insert(checked(src, &n.to_string())?);
    }
    assert_eq!(leaves, expected);
    Ok(())
}

#[test]
fn scalar_sites_share_the_allowance_across_a_checked_trial() -> Result<(), String> {
    let src =
        "%synth x : nat\n%synth y : nat\np : nat -> nat -> type\nopaque : p x y\n%query all p x y";
    let explore = |steps| decode(src, Depth(0), Mode::Ordinary, true, steps);
    let first = explore(crate::DEFAULT_STEPS)?;
    let next = explore(2 * crate::DEFAULT_STEPS)?;
    let before = first
        .strip_suffix("unresolved\n")
        .expect("open scalar support");
    let after = next
        .strip_suffix("unresolved\n")
        .expect("open scalar support");
    assert!(after.starts_with(before));
    // Either slot can spend one continuation. Taking x by name
    // also remains possible. Distinct nonzero literals require two.
    for pair in ["p 0 1", "p 1 0", "p 1 1"] {
        assert!(before.lines().any(|line| line == pair), "{before}");
    }
    assert!(!before.lines().any(|line| line == "p 1 2"));
    assert!(after.lines().any(|line| line == "p 1 2"), "{after}");
    Ok(())
}

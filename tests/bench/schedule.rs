//! Observe the checked declaration graph before building any schedule.
//! Every frozen rule gets a root, even if the query never uses it.
use super::{evidence, Modules, Node};
use crate::elab::coverage;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

struct Snapshot {
    frozen: String,
    plan: String,
    query: Option<String>,
}

fn observed(source: &str, entry: &str) -> Result<Snapshot, String> {
    snapshot(source, entry, Stage::Checked(None))
}

enum Stage<'a> {
    Goal,
    Checked(Option<&'a str>),
}

fn snapshot(source: &str, entry: &str, at: Stage<'_>) -> Result<Snapshot, String> {
    let (checked, calls) = crate::lf::modes::descent::capture(|| {
        let modules = Modules::default();
        let imports = modules.checked(1_000_000)?;
        if let Stage::Checked(proof) = at {
            let (parser, k) = imports.projection(source, proof)?;
            return Ok((parser, k, None));
        }
        // The goal is available before discovery or replay supplies any proof.
        let (mut parser, mut k) = imports.enter(source)?;
        while !parser.peek().is_empty() {
            if let super::Declaration::Await(b) = parser.start(&mut k)? {
                return Ok((parser, k, Some(b)));
            }
        }
        Err("missing binding".to_owned())
    });
    let (parser, mut k, binding) = checked?;
    let name = parser.resolved(entry.to_owned())?;
    let family = k.lookup(&name)?;
    let group = k.descent_group(family).ok_or("missing descent group")?;
    let mut roots = BTreeSet::new();
    let mut header = name.clone();
    for (&f, order) in group {
        k.final_output(f)?;
        write!(header, "\nmember {}", k.spelling(f).unwrap()).unwrap();
        for i in order {
            write!(header, " {i}").unwrap();
        }
        roots.insert(f);
        let mut ty = k.constant_type(f);
        while let Node::Pi(_, domain, body, _) = k.node(ty) {
            roots.insert(k.rigid_head(domain).ok_or("nonrigid family")?);
            ty = body;
        }
    }
    let blocks = k.schedule_blocks(family, &[])?;
    for &(_, _, mut ty) in &blocks {
        while let Node::Pi(_, domain, body, _) = k.node(ty) {
            roots.insert(k.rigid_head(domain).ok_or("nonrigid local domain")?);
            ty = body;
        }
    }
    let mut all = k.frozen_closure(&roots).ok_or("unfrozen dependency")?;
    let decls = k.frozen_members(&all)?;
    all.extend(decls.into_iter().map(|(id, _)| id));
    // Kernel::declare appends a fresh node and declaration together.
    // The dependency-closed set visits every constant before its users.
    let mut graph = evidence::Graph::new(&parser.scope);
    for id in all {
        if k.definition(id).is_some() {
            return Err("expected opaque declarations".into());
        }
        graph.root(&mut k, id)?;
    }

    // Visit the actual binder domains only after the declarations.
    // A reference in each domain counts that block's earlier fields.
    for (block, count, mut ty) in blocks {
        write!(header, "\nblock {block} {count}").unwrap();
        while let Node::Pi(q, domain, body, _) = k.node(ty) {
            write!(header, " {} {}", q.name(), graph.root(&mut k, domain)?).unwrap();
            ty = body;
        }
    }
    let group = k.descent_group(family).unwrap();
    for call in calls {
        call.write(&k, group, &mut header);
    }

    let query = match (binding, parser.program.queries.as_slice()) {
        (Some(b), _) => Some(format!("choose {} {}", b.name, graph.root(&mut k, b.ty)?)),
        (None, [q]) if q.setup.is_empty() => Some(format!(
            "query {}",
            crate::anf::term(q.pattern(), q.root, k.pool())
        )),
        _ => None,
    };
    Ok(Snapshot {
        frozen: format!("{header}\n\n{}", graph.text),
        plan: coverage::schedule(&mut k, &name)?,
        query,
    })
}

fn variants(
    input: &mut String,
    source: &str,
    entry: &str,
    edits: &[(&str, &str)],
) -> Result<(), String> {
    let Snapshot {
        frozen: base,
        plan: schedule,
        ..
    } = observed(source, entry)?;
    write!(input, "yes\n{base}\n{schedule}\n").unwrap();
    for &(from, to) in edits {
        let Snapshot {
            frozen: actual,
            plan: typed,
            ..
        } = observed(&source.replace(from, to), entry)?;
        assert_ne!(typed, schedule);
        assert_ne!(actual, base);
        write!(input, "yes\n{actual}\n{typed}\nno\n{base}\n{typed}\n").unwrap();
    }
    Ok(())
}

// Open schedules contribute complete constructor telescopes, but do not
// authorize the closed interpreter. Each candidate is projected afresh.
fn resources(input: &mut String) -> Result<(), String> {
    let source = include_str!("../../examples/linear-mirror.no");
    let original = observed(source, "mirror")?;
    write!(input, "linear\n{}\n{}\n", original.frozen, original.plan).unwrap();
    for (status, change) in [
        ("reuse", source.replace("leaf : coin -o", "leaf : coin ->")),
        (
            "erased",
            source.replace("leaf : coin -o", "leaf : pi (0 c : coin)."),
        ),
    ] {
        let altered = observed(&change, "mirror")?;
        write!(
            input,
            "{status}\n{}\n{}\nstale\n{}\n{}\n",
            altered.frozen, altered.plan, original.frozen, altered.plan
        )
        .unwrap();
    }
    let changed = observed(
        &source.replace("borrow : block {w", "borrow : block {1"),
        "mirror",
    )?;
    write!(input, "stale\n{}\n{}\n", original.frozen, changed.plan).unwrap();
    // Both projections are still typed. The return has lost its second
    // premise's payload, and in one version it copies the first instead.
    let (rules, _) = source.split_once("witness :").unwrap();
    for output in ["(node c c)", "c"] {
        let altered = observed(&rules.replace("(node d c)", output), "mirror")?;
        write!(input, "imbalance\n{}\n{}\n", altered.frozen, altered.plan).unwrap();
    }
    // Balance, termination, and source linkage still hold without the
    // leaf rule, or with a new local value at the input sort.
    for (status, change) in [
        (
            "uncovered",
            source.replace("mirLeaf : {0 x : coin} -> mirror (leaf x) (leaf x).", ""),
        ),
        (
            "local-tree",
            source.replace("owns : block {1 x : coin}", "owns : block {1 x : tree}"),
        ),
        (
            "overlap",
            source.replace(
                "mirTag :",
                "alternative : {0 x : coin} -> mirror (leaf x) (tag {x} x).\nmirTag :",
            ),
        ),
    ] {
        let alt = observed(&change, "mirror")?;
        write!(input, "{status}\n{}\n{}\n", alt.frozen, alt.plan).unwrap();
    }
    // A block at the output sort can introduce a new answer choice
    // independently of input coverage.
    let (base, _) = include_str!("../../examples/linked-continuation.no")
        .split_once("%synth")
        .unwrap();
    let extra = observed(
        &base.replace(
            "owns : block {1 x : token}",
            "owns : block {1 x : valid (wrap coin)}",
        ),
        "tag",
    )?;
    write!(input, "local-output\n{}\n{}\n", extra.frozen, extra.plan).unwrap();
    let typed = include_str!("../../examples/typed-mirror.no");
    let applied = observed(typed, "mirror")?;
    write!(input, "bind\n{}\n{}\n", applied.frozen, applied.plan).unwrap();
    for (status, change) in [
        (
            "bind-many",
            typed.replace("of x a -o tree", "of x a -> tree"),
        ),
        (
            "unknown",
            typed.replace("{1 h : of x A}", "{1 h : of x base}"),
        ),
        (
            "bind-reusable",
            typed.replace("{1 h : of x A}", "{w h : of x A}"),
        ),
    ] {
        let alt = observed(&change, "mirror")?;
        write!(
            input,
            "{status}\n{}\n{}\nstale-block\n{}\n{}\n",
            alt.frozen, alt.plan, applied.frozen, alt.plan
        )
        .unwrap();
    }
    Ok(())
}

#[test]
#[ignore = "compare checked indexed declarations and schedule rows with Lean"]
fn checked_schedules() -> Result<(), String> {
    let source = include_str!("../../examples/lamp-echo.no");
    let explicit = (
        "echoStep : {0 n : depth} ->",
        "echoStep : pi (0 n : depth).",
    );
    let across = (
        "{0 t : lamp n} ->\n  pulse x p y ->",
        "pulse x p y ->\n  {0 t : lamp n} ->",
    );
    let mut input = String::new();
    contexts(&mut input)?;
    resources(&mut input)?;
    variants(
        &mut input,
        source,
        "echo",
        &[
            explicit,
            across,
            ("pulse y p t -> echo", "pulse x p t -> echo"),
            ("echo stop green red.", "echo stop green blue."),
            ("echoGreen", "echoMint"),
            ("lamp : depth -> type.", "lamp : depth -o type."),
        ],
    )?;

    // Swapping two overlapping clauses preserves both types. It changes
    // which answer the interpreter is obliged to choose first.
    let early = "echoFast : echo stop red red.";
    let usual = "echoRed : echo stop red blue.";
    let extended = source.replace(usual, &format!("{early}\n{usual}"));
    variants(
        &mut input,
        &extended,
        "echo",
        &[
            (&format!("{early}\n{usual}"), &format!("{usual}\n{early}")),
            (early, ""),
        ],
    )?;

    // The declaration prefix is complete before the synthesis request.
    let (zip, _) = include_str!("../../examples/tree-zip.no")
        .split_once("%synth")
        .unwrap();
    variants(
        &mut input,
        zip,
        "zip",
        &[
            ("red : color.\nblue : color.", "blue : color.\nred : color."),
            ("leaf : color -> tree tip.", "leaf : color -o tree tip."),
            ("%terminates X (zip X _ _).", "%terminates Y (zip _ Y _)."),
        ],
    )?;
    // Changing just one constructor field's visibility keeps all application
    // nodes, grades and names. Only the checked product row distinguishes it.
    let hidden = zip
        .replace("leaf : color ->", "leaf : {w x : color} ->")
        .replace("leaf x", "leaf {x}")
        .replace("leaf y", "leaf {y}");
    let original = observed(zip, "zip")?.frozen;
    let Snapshot {
        frozen: actual,
        plan: typed,
        ..
    } = observed(&hidden, "zip")?;
    write!(input, "yes\n{actual}\n{typed}\nno\n{original}\n{typed}\n").unwrap();

    // The same witness uses neither pulseRed nor pulseGreen. Their
    // declaration order is visible only in the whole frozen source.
    let swapped = source.replace(
        "pulseRed : pulse red stop green.\npulseGreen : pulse green stop blue.",
        "pulseGreen : pulse green stop blue.\npulseRed : pulse red stop green.",
    );
    let gap = source.replace(across.0, across.1);
    let named = source.replace(explicit.0, explicit.1);
    let same = source.replace(usual, &format!("{usual}\nechoLater : echo stop red blue."));
    // This source permits the same concrete result via a wildcard.
    // Its compiled graph differs only in the original query annotation.
    let loose = source.replace("(cover (cover green))", "(cover (cover _))");
    // The first call preserves a constructed prefix across switched
    // family columns. The second decreases earlier and grows its suffix.
    // The last clause is checked after the order is installed.
    let mutual = "
        n : type.
        z : n.
        s : n -> n.
        bit : type.
        yes : bit.
        no : bit.
        rel : n -> n -> bit -> type.
        turn : n -> n -> bit -> type.
        %mode rel +X +Y -B.
        %mode turn +Y +X -B.
        zero : {0 x : n} -> rel z x yes.
        outer : {0 i : n} -> {0 b : bit} -> turn (s z) i b -> rel (s i) z b.
        inner : {0 i j : n} -> {0 b : bit} -> turn j (s i) b -> rel (s i) (s j) b.
        reset : {0 x : n} -> turn x z yes.
        next : {0 i : n} -> {0 b : bit} -> rel i (s z) b -> turn z (s i) b.
        %terminates {X Y} (rel X Y _) (turn Y X _).
        later : {0 i j : n} -> {0 b : bit} -> rel (s i) j b -> turn (s j) (s i) b.
        %worlds () (rel _ _ _) (turn _ _ _).
        %freeze n bit rel turn.
        %query rel (s z) (s z) yes.";
    // Removing a base case leaves all comparisons intact but breaks coverage.
    let missing = observed(
        &mutual.replace("zero : {0 x : n} -> rel z x yes.", ""),
        "rel",
    )?;
    write!(input, "partial\n{}\n{}\n", missing.frozen, missing.plan).unwrap();

    // Two different application paths reach the very same parameter.
    let repeated = "
        tree : type. tip : tree. node : tree -> tree -> tree.
        bit : type. yes : bit. no : bit.
        probe : tree -> bit -> type.
        %mode probe +X -B.
        base : probe tip yes.
        twice : {0 x : tree} -> {0 b : bit} -> probe x b -> probe (node x x) b.
        other : {0 x y : tree} -> probe (node x y) no.
        %terminates X (probe X _).
        %worlds () (probe _ _).
        %freeze tree bit probe.
        %query probe (node tip tip) yes.";
    let sources = [
        (source, "echo"),
        (&swapped, "echo"),
        (&gap, "echo"),
        (&named, "echo"),
        (&same, "echo"),
        (&loose, "echo"),
        (repeated, "probe"),
        (mutual, "rel"),
    ];
    let mut cases = Vec::new();
    for (src, entry) in sources {
        let case = observed(src, entry)?;
        write!(input, "issue\n{}\n{}\n", case.frozen, case.plan).unwrap();
        cases.push(case);
    }
    // The checked order and every visited descent column are unchanged
    // in the partial program, although the declaration graph is smaller.
    fn annotations(case: &Snapshot) -> Vec<&str> {
        let mut rows: Vec<_> = case.frozen.split_once("\n\n").unwrap().0.lines().collect();
        rows.sort_unstable();
        rows
    }
    assert_eq!(annotations(cases.last().unwrap()), annotations(&missing));
    // Ask for the ordered result of a repeated-block goal, with an
    // second leaf rule returning the same answer at both recursive calls.
    let open = overlap(false);
    let pending = snapshot(&open, "mirror", Stage::Goal)?;
    write!(
        input,
        "{}\n{}\n{}\n",
        pending.query.unwrap(),
        pending.frozen,
        pending.plan
    )
    .unwrap();
    let text = lean(&input, false);
    let mut proofs: Vec<_> = text.lines().collect();
    let assignment = proofs.pop().unwrap();
    assert_eq!(proofs.len(), sources.len());
    let mut graphs = Vec::new();
    for ((src, _), proof) in sources.into_iter().zip(&proofs) {
        graphs.push(compile(src, proof)?);
    }
    let [base, reordered, shifted, visible, duplicate, wildcard, ..] = cases.as_slice() else {
        unreachable!()
    };
    let [dag, swapped_dag, shifted_dag, visible_dag, duplicate_dag, wildcard_dag, ..] =
        graphs.as_slice()
    else {
        unreachable!()
    };
    assert_eq!(dag, swapped_dag);
    assert_ne!(base.frozen, reordered.frozen);
    assert_ne!(base.query, wildcard.query);
    assert_eq!(base.frozen, wildcard.frozen);
    assert_eq!(base.plan, wildcard.plan);
    let mut replay = String::new();
    let mut pair = |expect: &str, snapshot: &Snapshot, plan: &str, graph: &str| {
        let query = snapshot.query.as_ref().unwrap();
        write!(
            replay,
            "{expect}\n{}\n{plan}\n{query}\n\n{graph}\n",
            snapshot.frozen
        )
        .unwrap();
    };
    for (case, graph) in cases.iter().zip(&graphs) {
        pair("yes", case, &case.plan, graph);
    }
    pair("no", reordered, &base.plan, dag);
    for (other, wrong) in [
        (shifted, shifted_dag),
        (visible, visible_dag),
        (wildcard, wildcard_dag),
    ] {
        assert_ne!(dag, wrong);
        pair("no", base, &base.plan, wrong);
        pair("no", other, &other.plan, dag);
    }
    // Both proofs check against the same source and have the same
    // answer. Only the first eligible clause may occur in the graph.
    let later = compile(&same, &proofs[0].replace("echoRed", "echoLater"))?;
    assert_ne!(&later, duplicate_dag);
    pair("no", duplicate, &duplicate.plan, &later);
    continuations(&mut replay, &open, assignment)?;
    assert!(lean(&replay, true).is_empty());
    Ok(())
}

fn swap() -> String {
    include_str!("../../examples/typed-mirror.no").to_owned()
        + "
        %synth swap : pi (0 x : tm) (1 d : of x base)
          (0 y : tm) (1 e : of y (arr base base))
          (1 k : mirror (node (leaf d) (leaf e)) (node (leaf e) (leaf d)) -> tree -o tree).
          tree."
}

fn overlap(reversed: bool) -> String {
    let source = swap();
    let rule = source.lines().find(|s| s.starts_with("mirLeaf :")).unwrap();
    let other = rule.replace("mirLeaf", "altLeaf");
    let both = if reversed {
        format!("{other}\n{rule}")
    } else {
        format!("{rule}\n{other}")
    };
    source.replace(rule, &both)
}

// Every submitted graph is a legal LF proof. In the crossed cases the
// continuation receives a different live value of the very same type.
fn continuations(input: &mut String, open: &str, assignment: &str) -> Result<(), String> {
    let mut case =
        |expected: &str, src: &str, family: &str, name: &str, proof: &str| -> Result<(), String> {
            let graph = compile(src, proof)?;
            let checked = snapshot(src, family, Stage::Checked(Some(&graph)))?;
            write!(
                input,
                "{expected}\n{}\n{}\n{name}\n\n{graph}\n",
                checked.frozen, checked.plan
            )
            .unwrap();
            Ok(())
        };
    let tag = include_str!("../../examples/linked-continuation.no");
    let mark = "take = c k => k (make {c}) (mark c).";
    case("open", tag, "tag", "take", mark)?;
    case(
        "crossed",
        tag,
        "tag",
        "take",
        &mark.replace("mark c", "other c"),
    )?;
    let closed = tag.split_once("%synth").unwrap().0.to_owned()
        + "
        %synth use : pi (1 k : tag (wrap coin) (mark coin) ->
          valid (wrap coin) -o valid (wrap coin)). valid (wrap coin).";
    case(
        "open",
        &closed,
        "tag",
        "use",
        "use = k => k (make {coin}) (mark coin).",
    )?;

    // The supplied proof can use another eligible clause. A proof of
    // the application is enough here, regardless of search priority.
    let late = tag.replace(
        "%block owns",
        "also : {0 t : token} -> tag (wrap t) (mark t).\n%block owns",
    );
    case("later", &late, "tag", "take", &mark.replace("make", "also"))?;
    case("open", open, "mirror", "swap", assignment)?;
    let changed = assignment.replacen("mirLeaf ", "altLeaf ", 1);
    assert_ne!(changed, assignment);
    case("later", open, "mirror", "swap", &changed)?;
    // Reordering the two declarations now requires the other rule at both leaves.
    let reverse = overlap(true);
    case("later", &reverse, "mirror", "swap", assignment)?;
    case(
        "open",
        &reverse,
        "mirror",
        "swap",
        &assignment.replace("mirLeaf ", "altLeaf "),
    )?;

    let source = swap();
    let proof = "swap = x d y e k =>
        k (mirNode {(leaf d)} {(leaf e)} {(leaf d)} {(leaf e)}
           (mirLeaf {x} {base} {d}) (mirLeaf {y} {arr base base} {e}))
          (node (leaf e) (leaf d)).";
    case("open", &source, "mirror", "swap", proof)?;
    let crossed = proof.replace("node (leaf e) (leaf d)", "node (leaf d) (leaf e)");
    case("crossed", &source, "mirror", "swap", &crossed)?;
    let copied = proof.replace("node (leaf e) (leaf d)", "node (leaf d) (leaf d)");
    assert!(compile(&source, &copied).is_err());

    let outside = source.replace("(1 d : of x base)", "(w d : of x base)");
    // Reusing this same term at reusable grades isolates consumption
    // from the separate equality demanded by the continuation.
    compile(&outside.replace("(1 e : of y", "(w e : of y"), &copied)?;
    case("outside", &outside, "mirror", "swap", proof)?;
    let prefix = source
        .replace(
            "(0 x : tm) (1 d : of x base)",
            "(0 a : tp) (0 x : tm) (1 d : of x a)",
        )
        .replace("(1 e : of y (arr base base))", "(w e : of y (arr a a))");
    let shifted = proof
        .replace("x d y e k", "a x d y e k")
        .replace("{base}", "{a}")
        .replace("arr base base", "arr a a");
    case("open", &prefix, "mirror", "swap", &shifted)?;
    Ok(())
}

// LF typing checks the argument type chosen by k. Independently ask
// kernel conversion whether that type and the live proof match pres.
fn continuation(k: &mut super::Kernel) -> Result<(bool, bool), String> {
    let id = k.lookup("under")?;
    let mut goal = k.constant_type(id);
    let mut value = k.definition(id).ok_or("missing context binding")?;
    let mut depth = 0;
    while let (Node::Pi(_, ty, result, _), Node::Lam(_, body)) = (k.node(goal), k.node(value)) {
        if let Node::App(_, live) = k.node(body) {
            let Node::Pi(_, mut claim, rest, _) = k.node(ty) else {
                return Err("expected a preservation continuation".into());
            };
            let Node::Pi(_, dom, cod, _) = k.node(rest) else {
                return Err("missing live operand".into());
            };
            let mut args = [0; 6];
            for x in args.iter_mut().rev() {
                let Node::App(head, a) = k.node(claim) else {
                    return Err("missing claim index".into());
                };
                *x = a;
                claim = head;
            }
            let mut types = true;
            for (actual, by) in [(dom, 1), (cod, 2), (result, 1)] {
                let Node::App(of, a) = k.node(actual) else {
                    return Err("missing object type".into());
                };
                let Node::App(_, m) = k.node(of) else {
                    return Err("missing typed subject".into());
                };
                for (x, y) in [(args[1], m), (args[2], a)] {
                    let shifted = k.weaken(x, by)?;
                    types &= k.equal_at(shifted, y, depth + by)?;
                }
            }
            let shifted = k.weaken(args[5], 1)?;
            return Ok((types, k.equal_at(shifted, live, depth + 1)?));
        }
        goal = result;
        value = body;
        depth += 1;
    }
    Err("missing continuation".into())
}

// A checked LF function need not bind its locals in complete world
// blocks. Compile every control and compare against the very same plan.
fn contexts(input: &mut String) -> Result<(), String> {
    let (before, _) = include_str!("../../examples/linear-stlc.no")
        .split_once("%synth typed")
        .unwrap();
    let before = before
        .replace("%worlds (bind) (of _ _).", "")
        .replace("%covers pres +E +D -Result.", "");
    let prefix = |block: &str| {
        before.replace(
            "%worlds () (eval",
            &format!("%block route : some {{A : tp}} block {block}.\n%worlds (bind | route) (of _ _) (eval"),
        )
    };
    let mut case = |tag: &str, source: &str, proof: &str| -> Result<String, String> {
        let graph = compile(source, proof)?;
        let (_, mut k) = Modules::default()
            .checked(1_000_000)?
            .projection(source, Some(&graph))?;
        let plan = coverage::schedule(&mut k, "pres")?;
        let (types, live) = continuation(&mut k)?;
        assert_eq!(types, tag != "crossed", "{tag}");
        assert_eq!(live, !matches!(tag, "crossed" | "different"), "{tag}");
        write!(input, "context {tag}\n\n{graph}\n{plan}\n").unwrap();
        Ok(plan)
    };
    let local = prefix("{0 x : tm} {1 d : of x A} {w e : eval x x} {w h : pres e d d}")
        + "
        proofId : of id (arr base base) = ofLam (x dx => dx).
        %synth under : pi (0 x : tm) (1 d : of x base) (w e : eval x x) (w h : pres e d d)
          (1 k : pres (evApp (evLam {(z => z)}) e e) (ofApp proofId d) d -> of x base -o of x base).
          of x base.";
    let proof = "under = x d e h k =>
        k (presApp {id} {x} {x} {x} {(z => z)} {base} {base}
            {evLam {(z => z)}} {e} {e} {proofId} {d} {(z dz => dz)} {d} {d}
            (presLam {(z => z)} {base} {base} {(z dz => dz)}) h h) d.";
    let expected = case("value", &local, proof)?;
    for change in [
        local.replace("(1 d : of x base)", "(w d : of x base)"),
        local.replace("pi (0 x : tm) (1 d", "{0 x : tm} -> pi (1 d"),
        local.replace(
            "of x base -o of x base",
            "pi (1 consume : of x base). of x base",
        ),
    ] {
        assert_ne!(change, local);
        assert_eq!(case("outside", &change, proof)?, expected);
    }
    let extra = local
        .replace(
            "(w h : pres e d d)",
            "(w e2 : eval x x) (w h : pres e2 d d)",
        )
        .replace(" e e) (ofApp", " e2 e2) (ofApp");
    let crossed = proof
        .replace("e h k =>", "e e2 h k =>")
        .replace("{e} {e}", "{e2} {e2}");
    assert_eq!(case("outside", &extra, &crossed)?, expected);

    // A checked identity can be transparent even inside a later
    // argument. In skip the first d is erased and the second live.
    let wrappers = local.replace(
        "%synth under",
        "
        through : pi (0 x : tm) (0 a : tp). of x a -o of x a = x a t => t.
        reuse : pi (0 x : tm) (0 a : tp). of x a -> of x a = x a t => t.
        skip : pi (0 x : tm) (0 a : tp) (0 z : of x a). of x a -o of x a = x a z t => t.
        hidden : tp = base.
        %synth under",
    );
    let pass = |term: &str| proof.replace("h h) d.", &format!("h h) {term}."));
    assert_eq!(
        case("convert", &wrappers, &pass("(through x base d)"))?,
        expected
    );
    assert_eq!(
        case("convert", &wrappers, &pass("(skip x base d d)"))?,
        expected
    );
    let shifted = wrappers.replace("of x base -o of x base", "of x hidden -o of x hidden");
    assert_eq!(case("convert", &shifted, proof)?, expected);
    let error = compile(&wrappers, &pass("(reuse x base d)")).unwrap_err();
    assert!(error.contains("inferred many"), "{error}");

    // The second preservation field must refer to its own evaluation
    // and typing. Both references to the outer block still type-check.
    let sibling = local
        .replace(
            "%worlds (bind | route)",
            "
        %block sibling : some {T : tp} block {0 u : tm} {w v : of u T}
          {w se : eval u u} {w sh : pres se v v}.
        %worlds (bind | route | sibling)",
        )
        .replace(
            "(w h : pres e d d)",
            "(w h : pres e d d)
          (0 y : tm) (w dy : of y base) (w ey : eval y y) (w hy : pres ey dy dy)",
        );
    let shared = proof.replace("x d e h k", "x d e h y dy ey hy k");
    let stale = sibling.replace("(w hy : pres ey dy dy)", "(w hy : pres e d d)");
    assert_eq!(
        case("siblings", &sibling, &shared)?,
        case("outside", &stale, &shared)?
    );

    // Retain both legal value blocks. The claim now returns dy at y
    // but the continuation still takes d at x.
    let other = sibling.replace(
        " e e) (ofApp proofId d) d ->",
        " ey ey) (ofApp proofId dy) dy ->",
    );
    let switched = shared
        .replace("{id} {x} {x} {x}", "{id} {y} {y} {y}")
        .replace(
            "{e} {e} {proofId} {d} {(z dz => dz)} {d} {d}",
            "{ey} {ey} {proofId} {dy} {(z dz => dz)} {dy} {dy}",
        )
        .replace("h h) d.", "hy hy) d.");
    case("crossed", &other, &switched)?;

    // Same source, subject, result type and erased evidence. The hidden
    // argument type of the inner application distinguishes the proofs.
    let ordinary = include_str!("../../examples/stlc.no")
        .split_once("%synth typed")
        .unwrap()
        .0
        .replace("%worlds () (eval", "%worlds (bind) (eval")
        .replace("%covers pres +E +D -Result.", "");
    let f = "(z => app (lam (f => x)) (lam (u => u)))";
    let via = |a: &str| {
        format!(
            "(z dz => ofApp {{(lam (f => x))}} {{(arr {a} {a})}} {{base}} {{(lam (u => u))}}
          (ofLam (f df => d)) (ofLam (u du => du)))"
        )
    };
    let body = via("base");
    let typing = |d: &str| format!("(ofLam {{base}} {{{f}}} {{base}} {d})");
    let claim = typing(&body);
    let nested = format!(
        "{ordinary}
        %synth under : pi (0 x : tm) (w d : of x base)
          (1 k : pres (evLam {{{f}}}) {claim} {claim} ->
                 of (lam {f}) (arr base base) -o of (lam {f}) (arr base base)).
          of (lam {f}) (arr base base)."
    );
    let send = |out: &str| {
        format!("under = x d k => k (presLam {{{f}}} {{base}} {{base}} {{{body}}}) {out}.")
    };
    let expected = case("same", &nested, &send(&claim))?;
    let alternate = typing(&via("(arr base base)"));
    assert_eq!(case("different", &nested, &send(&alternate))?, expected);

    // Substitution crosses both binders of ofLam, preserving the
    // outer evidence d despite the nearer dy and dz.
    let capture = format!(
        "{ordinary}
        keep : pi (0 m : tm). of m base -> of (lam (z => m)) (arr base base) =
          m v => ofLam (z dz => v).
        %synth under : pi (0 x : tm) (w d : of x base) (0 y : tm) (w dy : of y base)
          (1 k : pres (evLam {{(z => x)}}) (ofLam {{base}} {{(z => x)}} {{base}} (z dz => d))
                   (ofLam {{base}} {{(z => x)}} {{base}} (z dz => d)) ->
                 of (lam (z => x)) (arr base base) -o of (lam (z => x)) (arr base base)).
          of (lam (z => x)) (arr base base)."
    );
    let send = "under = x d y dy k =>
          k (presLam {(z => x)} {base} {base} {(z dz => d)}) (keep x d).";
    let moved = capture.replace("of (lam (z => x))", "of (lam (z => y))");
    assert_eq!(
        case("convert", &capture, send)?,
        case("crossed", &moved, &send.replace("keep x d", "keep y dy"))?
    );

    // Both definitions have the very same body. They differ in the
    // exact comparison and agree after unfolding their definitions.
    let literal = format!(
        "{ordinary}
        exactLit : of (lit 42) base = ofLit {{42}}.
        aliasLit : of (lit 42) base = ofLit {{42}}.
        %synth under : pi (0 x : tm) (w d : of x base)
          (1 k : pres (evLit {{42}}) exactLit exactLit ->
                 of (lit 42) base -o of (lit 42) base). of (lit 42) base."
    );
    let value = "under = x d k => k (presLit {42}) exactLit.";
    assert_eq!(
        case("same", &literal, value)?,
        case("convert", &literal, &value.replace("exactLit", "aliasLit"))?
    );

    // The step x -> y is inside a distinct binding for f. Its two
    // reusable facts separate the physical and semantic addresses.
    let directed = prefix(
        "{0 x : tm} {w dx : of x A} {0 y : tm} {w dy : of y A}
          {w e : eval x y} {w h : pres e dx dy}",
    ) + "
        %synth under : pi (0 f : tm) (1 df : of f (arr base base))
          (0 x : tm) (w dx : of x (arr base base)) (0 y : tm) (w dy : of y (arr base base))
          (w e : eval x y) (w h : pres e dx dy)
          (1 k : pres (evApp (evLam {(z => lam (b => app f (app z b)))}) e
                         (evLam {(b => app f (app y b))}))
                      (ofApp (ofLam (z dz => ofLam (b db => ofApp df (ofApp dz db)))) dx)
                      (ofLam (b db => ofApp df (ofApp dy db))) ->
                    of (lam (b => app f (app y b))) (arr base base) -o
                    of (lam (b => app f (app y b))) (arr base base)).
          of (lam (b => app f (app y b))) (arr base base).";
    let routed = "under = f df x dx y dy e h k =>
        k (presApp {lam (z => lam (b => app f (app z b)))} {x} {y}
             {lam (b => app f (app y b))} {(z => lam (b => app f (app z b)))}
             {arr base base} {arr base base}
             {evLam {(z => lam (b => app f (app z b)))}} {e} {evLam {(b => app f (app y b))}}
             {ofLam (z dz => ofLam (b db => ofApp df (ofApp dz db)))} {dx}
             {(z dz => ofLam (b db => ofApp df (ofApp dz db)))} {dy}
             {ofLam (b db => ofApp df (ofApp dy db))}
             (presLam {(z => lam (b => app f (app z b)))} {arr base base} {arr base base}
               {(z dz => ofLam (b db => ofApp df (ofApp dz db)))}) h
             (presLam {(b => app f (app y b))} {base} {base} {(b db => ofApp df (ofApp dy db))}))
          (ofLam (b db => ofApp df (ofApp dy db))).";
    case("step", &directed, routed)?;
    // The graph must use symbol positions recovered from this plan.
    case(
        "step",
        &directed.replace("of", "typedBy"),
        &routed.replace("of", "typedBy"),
    )?;
    Ok(())
}

fn compile(source: &str, proof: &str) -> Result<String, String> {
    let mut claim = Modules::default().statement(source, 1_000_000)?;
    let graph = claim.compile_proof(proof)?;
    assert_eq!(claim.replay(&graph)?, 1);
    Ok(graph)
}

fn lean(input: &str, replay: bool) -> String {
    let mut child = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--run",
            "ScheduleSourceCases.lean",
        ])
        .args(replay.then_some("replay"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let proof = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{proof}");
    proof
}

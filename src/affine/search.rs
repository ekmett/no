//! Whole-search comparison. Cache only a common prefix of resolved affine
//! links. Reproject all current constraints after every branch change.
use super::*;
use crate::{
    discovery,
    lf::{Kernel, Node},
    solver::{self, snapshots, Output},
};
use std::{cell::Cell, mem, time::Instant};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Cold,
    Full,
    Trail,
    Relocate,
    Defer,
    Selective,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pass {
    Compare,
    Profile,
    Timed,
}

#[derive(Default, Debug)]
struct Stats {
    projections: usize,
    conflicts: usize,
    links: usize,
    reuse: usize,
    reset: usize,
    undo: usize,
    listeners: usize,
    reads: usize,
    unknown: usize,
    resumed: usize,
    steps: usize,
    words: usize,
    projected_words: usize,
    collect_ns: u128,
    link_ns: u128,
    read_ns: u128,
    rollback_ns: u128,
    rewind_ns: u128,
    elapsed_ns: u128,
    decisions: Vec<Decision>,
}

#[derive(Debug, PartialEq, Eq)]
struct Decision {
    id: Id,
    values: Vec<String>,
    lookup: Option<(Id, Vec<Id>)>,
}

type Edge = (Id, View, Id);
struct Experiment {
    mode: Mode,
    pass: Pass,
    kept: Vec<(Edge, Mark)>,
    staged: Vec<Edge>,
    trail: Trail,
    ids: Vec<Id>,
    stats: Stats,
}

// Active for one ordinary DFS only. The solver owns each Projection
// until it has chosen an original coordinate. Take the forest back at
// that point, before the next projection or the final pool rewind.
thread_local! {
    static ACTIVE: Cell<Option<Box<Experiment>>> = const { Cell::new(None) };
    static DECISIONS: Cell<Option<Vec<Decision>>> = const { Cell::new(None) };
}

// Compare actual DFS choices, including candidates which later fail.
// Only decimal values escape this scratch scope. The timed pass never
// materializes the choices or touches the pool for instrumentation.
pub(in crate::solver) fn note_choice(
    p: &mut Pool,
    id: Id,
    candidates: &Candidates,
    lookup: &Option<(Id, Vec<Id>)>,
) {
    let Some(mut trace) = DECISIONS.take() else {
        return;
    };
    let mark = p.mark();
    let values = (0..candidates.len())
        .map(|i| {
            let value = candidates.value(i, p);
            p.show(value)
        })
        .collect();
    p.rewind(mark);
    trace.push(Decision {
        id,
        values,
        lookup: lookup.clone(),
    });
    DECISIONS.set(Some(trace));
}

impl Drop for Projection {
    fn drop(&mut self) {
        if self.leased {
            let mut ex = ACTIVE.take().unwrap();
            ex.trail.forest = mem::take(&mut self.forest);
            ACTIVE.set(Some(ex));
        }
    }
}

fn elapsed(start: Option<Instant>) -> u128 {
    start.map_or(0, |t| t.elapsed().as_nanos())
}

impl Experiment {
    fn clock(&self) -> Option<Instant> {
        (self.pass == Pass::Profile).then(Instant::now)
    }

    fn restore(&mut self, n: usize) {
        if let Some(&(_, mark)) = self.kept.get(n) {
            let start = self.clock();
            self.stats.undo += self.kept.len() - n;
            self.trail.rollback(mark);
            self.ids.truncate(mark.listeners);
            self.kept.truncate(n);
            self.stats.rollback_ns += elapsed(start);
        }
    }

    fn update(&mut self, s: &State, p: &mut Pool, equations: &[Equation]) -> Result<(), ()> {
        let mut at = 0;
        self.staged.clear();
        for &eq in equations {
            // Raw ANF addresses can recur with a different offset in
            // another branch. Compare the actual view and both endpoints.
            let Some(edge) = Forest::edge(s, p, eq) else {
                self.stats.unknown += 1;
                continue;
            };
            // Defer new edges while looking for the old prefix as
            // a subsequence. This can change representative orientation.
            if (self.staged.is_empty() || matches!(self.mode, Mode::Defer | Mode::Selective))
                && self.kept.get(at).is_some_and(|(old, _)| *old == edge)
            {
                at += 1;
            } else {
                self.staged.push(edge);
            }
        }
        self.stats.reuse += at;
        self.stats.reset += usize::from(at == 0 && !self.kept.is_empty());
        self.restore(at);
        for &edge @ (x, _, y) in &self.staged {
            self.kept.push((edge, self.trail.mark()));
            if matches!(self.mode, Mode::Relocate | Mode::Defer) {
                for i in [x, y] {
                    if !self.trail.lists.contains_key(&i)
                        && !self.trail.forest.nodes.contains_key(&i)
                    {
                        self.ids.push(i);
                        self.trail.register(p, (i, identity()));
                        self.stats.listeners += 1;
                    }
                }
            }
            self.stats.links += 1;
            if self.trail.relate(p, edge).is_err() {
                self.restore(at);
                return Err(());
            }
            at += 1;
        }
        Ok(())
    }

    // Visit every coordinate, using the production filter for Selective
    // and the historical dense read for the three other retained modes.
    fn roots(&mut self, p: &mut Pool, bounds: &Domains) -> Result<Domains, ()> {
        let f = &self.trail.forest;
        self.stats.reads += f.nodes.len();
        if self.mode == Mode::Selective {
            return f.root_domains(p, bounds);
        }
        if self.mode == Mode::Trail {
            return dense_domains(f, p, bounds);
        }
        let mut roots = Domains::new();
        self.trail.visit(p, |p, root, i, view| {
            let id = self.ids[i];
            if self.pass == Pass::Compare {
                assert!(f.find(p, id) == (root, view));
            }
            let d = roots.entry(root).or_default();
            if let Some(source) = bounds.get(&id) {
                let inv = view.inverse(p);
                d.intersect_image(p, inv, source);
            }
        });
        f.finish(p, roots)
    }

    fn project(
        &mut self,
        s: &State,
        p: &mut Pool,
        bounds: &Domains,
        equations: &[Equation],
    ) -> Result<Projection, ()> {
        // Timed Cold runs go directly through ordinary collection. Use
        // the same builder to separate linking and projection in profiles.
        if matches!(self.mode, Mode::Cold | Mode::Full) {
            let start = self.clock();
            let built = Forest::build(s, p, equations);
            self.stats.link_ns += elapsed(start);
            let forest = built?;
            self.stats.reads += forest.nodes.len();
            let start = self.clock();
            let roots = if self.mode == Mode::Full {
                dense_domains(&forest, p, bounds)
            } else {
                forest.root_domains(p, bounds)
            };
            self.stats.read_ns += elapsed(start);
            return Ok(Projection {
                forest,
                roots: roots?,
                leased: false,
            });
        }
        let start = self.clock();
        let prior = self.stats.rollback_ns;
        let updated = self.update(s, p, equations);
        self.stats.link_ns += elapsed(start) - (self.stats.rollback_ns - prior);
        updated?;
        let start = self.clock();
        let roots = self.roots(p, bounds);
        self.stats.read_ns += elapsed(start);
        Ok(Projection {
            roots: roots?,
            forest: mem::take(&mut self.trail.forest),
            leased: true,
        })
    }
}

pub(in crate::solver::affine) fn collect(
    s: &State,
    p: &mut Pool,
    bounds: &Domains,
    equations: &[Equation],
) -> Option<Result<Projection, ()>> {
    let mut ex = ACTIVE.take()?;
    let before = p.mark();
    let start = ex.clock();
    let result = ex.project(s, p, bounds, equations);
    ex.stats.collect_ns += elapsed(start);
    ex.stats.projected_words += p.mark() - before;
    ex.stats.projections += 1;
    ex.stats.conflicts += usize::from(result.is_err());
    let reference =
        (ex.pass == Pass::Compare).then(|| Projection::collect(s, p, bounds, equations));
    ACTIVE.set(Some(ex));
    if let Some(reference) = reference {
        assert_eq!(reference.is_ok(), result.is_ok());
        if let (Ok(actual), Ok(cold)) = (&result, &reference) {
            assert!(actual.forest.nodes.keys().eq(cold.forest.nodes.keys()));
            for id in actual.forest.nodes.keys() {
                let mut read = |q: &Projection| {
                    let (_, view, bounds) = q.coordinate(p, *id);
                    let mut d = Domain::default();
                    d.intersect_image(p, view, bounds.unwrap());
                    d
                };
                // Listener order can permute the holes in a domain.
                assert!(
                    read(actual).same_restrictions(&read(cold)),
                    "changed projection for {id}"
                );
            }
        }
    }
    Some(result)
}

fn run(case: &Case, mode: Mode, pass: Pass) -> (String, Stats) {
    let start = Instant::now();
    let mut k = Kernel::new(1_000_000);
    let mut source = discovery::parser(&case.text).unwrap();
    source.run(&mut k, false).unwrap();
    let program = source.into_program().0;
    let mut p = k.pool().clone();
    let mark = p.mark();
    assert!(ACTIVE.take().is_none());
    snapshots::TOTAL.with(|c| c.take());
    if pass == Pass::Compare {
        DECISIONS.set(Some(Vec::new()));
    }
    if mode != Mode::Cold || pass == Pass::Profile {
        ACTIVE.set(Some(Box::new(Experiment {
            mode,
            pass,
            kept: Vec::new(),
            staged: Vec::new(),
            trail: Trail::default(),
            ids: Vec::new(),
            stats: Stats::default(),
        })));
    }
    let mut budget = 10_000_000;
    let q = &program.queries[0];
    let answer = if !case.typed {
        solver::solve(
            &program,
            q,
            &mut p,
            false,
            Output::Search(&mut k),
            &mut budget,
        )
        .unwrap()
    } else {
        let mut out = String::new();
        solver::solve(
            &program,
            q,
            &mut p,
            false,
            Output::Census(&mut k, &mut |k, path| {
                let tuple = crate::lf_parse::read_answer(k, q, path, |k, g| {
                    let mut args = Vec::new();
                    let head = k.visit_arguments(g, |pool, value| {
                        let Node::Integer(v) = value else {
                            return Err("unresolved integer".into());
                        };
                        let text = pool.show(v);
                        args.push(if pool.negative(v) {
                            format!("({text})")
                        } else {
                            text
                        });
                        Ok(())
                    })?;
                    args.reverse();
                    Ok(format!("{} {}", k.render(head, 1), args.join(" ")))
                })?;
                out.push_str(&tuple);
                out.push('\n');
                Ok(())
            }),
            &mut budget,
        )
        .unwrap();
        out
    };
    let mut stats = if let Some(mut ex) = ACTIVE.take() {
        ex.restore(0);
        assert_eq!(ex.stats.links, ex.stats.undo);
        assert!(
            ex.trail.forest.nodes.is_empty()
                && ex.trail.forest.slots.is_empty()
                && ex.trail.lists.is_empty()
        );
        ex.stats
    } else {
        Stats::default()
    };
    stats.steps = 10_000_000 - budget;
    if pass == Pass::Compare {
        stats.decisions = DECISIONS.take().unwrap();
    }
    stats.resumed = snapshots::TOTAL.with(|c| c.take()).resumed;
    stats.words = p.mark() - mark;
    let rewind = (pass == Pass::Profile).then(Instant::now);
    p.rewind(mark);
    stats.rewind_ns = elapsed(rewind);
    drop((program, p, k));
    stats.elapsed_ns = start.elapsed().as_nanos();
    (answer, stats)
}

// Each internal coordinate is ±X+b. Link equal halves to create
// genuine reparentings, or use the same equations in a linear chain.
// K supplies the changing final relation, including one-sided trials
// in which most K values leave no X at all.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    Chain,
    Balanced,
    VaryFirst,
    VaryMiddle,
    Constrained,
    Excluded,
    Cycle,
    Wide,
    Dense,
    Product,
    Wait,
    Dynamic,
    Typed,
    Sparse,
}

struct Case {
    text: String,
    answers: Vec<String>,
    typed: bool,
}

fn number(n: i32) -> String {
    if n < 0 {
        format!("({n})")
    } else {
        n.to_string()
    }
}

fn family(shape: Shape, size: usize, choices: i32) -> Case {
    if shape == Shape::Sparse {
        // No enclosing machine window. Both factors are on one affine
        // class. Past distance two from each zero the product is too large.
        let h: i32 = 1_000_003;
        let b = 2 * h + 1;
        let text = format!(
            "out : int -> int -> int -> int -> type = k x y z =>
             lt -1 k & lt k {choices} & not (ne y (sub {h} x)) &
             lt -{b} (int_mul x y) & lt (int_mul y x) {b} &
             ne y 0 & ne x 1 & not (ne (int_add x k) z).
             %query all out _ _ _ _."
        );
        let mut answers = Vec::new();
        for k in 0..choices {
            for x in (-2..=2).chain(h - 2..=h + 2) {
                let y = h - x;
                if x != 1 && y != 0 && (x * y).abs() < b {
                    answers.push(format!(
                        "out {k} {} {} {}",
                        number(x),
                        number(y),
                        number(x + k)
                    ));
                }
            }
        }
        answers.sort();
        return Case {
            text,
            answers,
            typed: true,
        };
    }
    if shape == Shape::Typed {
        let text = format!(
            "out : int -> int -> int -> int -> type = k x y z =>
            lt -1 k & lt k {choices} & lt -4 x & lt x 5 &
            not (ne (int_add x y) 3) & not (ne (int_add y k) z).
            %query all out _ _ _ _."
        );
        let mut answers = Vec::new();
        for k in 0..choices {
            for x in -3..5 {
                answers.push(format!(
                    "out {k} {} {} {}",
                    number(x),
                    number(3 - x),
                    number(3 - x + k)
                ));
            }
        }
        answers.sort();
        return Case {
            text,
            answers,
            typed: true,
        };
    }
    if shape == Shape::Dynamic {
        let mut guards = vec![
            format!("between {} 0 K", number(1 - choices)),
            "int_lt (-4) V0".into(),
            format!("int_lt (-1) V{}", size - 1),
        ];
        for i in 1..size {
            guards.push(format!("V{}+V{i}=K", i - 1));
        }
        let vars = (0..size)
            .map(|i| format!("V{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let text = format!(
            "%rule r : {} -> out K {vars}. %query all out {}.",
            guards.join(" -> "),
            vec!["_"; size + 1].join(" ")
        );
        let mut answers = Vec::new();
        for k in 1 - choices..=0 {
            for x in -3..=k {
                let row = (0..size)
                    .map(|i| number(if i % 2 == 0 { x } else { k - x }))
                    .collect::<Vec<_>>()
                    .join(" ");
                answers.push(format!("out {} {row}", number(k)));
            }
        }
        answers.sort();
        return Case {
            text,
            answers,
            typed: false,
        };
    }
    let point = |i: usize| -> (i32, i32) {
        if i == 0 || i + 1 == size {
            (1, 0)
        } else {
            (if i % 3 == 0 { 1 } else { -1 }, (i % 11) as i32 - 6)
        }
    };
    let at = |k: i32| {
        if shape == Shape::Wide {
            format!("1{}{:04}", "0".repeat(90), k)
        } else {
            number(k)
        }
    };
    let mut guards = vec![format!("between {} {} K", at(0), at(choices - 1))];
    match shape {
        Shape::Wait => (),
        Shape::Cycle => guards.push("V0+Z=1".into()),
        Shape::Wide => {
            guards.push("int_lt (-1) V0".into());
            guards.push(format!("int_lt Z {}", at(4)));
        }
        Shape::Dense | Shape::Product => {
            guards.push("between (-7) 7 V0".into());
            guards.push("Z != 3".into());
            guards.push("V0 != (-2)".into());
        }
        _ => {
            guards.push("int_lt (-4) V0".into());
            guards.push("int_lt Z 1".into());
        }
    }
    let op = if shape == Shape::Product { "*" } else { "+" };
    let changing = format!("Z=V{}{op}K", size - 1);
    if shape == Shape::VaryFirst {
        guards.push(changing.clone());
    }
    let mut edge = |i, j| {
        let (a, b) = point(i);
        let (c, d) = point(j);
        guards.push(if a == c {
            format!("V{j}=V{i}+{}", number(d - b))
        } else {
            format!("V{j}={}-V{i}", number(d + b))
        });
    };
    if shape == Shape::Chain {
        for i in 1..size {
            edge(i - 1, i);
        }
    } else {
        let mut step = 1;
        while step < size {
            for i in (0..size).step_by(2 * step) {
                edge(i + step - 1, i + 2 * step - 1);
            }
            step *= 2;
        }
    }
    match shape {
        Shape::VaryFirst => (),
        Shape::VaryMiddle => guards.insert(guards.len() - size / 2, changing),
        _ => guards.push(changing),
    }
    if shape == Shape::Constrained {
        for i in 0..size {
            guards.push(format!("between (-80) 80 V{i}"));
        }
    }
    if shape == Shape::Excluded {
        for i in 0..size {
            guards.push(format!("V{i}!={}", number(point(i).1 - 8)));
        }
    }
    let vars = (0..size)
        .map(|i| format!("V{i}"))
        .collect::<Vec<_>>()
        .join(" ");
    let text = format!(
        "%rule r : {} -> out K {vars} Z. %query all out {}.",
        guards.join(" -> "),
        vec!["_"; size + 2].join(" ")
    );
    let mut answers = Vec::new();
    for k in 0..choices {
        for x in -choices.max(7)..=7 {
            let z = if shape == Shape::Product {
                x * k
            } else {
                x + k
            };
            let valid = match shape {
                Shape::Wait => false,
                Shape::Cycle => x + z == 1,
                Shape::Wide => x >= 0 && z < 4,
                Shape::Dense | Shape::Product => (-7..=7).contains(&x) && x != -2 && z != 3,
                _ => x > -4 && z < 1,
            };
            if valid {
                let row = (0..size)
                    .map(|i| {
                        let (a, b) = point(i);
                        number(a * x + b)
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                answers.push(format!("out {} {row} {}", at(k), at(z)));
            }
        }
    }
    if shape == Shape::Wait {
        answers.push("unresolved".into());
    }
    answers.sort();
    Case {
        text,
        answers,
        typed: false,
    }
}

const METHODS: [Mode; 6] = [
    Mode::Cold,
    Mode::Full,
    Mode::Trail,
    Mode::Relocate,
    Mode::Defer,
    Mode::Selective,
];

fn verify(case: &Case) -> (String, Stats) {
    let (original, cold) = run(case, Mode::Cold, Pass::Compare);
    let mut got: Vec<_> = original.lines().map(String::from).collect();
    got.sort();
    assert_eq!(got, case.answers, "{}", case.text);
    for &mode in &METHODS[1..] {
        let (out, summary) = run(case, mode, Pass::Compare);
        assert_eq!(summary.decisions, cold.decisions, "{mode:?} {}", case.text);
        assert_eq!(out, original);
        assert_eq!((summary.steps, summary.resumed), (cold.steps, cold.resumed));
    }
    let (out, measured) = run(case, Mode::Relocate, Pass::Profile);
    assert_eq!(out, original);
    (original, measured)
}

#[test]
fn affine_search_law() {
    // Changing clauses can recycle heap addresses. Both paths and every
    // private assignment still count, even when the visible keys agree.
    let mut answers = Vec::new();
    for k in 0i32..=3 {
        for x in -2..=2 {
            for y in [x + k, k - x] {
                if y != 0 {
                    answers.push(format!("out {k}"));
                }
            }
        }
    }
    verify(&Case {
        text: "%rule t : between 0 3 K -> between (-2) 2 X -> Y=X+K -> Y != 0 -> out K.
               %rule r : between 0 3 K -> between (-2) 2 X -> Y=K-X -> Y != 0 -> out K.
               %query all out _."
            .into(),
        answers,
        typed: false,
    });
    for shape in [
        Shape::Balanced,
        Shape::Chain,
        Shape::VaryFirst,
        Shape::VaryMiddle,
        Shape::Constrained,
        Shape::Excluded,
        Shape::Cycle,
        Shape::Wide,
        Shape::Dense,
        Shape::Product,
        Shape::Wait,
        Shape::Dynamic,
        Shape::Typed,
        Shape::Sparse,
    ] {
        let case = family(shape, 8, 6);
        let (_, stats) = verify(&case);
        assert!(stats.projections > 1 && stats.listeners > 0);
        match shape {
            Shape::Balanced | Shape::Chain | Shape::Cycle => {
                assert!(stats.reuse > 0 && stats.conflicts > 0)
            }
            Shape::VaryFirst => {
                assert!(stats.reset > 0 && stats.reuse == 0);
                assert!(run(&case, Mode::Defer, Pass::Profile).1.reuse > 0);
            }
            Shape::Dynamic => assert_eq!(run(&case, Mode::Defer, Pass::Profile).1.reuse, 0),
            Shape::Wide => assert!(stats.projected_words > 0),
            _ => (),
        }
    }
}

// Both paths reuse addresses with different signed links. The product
// bounds X only after K is chosen. Every hidden X still counts.
#[test]
fn migrating_constraints_keep_decisions_and_hidden_paths() {
    let text = "%rule first : between 0 15 K -> Y=K-X ->
          int_lt (-13) (X*Y) -> int_lt (X*Y) 15 ->
          A=X+3 -> B=K-A -> C=B+1 -> E=C+K -> E != 4 -> out K.
        %rule second : between 0 15 K -> Y=K-X ->
          int_lt (-13) (X*Y) -> int_lt (X*Y) 15 ->
          A=3-X -> B=K+A -> C=B-1 -> E=K-C -> E != 4 -> out K.
        %query all out _.";
    let mut answers = Vec::new();
    for k in 0..16 {
        // Outside this range x*(k-x) is already below -13.
        for x in -4..20 {
            if (-12..15).contains(&(x * (k - x))) {
                for e in [2 * k - x - 2, x - 2] {
                    if e != 4 {
                        answers.push(format!("out {k}"));
                    }
                }
            }
        }
    }
    answers.sort();
    let case = Case {
        text: text.into(),
        answers,
        typed: false,
    };
    let (cold, _) = verify(&case);
    let (actual, report) = run(&case, Mode::Defer, Pass::Profile);
    assert_eq!(actual, cold);
    assert!(report.reuse > 0 && report.reset > 0, "{report:?}");
}

#[test]
fn moving_comparisons_keep_original_decisions_and_hidden_rows() {
    // Reuse heap addresses with both link directions. Each admissible
    // private X contributes a witness even though only K is displayed.
    let text = "%rule edge : between (-4) 4 K -> between (-8) 9 X ->
                Y=K-X -> X<=Y -> X!=Y -> out K.
                %rule line : between (-4) 4 K -> between (-8) 9 X ->
                Y=X+K -> Y<X -> X!=(-1) -> out K.
                %rule cross : between (-4) 4 K -> between (-8) 9 X -> between (-5) 5 Y ->
                A=K-X -> B=0-Y -> A<=Y -> B>=X -> out K.
                %query all out _.";
    let mut answers = Vec::new();
    for k in -4..=4 {
        for x in -8..=9 {
            for holds in [x < k - x, x + k < x && x != -1] {
                if holds {
                    answers.push(format!("out {}", number(k)));
                }
            }
            // Crossed operands bound the sum of two distinct roots.
            for y in -5..=5 {
                if (k..=0).contains(&(x + y)) {
                    answers.push(format!("out {}", number(k)));
                }
            }
        }
    }
    answers.sort();
    verify(&Case {
        text: text.into(),
        answers,
        typed: false,
    });
}

#[test]
#[ignore = "whole DFS timing comparison"]
fn affine_search_cost() {
    println!("shape,size,choices,method,answers,steps,resumed,projections,conflicts,links,reuse,reset,undo,listeners,reads,unknown,words,projected_words,collect_ns,link_ns,read_ns,rollback_ns,rewind_ns,total_ns");
    for (shape, size, k) in [
        (Shape::Balanced, 8, 1),
        (Shape::Balanced, 8, 32),
        (Shape::Chain, 64, 32),
        (Shape::Balanced, 64, 32),
        (Shape::VaryFirst, 64, 32),
        (Shape::VaryMiddle, 32, 12),
        (Shape::Constrained, 64, 32),
        (Shape::Excluded, 64, 32),
        (Shape::Cycle, 64, 32),
        (Shape::Wide, 64, 32),
        (Shape::Dense, 16, 8),
        (Shape::Product, 16, 8),
        (Shape::Wait, 16, 8),
        (Shape::Dynamic, 64, 32),
        (Shape::Typed, 4, 8),
        (Shape::Sparse, 4, 8),
    ] {
        let case = family(shape, size, k);
        let (reference, _) = verify(&case);
        let mut times: [Vec<_>; METHODS.len()] = Default::default();
        for i in 0..17 {
            for j in 0..METHODS.len() {
                let m = (i + j) % METHODS.len();
                let (out, stats) = run(&case, METHODS[m], Pass::Timed);
                assert_eq!(out, reference);
                times[m].push(stats.elapsed_ns);
            }
        }
        for (method, mut timings) in METHODS.into_iter().zip(times) {
            timings.sort();
            let mut samples = (0..7)
                .map(|_| {
                    let (out, r) = run(&case, method, Pass::Profile);
                    assert_eq!(out, reference);
                    r
                })
                .collect::<Vec<_>>();
            samples.sort_by_key(|r| r.collect_ns);
            let r = &samples[3];
            println!("{shape:?},{size},{k},{method:?},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
                if shape==Shape::Wait {0} else {case.answers.len()},r.steps,r.resumed,r.projections,r.conflicts,r.links,r.reuse,r.reset,
                r.undo,r.listeners,r.reads,r.unknown,r.words,r.projected_words,r.collect_ns,r.link_ns,r.read_ns,r.rollback_ns,r.rewind_ns,timings[8]);
        }
    }
}

//! Experiment: filter a lazy uniform permutation of enclosing coordinates.
//! Each rank denotes one original question tuple. A tuple survives iff
//! at least one completely grounded clause has a checked LF completion.
use super::*;
use crate::{decoder, discovery, lf_parse};
use std::collections::{BTreeSet, HashMap};

struct Axis {
    slot: Id,
    width: usize,
    // Each distinct vector of dependent offsets owns consecutive ranks.
    lanes: Vec<Lane>,
}

struct Lane {
    end: usize,
    ranges: RankedRuns,
    members: Vec<(Id, bool, Word)>,
}

struct Product {
    axes: Vec<Axis>,
    size: usize,
}

impl Product {
    fn new(axes: Vec<Axis>) -> Result<Self, String> {
        let size = axes
            .iter()
            .try_fold(1usize, |n, a| n.checked_mul(a.width))
            .ok_or("rank space too large")?;
        Ok(Self { axes, size })
    }

    fn bind(&self, s: &mut State, p: &mut Pool, mut rank: usize) -> bool {
        fn bind(s: &mut State, slot: Id, value: Word) -> bool {
            let i = s.get(slot);
            match s.heap[i] {
                Term::Free => {
                    s.heap[i] = Term::Num(value);
                    true
                }
                Term::Num(old) => old == value,
                _ => unreachable!("non-scalar slot"),
            }
        }
        assert!(rank < self.size);
        for axis in &self.axes {
            let offset = rank % axis.width;
            let i = axis.lanes.partition_point(|lane| lane.end <= offset);
            let lane = &axis.lanes[i];
            let start = lane.end - lane.ranges.len();
            let n = lane.ranges.select(p, offset - start);
            rank /= axis.width;
            if !bind(s, axis.slot, n) {
                return false;
            }
            for &(id, reflected, mut value) in &lane.members {
                if reflected {
                    p.sub(&mut value, n)
                } else {
                    p.add(&mut value, n)
                }
                if !bind(s, id, value) {
                    return false;
                }
            }
        }
        true
    }
}

struct Branch {
    template: State,
    hidden: Product,
    copies: Vec<CopySlot>,
}

// Both indices are original clause cells. An anchor can be a visible
// member or the first private member of a signed affine class.
struct CopySlot {
    from: Id,
    inverse: affine::View,
    to: Id,
    view: affine::View,
}

impl CopySlot {
    fn bind(&self, s: &mut State, p: &mut Pool) -> Result<(), String> {
        let value = s.num(self.from, p).ok_or("unbound answer anchor")?;
        let root = self.inverse.eval(p, value);
        let x = self.view.eval(p, root);
        if !matches!(s.heap[self.to], Term::Free) {
            return Err("duplicate private coordinate".into());
        }
        s.heap[self.to] = Term::Num(x);
        Ok(())
    }
}

struct Plan<'a> {
    program: &'a Program,
    query: &'a Query,
    pool: Pool,
    public: Product,
    branches: Vec<Branch>,
}

// The finite claim concerns only these projected first-order clauses.
// Accept neither unresolved extents nor an implicit unsigned default.
struct Coordinate {
    spans: Vec<(Word, Word)>,
    root: Option<Id>,
    reflected: bool,
    offset: Word,
}

struct Bounds<'a> {
    state: &'a State,
    facts: &'a Constraints,
    projection: &'a affine::Projection,
    factored: bool,
    sparse: Option<(Id, Vec<(Word, Word)>)>,
}

fn image(p: &mut Pool, view: affine::View, (lo, hi): (Word, Word)) -> (Word, Word) {
    let (l, h) = if view.reflected { (hi, lo) } else { (lo, hi) };
    (view.eval(p, l), view.eval(p, h))
}

impl Bounds<'_> {
    // A product may bound a handful of runs without admitting any
    // enclosing window. The solver selects one original coordinate.
    // Transport its runs back to the shared root before reusing them.
    fn sparse(&mut self, p: &mut Pool, root: Id) -> Result<Vec<(Word, Word)>, String> {
        if self.sparse.is_none() {
            let projection = affine::Projection::collect(
                self.state,
                p,
                &self.facts.bounds,
                &self.facts.equations,
            )
            .map_err(|_| "inconsistent affine cover")?;
            let Ok(Some((slot, Candidates::Runs(runs)))) = projection.arithmetic_choice(
                self.state,
                p,
                self.facts.bounds.clone(),
                &self.facts.equations,
            ) else {
                return Err("missing finite cover".into());
            };
            let (r, f, _) = self.projection.coordinate(p, slot);
            let inverse = f.inverse(p);
            self.sparse = Some((
                r,
                runs.spans(p)
                    .into_iter()
                    .map(|span| image(p, inverse, span))
                    .collect(),
            ));
        }
        let (r, spans) = self.sparse.as_ref().unwrap();
        if *r != root {
            return Err("missing independent product cover".into());
        }
        Ok(spans.clone())
    }

    fn coordinate(&mut self, p: &mut Pool, slot: Id) -> Result<Option<Coordinate>, String> {
        let id = self.state.get(slot);
        if let Term::Num(n) = self.state.heap[id] {
            return Ok(Some(Coordinate {
                spans: vec![(n, n)],
                root: None,
                reflected: false,
                offset: n,
            }));
        }
        let (root, view, domain) = self.projection.coordinate(p, id);
        let d = domain.or_else(|| self.facts.bounds.get(&id));
        if d.is_some_and(|d| d.empty(p)) {
            return Ok(None);
        }
        let spans = if self.factored {
            match d.and_then(|d| d.ranked(p, vec![])) {
                Some(runs) if runs.len() == 0 => return Ok(None),
                Some(runs) => runs.spans(p),
                None => self.sparse(p, root)?,
            }
        } else {
            let d = d
                .filter(|d| d.bounded_below())
                .ok_or("missing lower bound")?;
            let w = d.window(p).ok_or("missing or excessive upper bound")?;
            let mut end = w.base;
            p.add(&mut end, Word::small(w.high));
            vec![(w.base, end)]
        };
        Ok(Some(Coordinate {
            spans: spans.into_iter().map(|span| image(p, view, span)).collect(),
            root: Some(root),
            reflected: view.reflected,
            offset: view.eval(p, zero()),
        }))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cover {
    Hull,
    Union,
    Affine,
    Factored,
}

fn axis(p: &mut Pool, slot: Id, spans: Vec<(Word, Word)>, cover: Cover) -> Result<Axis, String> {
    let ranges = RankedRuns::union(p, spans, cover == Cover::Hull)?;
    let width = ranges.len();
    if width == 0 {
        return Err("empty axis".into());
    }
    Ok(Axis {
        slot,
        width,
        lanes: vec![Lane {
            end: width,
            ranges,
            members: vec![],
        }],
    })
}

// Compare roots within each clause. Normalize every column's sign by
// its first nonconstant observation. Equal signatures then imply a
// common relative sign in every alternative. A pair of constants permits
// either orientation, but a fixed and a free slot must stay separate.
fn coordinates(
    p: &mut Pool,
    columns: BTreeMap<Id, Vec<Coordinate>>,
    positions: &BTreeMap<Id, usize>,
    cover: Cover,
) -> Result<Product, String> {
    let mut groups = BTreeMap::new();
    for (&slot, column) in &columns {
        let sign = column
            .iter()
            .find(|c| c.root.is_some())
            .is_some_and(|c| c.reflected);
        let signature = column
            .iter()
            .map(|c| c.root.map(|id| (id, sign != c.reflected)))
            .collect::<Vec<_>>();
        groups
            .entry(signature)
            .or_insert_with(Vec::new)
            .push((slot, sign));
    }
    let mut axes = Vec::new();
    for mut group in groups.into_values() {
        group.sort_unstable_by_key(|&(slot, _)| positions[&slot]);
        let (slot, sign) = group[0];
        let anchors = &columns[&slot];
        if group.len() == 1 {
            axes.push(axis(
                p,
                slot,
                anchors
                    .iter()
                    .flat_map(|a| a.spans.iter().copied())
                    .collect(),
                cover,
            )?);
            continue;
        }
        // Every tuple determines its offsets y_i − σ_i x, independent
        // of the clause and the number of private completions.
        let mut spans = HashMap::<Vec<Word>, Vec<(Word, Word)>>::new();
        for (j, a) in anchors.iter().enumerate() {
            let offsets = group[1..]
                .iter()
                .map(|&(v, s)| {
                    let mut d = columns[&v][j].offset;
                    if sign == s {
                        p.sub(&mut d, a.offset)
                    } else {
                        p.add(&mut d, a.offset)
                    }
                    d
                })
                .collect();
            spans
                .entry(offsets)
                .or_default()
                .extend_from_slice(&a.spans);
        }
        let mut lanes = spans.into_iter().collect::<Vec<_>>();
        lanes.sort_unstable_by(|(a, _), (b, _)| {
            a.iter()
                .zip(b)
                .find_map(|(&x, &y)| {
                    (x != y).then(|| {
                        if p.less(x, y) {
                            std::cmp::Ordering::Less
                        } else {
                            std::cmp::Ordering::Greater
                        }
                    })
                })
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        let mut result = Axis {
            slot,
            width: 0,
            lanes: vec![],
        };
        for (offsets, spans) in lanes {
            let ranges = RankedRuns::union(p, spans, false)?;
            result.width = result
                .width
                .checked_add(ranges.len())
                .ok_or("axis overflow")?;
            let members = group[1..]
                .iter()
                .zip(offsets)
                .map(|(&(id, s), d)| (id, s != sign, d))
                .collect();
            result.lanes.push(Lane {
                end: result.width,
                ranges,
                members,
            });
        }
        axes.push(result);
    }
    Product::new(axes)
}

impl<'a> Plan<'a> {
    fn new(program: &'a Program, k: &mut Kernel, cover: Cover) -> Result<Self, String> {
        let [query] = program.queries.as_slice() else {
            return Err("expected one query".into());
        };
        let (heap, setup) = query.instantiate();
        let Term::Call(name, args) = &heap[query.root] else {
            return Err("expected predicate".into());
        };
        if !query.typed(k)
            || !setup.is_empty()
            || args
                .iter()
                .any(|&x| !matches!(heap[x], Term::Num(_) | Term::Free))
        {
            return Err("expected direct scalar query".into());
        }
        // Inserted implicits have fresh heap addresses. Their positions in
        // the expanded spine determine rank and anchor order, just as for
        // explicitly supplied arguments. Repeated variables keep one axis.
        let mut positions = BTreeMap::new();
        for (i, &slot) in args.iter().enumerate() {
            if matches!(heap[slot], Term::Free) {
                positions.entry(slot).or_insert(i);
            }
        }
        let mut pool = k.pool().clone();
        let mut spans = BTreeMap::<Id, Vec<Coordinate>>::new();
        let factored = cover == Cover::Factored;
        let linked = factored || cover == Cover::Affine && positions.len() > 1;
        let mut branches = vec![];
        let mut found = false;
        'clause: for c in program
            .clauses
            .iter()
            .filter(|c| c.name == *name && c.head.len() == args.len())
        {
            found = true;
            let scalar_premises = c.spine.iter().all(|a| match a {
                Argument::Premise(i) => matches!(&c.nodes[*i], Term::Call(f, _)
                    if matches!(f.as_str(), "lt" | "ne" | "int_lt" | "int_ne")),
                _ => true,
            });
            if c.constructor.is_none() || !scalar_premises {
                return Err("unsupported clause".into());
            }
            let mut s = State {
                heap: heap.clone(),
                reconstruct: true,
                ..State::default()
            };
            let off = s.heap.len();
            let Some((facts, projection)) =
                s.project_clause(program, c, query.root, args, &mut pool, linked)?
            else {
                continue;
            };
            let mut range = Bounds {
                state: &s,
                facts: &facts,
                projection: &projection,
                factored,
                sparse: None,
            };
            let mut anchors = BTreeMap::new();
            if factored {
                for &slot in positions.keys() {
                    let id = s.get(slot);
                    if s.free(id) {
                        let (root, view, _) = projection.coordinate(&mut pool, id);
                        anchors.entry(root).or_insert((id, view));
                    }
                }
            }
            let mut hidden: Vec<Axis> = vec![];
            let mut copies: Vec<CopySlot> = Vec::new();
            for arg in &c.spine {
                let (Argument::Explicit(x) | Argument::Implicit(x)) = *arg else {
                    continue;
                };
                let id = s.get(off + x);
                if !s.free(id)
                    || positions.keys().any(|&slot| s.get(slot) == id)
                    || hidden.iter().any(|a| a.slot == id)
                    || copies.iter().any(|a| a.to == id)
                {
                    continue;
                }
                if factored {
                    let (root, view, _) = projection.coordinate(&mut pool, id);
                    if let Some(&(from, f)) = anchors.get(&root) {
                        copies.push(CopySlot {
                            from,
                            inverse: f.inverse(&mut pool),
                            to: id,
                            view,
                        });
                        continue;
                    }
                    anchors.insert(root, (id, view));
                }
                let Some(c) = range.coordinate(&mut pool, id)? else {
                    continue 'clause;
                };
                hidden.push(axis(&mut pool, id, c.spans, Cover::Union)?);
            }
            let mut region = vec![];
            for &slot in positions.keys() {
                let Some(span) = range.coordinate(&mut pool, slot)? else {
                    continue 'clause;
                };
                region.push((slot, span));
            }
            for (id, span) in region {
                spans.entry(id).or_default().push(span);
            }
            branches.push(Branch {
                template: s,
                hidden: Product::new(hidden)?,
                copies,
            });
        }
        if !found {
            return Err("missing projected clauses".into());
        }
        let mut public = if branches.is_empty() {
            Product {
                axes: vec![],
                size: 0,
            }
        } else if linked {
            coordinates(&mut pool, spans, &positions, cover)?
        } else {
            Product::new(
                spans
                    .into_iter()
                    .map(|(id, span)| {
                        axis(
                            &mut pool,
                            id,
                            span.into_iter().flat_map(|c| c.spans).collect(),
                            cover,
                        )
                    })
                    .collect::<Result<_, _>>()?,
            )?
        };
        public.axes.sort_unstable_by_key(|a| positions[&a.slot]);
        // bind consumes the low digit first. Give the first varying
        // source coordinate the high digit for lexicographic products.
        if factored {
            public.axes.reverse();
        }
        Ok(Self {
            program,
            query,
            pool,
            public,
            branches,
        })
    }

    // Exhaust only the private product for this key. All arguments are
    // ground before the first guard runs, and all gates are in ANF order.
    fn row(&mut self, k: &mut Kernel, pending: &mut Pending) -> Result<Option<String>, String> {
        let branch = &self.branches[pending.branch];
        let mut s = branch.template.clone();
        let p = &mut self.pool;
        let fits = self.public.bind(&mut s, p, pending.rank);
        if fits {
            assert!(branch.hidden.bind(&mut s, p, pending.row));
            for copy in &branch.copies {
                copy.bind(&mut s, p)?;
            }
        }
        pending.row += 1;
        if !fits || pending.row == branch.hidden.size {
            pending.row = 0;
            pending.branch += 1;
        }
        if !fits {
            return Ok(None);
        }
        while let Some(g) = s.goals.pop() {
            let Goal::Run(id) = g else {
                return Err("unexpected residual equation".into());
            };
            match s.call(id, self.program, p, false) {
                Step::Done => (),
                Step::Fail => return Ok(None),
                _ => return Err("incomplete ground membership".into()),
            }
        }
        let root = self.query.root;
        let cert = format!(
            "%check {} : {}.\n",
            s.evidence(root, p, 0, self.program)?,
            s.lf_term(root, p, 0, self.program)?
        );
        #[cfg(feature = "bench")]
        let timer = validation();
        lf_parse::check_answer(k, self.query, &cert)?;
        #[cfg(feature = "bench")]
        drop(timer);
        Ok(Some(
            s.answer(self.query, p, self.program)
                .map_err(|_| "missing ground answer")?,
        ))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Pending {
    rank: usize,
    branch: usize,
    row: usize,
}

#[derive(Debug, PartialEq, Eq)]
enum Progress {
    Found(String),
    Yield,
    Done,
}

#[derive(Default, Debug, PartialEq, Eq)]
struct Stats {
    ranks: usize,
    rows: usize,
    peak: usize,
    copied: usize,
}

struct Draws {
    left: usize,
    swaps: HashMap<usize, usize>,
    pending: Option<Pending>,
    stats: Stats,
}

impl Draws {
    fn new(n: usize) -> Self {
        Self {
            left: n,
            swaps: HashMap::new(),
            pending: None,
            stats: Stats::default(),
        }
    }

    // Absent entries are the identity permutation. After swapping with
    // the last rank, only the selected slot can require a new entry.
    fn remove(&mut self, slot: usize) -> usize {
        self.left -= 1;
        let rank = self.swaps.remove(&slot).unwrap_or(slot);
        if slot != self.left {
            let tail = self.swaps.remove(&self.left).unwrap_or(self.left);
            self.swaps.insert(slot, tail);
        }
        self.stats.ranks += 1;
        self.stats.peak = self.stats.peak.max(self.swaps.len());
        rank
    }

    fn next(
        &mut self,
        plan: &mut Plan<'_>,
        k: &mut Kernel,
        pick: &mut impl FnMut(usize) -> usize,
        mut fuel: usize,
    ) -> Result<Progress, String> {
        loop {
            if self.pending.is_none() && self.left == 0 {
                return Ok(Progress::Done);
            }
            if fuel == 0 {
                return Ok(Progress::Yield);
            }
            if self.pending.is_none() {
                self.pending = Some(Pending {
                    rank: self.remove(pick(self.left)),
                    branch: 0,
                    row: 0,
                });
            }
            fuel -= 1;
            self.stats.rows += 1;
            // Commit progress only after a decisive reply. This also keeps
            // a checker error from silently advancing to a different key.
            let mut pending = self.pending.unwrap();
            self.stats.copied += plan.branches[pending.branch].template.heap.len();
            let mark = plan.pool.mark();
            let answer = plan.row(k, &mut pending);
            plan.pool.rewind(mark);
            if let Some(answer) = answer? {
                self.pending = None;
                return Ok(Progress::Found(answer));
            }
            self.pending = (pending.branch < plan.branches.len()).then_some(pending);
        }
    }
}

fn parse(text: &str) -> (Kernel, Program) {
    let mut k = Kernel::new(1_000_000);
    let mut source = discovery::parser(text).unwrap();
    source.run(&mut k, false).unwrap();
    (k, source.into_program().0)
}

fn census(program: &Program, k: &mut Kernel, seed: u64) -> Vec<String> {
    let mode = decoder::Walk {
        mode: decoder::Mode::Answers,
        finite: true,
        weights: Default::default(),
        seed,
        adaptive: false,
        mutate: false,
        cold: false,
        log: false,
    };
    let mut p = k.pool().clone();
    let Some(output) = decoder::walk(
        &mode,
        program,
        &program.queries[0],
        &mut p,
        1_000_000,
        false,
        Some(k),
    )
    .unwrap() else {
        return Vec::new();
    };
    output.lines().map(str::to_owned).collect()
}

fn run(
    program: &Program,
    k: &mut Kernel,
    mut pick: impl FnMut(usize) -> usize,
    fuel: usize,
    cover: Cover,
) -> (Vec<String>, Stats) {
    let mut plan = Plan::new(program, k, cover).unwrap();
    let mut draws = Draws::new(plan.public.size);
    let mut answers = vec![];
    loop {
        match draws.next(&mut plan, k, &mut pick, fuel).unwrap() {
            Progress::Done => return (answers, draws.stats),
            Progress::Yield => (),
            Progress::Found(x) => {
                answers.push(x);
                if !program.queries[0].all {
                    return (answers, draws.stats);
                }
            }
        }
    }
}

#[test]
fn empty_support_is_distinct_from_a_nullary_answer() {
    for (body, expected) in [
        ("a : no_answer. b : no_answer.", vec!["no_answer"]),
        ("a : lt 1 0 -> no_answer.", vec![]),
    ] {
        let (mut k, program) = parse(&format!("no_answer : type. {body} %query all no_answer."));
        assert_eq!(census(&program, &mut k, 0), expected);
        assert_eq!(
            run(&program, &mut k, decoder::indices(0), 1, Cover::Affine).0,
            expected
        );
    }
}

#[test]
fn all_prefix_counts() {
    // 0,1,2,3 have respectively 2,1,0,3 witnesses. Each of the 24
    // permutations of the box is equiprobable, even across suspensions.
    let text = "p : nat -> type. a : p 0. b : p 0.
      c : pi (0 x : nat) (0 h : nat). lt x 4 -> lt h 5 -> ne x 2 -> lt h x -> p x.
      %query all p _.";
    prefixes(text, Cover::Union, ["p 0", "p 1", "p 3"]);
    // Two offset groups with different private multiplicities.
    // Clauses overlap at the first key. One rank is rejected.
    prefixes(
        "p : nat -> nat -> type. a : p 0 0. b : p 0 0.
        c : pi (0 x : nat) (0 h : nat). lt x 2 -> lt h 3 -> lt h x -> p x x.
        d : pi (0 x : nat). lt x 2 -> ne x 0 -> p x (add x 1).
        %query all p _ _.",
        Cover::Affine,
        ["p 0 0", "p 1 1", "p 1 2"],
    );
}

fn prefixes(text: &str, cover: Cover, expected: [&str; 3]) {
    let (mut k, prog) = parse(text);
    let mut counts = BTreeMap::new();
    for n in 0..24 {
        let order = |mut code: usize| {
            move |width: usize| {
                let i = code % width;
                code /= width;
                i
            }
        };
        let (xs, stats) = run(&prog, &mut k, order(n), 1, cover);
        assert_eq!(stats.ranks, 4);
        for fuel in [2, 3, usize::MAX] {
            assert_eq!(xs, run(&prog, &mut k, order(n), fuel, cover).0);
        }
        assert_eq!(
            xs.iter().map(String::as_str).collect::<BTreeSet<_>>(),
            BTreeSet::from(expected)
        );
        for i in 0..=xs.len() {
            *counts.entry(xs[..i].to_vec()).or_insert(0usize) += 1;
        }
    }
    assert_eq!(counts.len(), 1 + 3 + 6 + 6);
    for (prefix, n) in counts {
        assert_eq!(n, [24, 8, 4, 4][prefix.len()]);
    }
}

const WALK: &str = "walk : int -> int -> nat -> int -> type. one = 1. same : walk 0 0 one (-1).
        step : pi (0 x : int) (0 n : nat) (0 c : int) (0 t : int).
        lt -4 x -> lt x 4 -> lt n 4 -> lt -3 t -> lt t 3 ->
        ne x c -> lt (add x (mul t t)) n -> walk x x n c.
        %query all walk X X _ (-1).";
const MANY: &str =
    "p : nat -> type. c : pi (0 x : nat) (0 h : nat). lt x 32 -> lt h 16 -> p x. %query p _.";

const DIAGONAL: &str =
    "p : nat -> nat -> type. diag : pi (0 x : nat). lt x 64 -> p x x. %query p _ _.";
const SHIFTED: &str = "p : int -> int -> int -> type = x y k => lt -33 x & lt x 32 &
    lt -33 y & lt y 32 & not (ne (add x k) y). %query p _ _ (-7).";
const MIRROR: &str =
    "p : nat -> nat -> type = x y => lt x 64 & lt y 64 & not (ne (add x y) 63). %query p _ _.";
const CHAIN: &str = "p : nat -> nat -> nat -> nat -> type = x y z k =>
    lt x 16 & lt y 16 & lt z 16 & not (ne (add x k) y) & not (ne (add y z) 15).
    %query p _ _ _ 3.";
const OVERLAP: &str = "p : nat -> nat -> type.
    a : pi (0 x : nat) (0 y : nat) (0 h : nat). lt x 16 -> lt y 17 -> lt h 4 -> not (ne x y) -> p x y.
    b : pi (0 x : nat) (0 y : nat). lt x 24 -> lt y 25 -> not (ne x y) -> p x y.
    c : pi (0 x : nat) (0 y : nat). lt x 24 -> lt y 25 -> not (ne (add x 1) y) -> p x y.
    %query p _ _.";

#[test]
fn expanded_arguments_determine_the_ranks() {
    // The implicit signed coordinate is observable even when omitted.
    // Its heap slot can be fresh, but it remains the first coordinate.
    let relation = "p : {0 x : int} -> nat -> type.
        a : pi (0 x : int) (0 y : nat). lt -3 x -> lt x 1 -> lt y 3 ->
          not (ne (int_add x (of_nat y)) 0) -> p {x} y.
        b : p {0} 0.";
    for cover in [Cover::Union, Cover::Affine] {
        let sample = |query| {
            let (mut k, prog) = parse(&format!("{relation} %query all p {query}."));
            let (keys, stats) = run(&prog, &mut k, decoder::indices(8), 1, cover);
            assert_eq!(stats.ranks, if cover == Cover::Affine { 3 } else { 9 });
            assert_eq!(keys.len(), 3);
            assert_eq!(
                keys.iter().map(String::as_str).collect::<BTreeSet<_>>(),
                BTreeSet::from(["p {-2} 2", "p {-1} 1", "p {0} 0"])
            );
            keys
        };
        assert_eq!(sample("_"), sample("{_} _"));
    }
}

#[test]
fn affine_support_uses_one_rank_per_original_pair() {
    for (text, n) in [
        (DIAGONAL, 64),
        (MIRROR, 64),
        (SHIFTED, 57),
        (CHAIN, 13),
        (OVERLAP, 48),
    ] {
        let (mut k, program) = parse(&text.replace("%query ", "%query all "));
        let (mut keys, stats) = run(&program, &mut k, decoder::indices(7), 1, Cover::Affine);
        assert_eq!(stats.ranks, n);
        keys.sort();
        let mut checked = census(&program, &mut k, 7);
        checked.sort();
        assert_eq!(keys, checked);
    }
}

// Cargo runs tests from the package root. Read the same source as the
// CLI tests without making the example a compiler input.
fn triangle() -> String {
    std::fs::read_to_string("examples/pythagoras.no").expect("read triangle example")
}

#[test]
fn checked_support() {
    // Same statements as tests/answer_support.py, whose transparent
    // source enumeration is checked independently by Lean.
    let mut p = Pool::new();
    let lo = crate::anf::eval(&mut p, "**", Word::small(2), Word::small(270)).unwrap();
    let mut hi = lo;
    p.add(&mut hi, one());
    let wide = format!(
        "p : nat -> type = x => not (lt x {}) & not (lt {} x). %query all p _.",
        p.show(lo),
        p.show(hi)
    );
    for (text, n) in [
        (WALK, 14),
        (
            "p : nat -> nat -> type. one = 1. a : p one 1. %query all p X X.",
            1,
        ),
        ("p : nat -> type. one = 1. a : p one. %query all p 1.", 1),
        (triangle().replace("%query ", "%query all ").as_str(), 2),
        (&wide, 2),
        ("p : int -> type = x => lt 1 x & lt x 2. %query all p _.", 0),
        ("p : nat -> type = x => lt x 4 & ne x x. %query all p _.", 0),
    ] {
        let (mut k, prog) = parse(text);
        let (mut answers, _) = run(&prog, &mut k, decoder::indices(42), 1, Cover::Union);
        assert_eq!(answers.len(), n);
        answers.sort();
        let mut expected = census(&prog, &mut k, 42);
        expected.sort();
        assert_eq!(answers, expected);
    }
}

#[test]
fn overlapping_and_separated_projections() {
    // Duplicates in the overlap never receive a second rank. A gap too
    // wide for a machine index need not force enumeration of the gap.
    let mut p = Pool::new();
    let wide = crate::anf::eval(&mut p, "**", Word::small(2), Word::small(270)).unwrap();
    let left = "a : pi (0 x : int). lt -4 x -> lt x 2 -> p x.";
    let right = "b : pi (0 x : int). lt -2 x -> lt x 4 -> p x.";
    let mut ordered = vec![];
    for (a, b) in [(left, right), (right, left)] {
        let text = format!(
            "p : int -> type. {a} far : p {}. {b} %query all p _.",
            p.show(wide)
        );
        let (mut k, prog) = parse(&text);
        assert!(Plan::new(&prog, &mut k, Cover::Hull).is_err());
        let (mut xs, stats) = run(&prog, &mut k, decoder::indices(23), 1, Cover::Union);
        assert_eq!(stats.ranks, 8);
        ordered.push(xs.clone());
        xs.sort();
        let mut expected = census(&prog, &mut k, 23);
        expected.sort();
        assert_eq!(xs, expected);
    }
    assert_eq!(ordered[0], ordered[1]);
}

#[test]
fn bounded_work_and_errors() {
    let (mut k, program) = parse(MANY);
    let (xs, work) = run(&program, &mut k, decoder::indices(0), 1, Cover::Union);
    assert_eq!((xs.len(), work.ranks, work.rows), (1, 1, 1));
    for text in [
        "p : int -> type. c : pi (0 x : int). lt x 3 -> p x. %query p _.",
        "p : nat -> type. a : p 0. c : pi (0 t : nat). p 1. %query p _.",
        "p : nat -> type. c : p 0 -> p 1. %query p _.",
        "p : nat -> type. k : nat. c : lt k 1 -> p 0. %query p _.",
        "p : nat -> nat -> type. a : p 0 0.
         b : pi (0 x : nat) (0 h : int). lt x 4 -> lt h 3 -> p x x. %query p _ _.",
    ] {
        let (mut k, prog) = parse(text);
        assert!(Plan::new(&prog, &mut k, Cover::Union).is_err());
        assert!(Plan::new(&prog, &mut k, Cover::Affine).is_err());
        assert!(Plan::new(&prog, &mut k, Cover::Factored).is_err());
    }
    // A repeated variable crossing sorts may unify numerically while the
    // checked LF claim fails. A retry must see that same pending obligation.
    let (mut k, prog) = parse("p : nat -> int -> nat -> type. c : p 1 1 2. %query p X X _.");
    for cover in [Cover::Affine, Cover::Factored] {
        let mut plan = Plan::new(&prog, &mut k, cover).unwrap();
        let mut draws = Draws::new(plan.public.size);
        let mut pick = decoder::indices(1);
        for _ in 0..2 {
            assert!(draws.next(&mut plan, &mut k, &mut pick, 1).is_err());
            assert_eq!(draws.stats.ranks, 1);
            assert_eq!(draws.pending.unwrap().row, 0);
        }
    }
}

#[cfg(feature = "bench")]
#[test]
#[ignore = "wall time comparison"]
fn ambient_cost() {
    use std::time::Instant;
    let gaps = "p : nat -> type. first : p 0. last : p 4095. %query p _.";
    for (label, source, cover) in [
        (
            "dense",
            "p : nat -> type = x => lt x 256. %query p _.",
            Cover::Union,
        ),
        ("hidden", MANY, Cover::Union),
        ("signed", WALK, Cover::Union),
        ("triangle", triangle().as_str(), Cover::Union),
        ("gaps-hull", gaps, Cover::Hull),
        ("gaps-union", gaps, Cover::Union),
        ("diagonal", DIAGONAL, Cover::Union),
        ("diagonal-affine", DIAGONAL, Cover::Affine),
        ("mirror", MIRROR, Cover::Union),
        ("mirror-affine", MIRROR, Cover::Affine),
        ("shift", SHIFTED, Cover::Union),
        ("shift-affine", SHIFTED, Cover::Affine),
        ("chain", CHAIN, Cover::Union),
        ("chain-affine", CHAIN, Cover::Affine),
        ("overlap", OVERLAP, Cover::Union),
        ("overlap-affine", OVERLAP, Cover::Affine),
        ("triangle-affine", triangle().as_str(), Cover::Affine),
    ] {
        let (mut k, mut prog) = parse(source);
        prog.queries[0].all = true;
        let mut expected = census(&prog, &mut k, 0);
        expected.sort();
        let size = Plan::new(&prog, &mut k, cover).unwrap().public.size;
        for all in [false, true] {
            prog.queries[0].all = all;
            let mut samples = vec![vec![]; 6];
            for trial in 0..93 {
                let seed = trial % 31;
                for lazy in [trial % 2 == 0, trial % 2 != 0] {
                    let start = Instant::now();
                    let (mut answers, stats) = if lazy {
                        run(&prog, &mut k, decoder::indices(seed), usize::MAX, cover)
                    } else {
                        (census(&prog, &mut k, seed), Stats::default())
                    };
                    samples[usize::from(lazy)].push(start.elapsed().as_micros());
                    if lazy {
                        samples[2].push(stats.ranks as u128);
                        samples[3].push(stats.rows as u128);
                        samples[4].push(stats.peak as u128);
                        samples[5].push(stats.copied as u128);
                    }
                    if all {
                        answers.sort();
                        assert_eq!(answers, expected);
                    } else {
                        assert_eq!(answers.len(), 1);
                        assert!(expected.contains(&answers[0]));
                    }
                }
            }
            let median: Vec<_> = samples
                .iter_mut()
                .map(|xs| {
                    xs.sort();
                    xs[xs.len() / 2]
                })
                .collect();
            eprintln!(
                "{label} all={all} support={}/{} census_us={} lazy_us={} ranks={} rows={} peak={} copied={}",
                expected.len(),
                size,
                median[0],
                median[1],
                median[2],
                median[3],
                median[4],
                median[5]
            );
        }
    }
}

#[test]
fn offset_groups_survive_duplicates_aliases_and_mixed_signs() {
    let offset = format!("1{}", "0".repeat(90));
    let mut orders = vec![];
    let a = "a : pi (0 x : nat). lt x 5 -> p x (add x 1) x.";
    let b = "b : pi (0 x : nat) (0 h : nat). lt x 7 -> lt h 3 -> p x (add x 1) x.";
    let c = "c : pi (0 x : nat). lt x 5 -> p x x x.";
    for body in [format!("{a} {b} {c}"), format!("{c} {b} {a}")] {
        let src = format!("p : nat -> nat -> nat -> type. {body} d : p 1 2 1. %query all p X _ X.");
        let (mut k, program) = parse(&src);
        let (mut found, stats) = run(&program, &mut k, decoder::indices(12), 1, Cover::Affine);
        assert_eq!(stats.ranks, 12);
        orders.push(found.clone());
        found.sort();
        let mut expected = census(&program, &mut k, 12);
        expected.sort();
        assert_eq!(found, expected);
    }
    assert_eq!(orders[0], orders[1]);
    let wide = format!(
        "p : int -> int -> type.
        a : pi (0 x : int). lt -3 x -> lt x 3 -> ne x 0 -> p x (int_add x (-{offset})).
        b : pi (0 x : int). lt -3 x -> lt x 3 -> ne x 1 -> p x (int_add x {offset}).
        %query all p _ _."
    );
    let mixed = "p : nat -> nat -> type.
        a : pi (0 x : nat). lt x 7 -> p x x.
        b : pi (0 x : nat) (0 y : nat). lt x 7 -> lt y 7 -> not (ne (add x y) 6) -> p x y.
        %query all p _ _.";
    let unrelated = "p : nat -> nat -> type. diag : pi (0 x : nat). lt x 3 -> p x x.
        box : pi (0 x : nat) (0 y : nat). lt 6 x -> lt x 10 -> lt 6 y -> lt y 10 -> p x y.
        %query all p _ _.";
    for (text, size, n) in [(wide.as_str(), 10, 8), (mixed, 49, 13), (unrelated, 36, 12)] {
        let (mut k, program) = parse(text);
        let (mut found, stats) = run(&program, &mut k, decoder::indices(13), 1, Cover::Affine);
        assert_eq!((stats.ranks, found.len()), (size, n));
        if text == unrelated {
            assert_eq!(
                found,
                run(
                    &program,
                    &mut k,
                    decoder::indices(13),
                    usize::MAX,
                    Cover::Union
                )
                .0
            );
        }
        found.sort();
        let mut expected = census(&program, &mut k, 13);
        expected.sort();
        assert_eq!(found, expected);
    }
}

#[test]
fn checked_walk_requires_bounded_scalar_coordinates() {
    for (text, expected) in [
        (MIRROR, true),
        (SHIFTED, true),
        ("p : nat -> int -> type = x y => lt x 4 & not (ne (add x y) 3). %query p _ _.", true),
        ("p : int -> int -> type = x y => lt -2 x & lt -2 y & not (ne (add x y) 0). %query p _ _.", true),
        ("p : int -> type = x => lt x 4. %query p _.", false),
        ("p : nat -> type = x => lt x 4. %query p (X+1).", true),
        ("p : nat -> type = x => lt x 4. %query p (X+Y).", true),
        ("p : int -> type = x => lt -1 x & lt x 8. %query p (int_mul X X).", true),
        ("p : int -> type = x => lt -4 x & lt x 4. %query p (int_add X Y).", false),
        ("p : int -> type = x => lt -1 x & lt x 4. %query p (int_mul X Y).", false),
        ("p : nat -> type = x => lt x 4. %query p (X*0).", false),
        ("p : int -> type = x => not (ne x 4). %query p (int_mul X 2).", true),
        ("p : nat -> type. a : p 1. %query p (X+Y).", true),
        ("p : nat -> type. a : pi (0 h : nat). p 1. %query p _.", false),
        ("n : nat. p : nat -> type = x => lt x 4 & ne x n. %query p _.", false),
        ("p : int -> type = x => not (ne x 0). %query p (sub X X).", false),
        ("p : int -> int -> type = a z => lt -3 a & lt a 3 & ne a 0 &
          lt -4 z & lt z 4. %query p X (int_mul X Y).", true),
        ("p : int -> int -> type = a z => lt -3 a & lt a 3 &
          lt -4 z & lt z 4. %query p X (int_mul X Y).", false),
        ("p : int -> int -> type = a z => lt -1 a & lt a 4 & ne a 1 &
          lt -4 z & lt z 4. %query p (int_add X 1) (int_mul X Y).", true),
        ("p : int -> int -> type = a z => lt -1 a & lt a 4 & ne a 0 &
          lt -4 z & lt z 4. %query p (sub 1 X) (int_mul X Y).", false),
        ("one : nat = 1. p : nat -> type. a : pi (0 h : nat).
          lt h 3 -> p one. %query p _.", true),
        (DIAGONAL, true),
        (MANY, true),
        (WALK, false),
    ] {
        let (k, program) = parse(text);
        let mut pool = k.pool().clone();
        let q = &program.queries[0];
        assert_eq!(bounded_census(&program, q, &mut pool, false), expected, "{text}");
    }
}

#[test]
fn hidden_bounds_follow_incidence_in_any_order() {
    // A bounds B, which bounds C, and so on, even when the exposed
    // sums alternate between the left and right ends of the chain.
    let family = "p : int -> int -> int -> int -> int -> type = a b c d e =>
        lt -1 a & lt a 4 & lt -1 b & lt b 4 & lt -1 c & lt c 4 &
        lt -1 d & lt d 4 & lt -1 e & lt e 4.";
    let mut sums = ["(A+B)", "(C+D)", "(B+C)", "(D+E)"];
    for _ in 0..sums.len() {
        let text = format!("{family} %query p A {}.", sums.join(" "));
        let (k, program) = parse(&text);
        let mut pool = k.pool().clone();
        let q = &program.queries[0];
        assert!(bounded_census(&program, q, &mut pool, false), "{text}");
        assert!(!bounded_census(&program, q, &mut pool, true), "{text}");
        sums.rotate_left(1);
    }
}

#[cfg(feature = "bench")]
#[path = "first.rs"]
mod first;

#[cfg(feature = "bench")]
pub(crate) use first::validation;

// The checked row evaluator supplies the decision table to Lean. Compare
// every full call to a second execution in single-row slices so its event
// trace is observable without instrumentation in the search loop.
#[cfg(feature = "bench")]
#[test]
#[ignore = "cross-check the cursor with Lean"]
fn cursor_steps() -> std::io::Result<()> {
    use std::io::Write;
    use std::process::{Command, Stdio};

    fn line(out: &mut String, words: impl IntoIterator<Item = usize>) {
        out.push_str(
            &words
                .into_iter()
                .map(|n| n.to_string())
                .collect::<Vec<_>>()
                .join(" "),
        );
        out.push('\n');
    }

    let mut input = String::new();
    let mut expected = String::new();
    let mut retries = 0;
    let mut late_error = false;
    let mut attempts = [0; 4];
    for source in [
        "p : nat -> type. empty : pi (0 x : nat). lt x 0 -> p x. %query all p _.",
        "p : type. a : p. %query all p.",
        "p : nat -> type = x => lt x 2 & ne x x. %query all p _.",
        // The first branch overlaps a later one, but only the last
        // private row succeeds. A mismatched public argument skips all three.
        "p : nat -> type.
         a : pi (0 h : nat). lt h 3 -> lt 3 (mul h h) -> p 0.
         b : p 0.
         c : pi (0 x h : nat). lt x 4 -> lt h 3 -> ne (mul x x) 4 -> lt h x -> p x.
         %query all p _.",
        // The repeated name unifies numerically but its LF types differ.
        // The error occurs after a rollover and two private rejections.
        "p : nat -> int -> nat -> type.
         a : lt 1 0 -> p 1 1 2.
         b : pi (0 h : nat). lt h 3 -> lt 2 (mul h h) -> p 1 1 3.
         %query all p X X _.",
    ] {
        let (mut kernel, program) = parse(source);
        let mut plan = Plan::new(&program, &mut kernel, Cover::Factored).unwrap();
        let size = plan.public.size;
        let widths: Vec<_> = plan.branches.iter().map(|b| b.hidden.size).collect();
        let mut table = Vec::new();
        for rank in 0..size {
            for (branch, &width) in widths.iter().enumerate() {
                let mark = plan.pool.mark();
                let mut state = plan.branches[branch].template.clone();
                let fits = plan.public.bind(&mut state, &mut plan.pool, rank);
                plan.pool.rewind(mark);
                for row in 0..width {
                    let mut cursor = Pending { rank, branch, row };
                    let answer = plan.row(&mut kernel, &mut cursor);
                    plan.pool.rewind(mark);
                    let code = match (fits, &answer) {
                        (false, Ok(None)) => 0,
                        (true, Ok(None)) => 1,
                        (true, Ok(Some(_))) => 2,
                        (true, Err(_)) => 3,
                        _ => panic!("mismatched public binding emitted a result"),
                    };
                    table.push((code, answer));
                }
            }
        }
        // All possible live slot choices, including repeated slots
        // that now refer to the rank moved from the end of the deck.
        for mut code in 0..(1..=size).product::<usize>() {
            let slots: Vec<_> = (1..=size)
                .rev()
                .map(|n| {
                    let i = code % n;
                    code /= n;
                    i
                })
                .collect();
            for budgets in [
                &[0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0][..],
                &[2, 0, 3, 5, 0, 9, 9, 0],
                &[32, 32, 32, 32, 32, 0],
            ] {
                line(
                    &mut input,
                    [size, widths.len(), budgets.len()]
                        .into_iter()
                        .chain(widths.iter().copied())
                        .chain(slots.iter().copied())
                        .chain(budgets.iter().copied())
                        .chain(table.iter().map(|(code, _)| *code)),
                );
                let mut full = Draws::new(size);
                let mut single = Draws::new(size);
                let mut pick = |n: usize| slots[size - n];
                let mut failed = None;
                for &fuel in budgets {
                    let result = full.next(&mut plan, &mut kernel, &mut pick, fuel);
                    let mut events = vec![];
                    let end = single.stats.rows + fuel;
                    loop {
                        let pending = single.pending.or_else(|| {
                            if single.left == 0 {
                                return None;
                            }
                            let slot = slots[size - single.left];
                            let rank = single.swaps.get(&slot).copied().unwrap_or(slot);
                            Some(Pending {
                                rank,
                                branch: 0,
                                row: 0,
                            })
                        });
                        let before = single.stats.rows;
                        let step = single.next(
                            &mut plan,
                            &mut kernel,
                            &mut pick,
                            usize::from(before < end),
                        );
                        let spent = usize::from(before < end && pending.is_some());
                        assert_eq!(single.stats.rows, before + spent);
                        if single.stats.rows != before {
                            let Pending { rank, branch, row } = pending.unwrap();
                            let i = rank * widths.iter().sum::<usize>()
                                + widths[..branch].iter().sum::<usize>()
                                + row;
                            let (outcome, answer) = &table[i];
                            match (&step, answer) {
                                (Ok(Progress::Found(x)), Ok(Some(y))) => assert_eq!(x, y),
                                (Err(x), Err(y)) => {
                                    assert_eq!(x, y);
                                    assert_eq!(single.pending, pending);
                                    late_error |= branch > 0 && row > 0;
                                    if failed == pending {
                                        retries += 1;
                                    }
                                    failed = pending;
                                }
                                (Ok(Progress::Yield | Progress::Done), Ok(None)) => {}
                                _ => panic!("cursor and row disagree: {step:?}, {answer:?}"),
                            }
                            attempts[*outcome] += 1;
                            events.extend([rank, branch, row, *outcome]);
                        }
                        if !matches!(step, Ok(Progress::Yield)) || single.stats.rows == end {
                            assert_eq!(step, result);
                            break;
                        }
                    }
                    assert_eq!(full.left, single.left);
                    assert_eq!(full.pending, single.pending);
                    assert_eq!(full.swaps, single.swaps);
                    assert_eq!(full.stats, single.stats);
                    let status = match result {
                        Ok(Progress::Done) => 0,
                        Ok(Progress::Yield) => 1,
                        Ok(Progress::Found(_)) => 2,
                        Err(_) => 3,
                    };
                    let cursor = full
                        .pending
                        .map_or([0; 3], |c| [c.rank + 1, c.branch, c.row]);
                    line(
                        &mut expected,
                        [status, full.stats.ranks, full.stats.rows]
                            .into_iter()
                            .chain(cursor)
                            .chain(events),
                    );
                }
            }
        }
    }
    assert!(attempts.iter().all(|&n| n > 0) && retries > 0 && late_error);
    let mut lean = Command::new("lake")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/formal"))
        .args([
            "env",
            "lean",
            "-DwarningAsError=true",
            "--run",
            "CursorCases.lean",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    lean.stdin.take().unwrap().write_all(input.as_bytes())?;
    let reply = lean.wait_with_output()?;
    assert!(reply.status.success());
    let actual = String::from_utf8(reply.stdout).unwrap();
    assert_eq!(expected.lines().count(), actual.lines().count());
    for (i, (want, got)) in expected.lines().zip(actual.lines()).enumerate() {
        assert_eq!(want, got, "cursor call {i}");
    }
    println!(
        "{} cursor plans, {} calls, {} checks, {} retries",
        input.lines().count(),
        expected.lines().count(),
        attempts.iter().sum::<usize>(),
        retries
    );
    Ok(())
}

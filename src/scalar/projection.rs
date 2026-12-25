//! Necessary conditions on a separator, derived from the original factors.
//! For every valid assignment, each wire belongs to its hull, its residue
//! mask and its interval cover. Each transfer preserves these three facts
//! independently. Meeting constraints never discards a valid witness.
use super::*;
use crate::number::one;
use std::collections::VecDeque;

#[cfg(all(test, feature = "bench"))]
#[path = "planning.rs"]
mod planning;

pub(super) struct Projection {
    pub interval: usize,
    pub residues: usize,
    pub work: Work,
    pub candidates: Vec<Word>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Span(Word, Word);
impl Span {
    fn meet(self, p: &Pool, other: Self) -> Self {
        Self(
            if p.less(self.0, other.0) {
                other.0
            } else {
                self.0
            },
            if p.less(other.1, self.1) {
                other.1
            } else {
                self.1
            },
        )
    }
    fn empty(self, p: &Pool) -> bool {
        p.less(self.1, self.0)
    }
    fn width(self, p: &mut Pool) -> Option<usize> {
        let mut n = self.1;
        p.sub(&mut n, self.0);
        n.index_value()?.checked_add(1)
    }
    fn mask(self, p: &mut Pool) -> u64 {
        match self.width(p) {
            Some(n) if n < 64 => (u64::MAX >> (64 - n)).rotate_left(p.residue64(self.0)),
            _ => u64::MAX,
        }
    }
    fn image(self, p: &mut Pool, op: Op, y: Span) -> Self {
        // Inputs are clipped to the natural wire range before multiplication.
        let (l, h) = if op == Op::Sub {
            (y.1, y.0)
        } else {
            (y.0, y.1)
        };
        Self(op.eval(p, self.0, l), op.eval(p, self.1, h))
    }
}

// Ordered, disjoint runs. Images of ordered runs stay ordered up to a
// reversal for the subtrahend. Merge overlaps before the next transfer.
fn runs(p: &Pool, spans: impl IntoIterator<Item = Span>) -> Vec<Span> {
    let mut out: Vec<Span> = Vec::new();
    for s in spans {
        if s.empty(p) {
            continue;
        }
        if let Some(last) = out.last_mut() {
            if !p.less(last.1, s.0) {
                if p.less(last.1, s.1) {
                    last.1 = s.1
                }
                continue;
            }
        }
        out.push(s);
    }
    out
}

fn intersect(p: &Pool, a: &[Span], b: &[Span]) -> Vec<Span> {
    let mut out = Vec::new();
    let (mut x, mut y) = (0, 0);
    while x < a.len() && y < b.len() {
        let c = a[x].meet(p, b[y]);
        if !c.empty(p) {
            out.push(c)
        }
        if p.less(a[x].1, b[y].1) {
            x += 1
        } else {
            y += 1
        }
    }
    out
}

#[derive(Clone, PartialEq, Eq)]
struct Cover {
    hull: Span,
    mask: u64,
    runs: Vec<Span>,
}
impl Cover {
    fn interval(p: &mut Pool, hull: Span) -> Self {
        Self {
            hull,
            mask: hull.mask(p),
            runs: vec![hull],
        }
    }
    fn meet(&mut self, p: &mut Pool, b: &Self) {
        self.hull = self.hull.meet(p, b.hull);
        self.mask &= b.mask & self.hull.mask(p);
        self.runs = intersect(p, &self.runs, &b.runs);
    }
    fn omit(&mut self, p: &mut Pool, n: Word) {
        let mut left = n;
        p.sub(&mut left, one());
        let mut right = n;
        p.add(&mut right, one());
        let pieces = runs(p, [Span(self.hull.0, left), Span(right, self.hull.1)]);
        self.runs = intersect(p, &self.runs, &pieces);
    }
    fn image(&self, p: &mut Pool, op: Op, y: &Self) -> Self {
        // Project one operand's runs against the other operand's hull
        // in each direction. The true image lies in both unions. This
        // avoids forming the Cartesian product of exclusion lists.
        let left = self
            .runs
            .iter()
            .map(|x| x.image(p, op, y.hull))
            .collect::<Vec<_>>();
        let mut right = y
            .runs
            .iter()
            .map(|s| self.hull.image(p, op, *s))
            .collect::<Vec<_>>();
        if op == Op::Sub {
            right.reverse()
        }
        Self {
            hull: self.hull.image(p, op, y.hull),
            mask: op.residues(self.mask, y.mask),
            runs: intersect(p, &runs(p, left), &runs(p, right)),
        }
    }
}

fn step(
    r: Relation,
    p: &mut Pool,
    state: &mut [Cover],
    fuel: &mut usize,
) -> Result<Vec<Id>, String> {
    let ports = r.ports();
    for &id in ports {
        spend(fuel, state[id].runs.len() + 1)?;
    }
    let old: Vec<_> = ports.iter().map(|&id| state[id].clone()).collect();
    let mut narrow = |v: Id, rhs: Cover, p: &mut Pool| state[v].meet(p, &rhs);
    match r {
        Relation::Domain(..) => (),
        Relation::Equal([x, y]) => {
            narrow(x, old[1].clone(), p);
            narrow(y, old[0].clone(), p);
        }
        Relation::Different(_, [x, y]) if x == y => {
            state[x] = Cover::interval(p, Span(one(), zero()));
        }
        Relation::Different(_, [x, y]) => {
            if old[1].hull.0 == old[1].hull.1 {
                state[x].omit(p, old[1].hull.0);
            }
            if old[0].hull.0 == old[0].hull.1 {
                state[y].omit(p, old[0].hull.0);
            }
        }
        Relation::Between([_, _, v]) => {
            narrow(v, Cover::interval(p, Span(old[0].hull.0, old[1].hull.1)), p);
        }
        Relation::Less(_, [x, y]) | Relation::AtMost([x, y]) => {
            let lo = old[0].hull.0;
            let h = old[1].hull.1;
            let mut hi = h;
            let mut l = lo;
            if matches!(r, Relation::Less(..)) {
                p.sub(&mut hi, one());
                p.add(&mut l, one());
            }
            narrow(x, Cover::interval(p, Span(lo, hi)), p);
            narrow(y, Cover::interval(p, Span(l, h)), p);
        }
        Relation::Define(Equation {
            op,
            ports: [x, y, z],
            ..
        }) => {
            narrow(z, old[0].image(p, op, &old[1]), p);
            match op {
                Op::Add => {
                    narrow(x, old[2].image(p, Op::Sub, &old[1]), p);
                    narrow(y, old[2].image(p, Op::Sub, &old[0]), p);
                }
                Op::Sub => {
                    narrow(x, old[2].image(p, Op::Add, &old[1]), p);
                    narrow(y, old[0].image(p, Op::Sub, &old[2]), p);
                }
                Op::Mul => (),
            }
        }
    }
    Ok(ports
        .iter()
        .copied()
        .zip(old)
        .filter_map(|(id, prev)| (state[id] != prev).then_some(id))
        .collect())
}

#[derive(Default)]
pub(super) struct Work {
    visits: usize,
    reads: usize,
    deductions: usize,
    pub(super) reuses: usize,
    changed: usize,
    irrelevant: usize,
}

impl std::fmt::Display for Work {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "visits={} reads={} deductions={} reuses={} changed={} irrelevant={}",
            self.visits, self.reads, self.deductions, self.reuses, self.changed, self.irrelevant
        )
    }
}

// Only one plan can own a cache. A reason asserts that every solution
// satisfying its pin assumptions has its cut value in the conclusion.
// Its derivation uses original wire identities throughout, including
// reversed subtraction and translation. A planner representative would
// need the inverse view before it could be used here.
struct Reason {
    factors: Vec<usize>,
    requires: Vec<(Id, Word)>,
    conclusion: Cover,
}
impl Reason {
    fn applies(&self, pins: &[Option<Word>]) -> bool {
        self.requires.iter().all(|&(id, n)| pins[id] == Some(n))
    }
}

struct Derivation<'a> {
    state: Vec<Cover>,
    pending: Vec<bool>,
    work: &'a mut Work,
}

impl Derivation<'_> {
    fn derive(
        &mut self,
        graph: &Graph<'_>,
        p: &mut Pool,
        cut: Option<Id>,
        part: &[usize],
        fuel: &mut usize,
    ) -> Result<Vec<(usize, Vec<Id>)>, String> {
        let state = &mut self.state;
        let pending = &mut self.pending;
        let mut todo = VecDeque::new();
        for &i in part {
            pending[i] = true;
            todo.push_back(i);
        }
        let mut proof = Vec::new();
        while let Some(i) = todo.pop_front() {
            pending[i] = false;
            self.work.visits += 1;
            let changed = step(graph.factors[i].relation, p, state, fuel)?;
            if changed.is_empty() {
                continue;
            }
            if changed.iter().any(|&id| state[id].hull.empty(p)) {
                proof.push((i, changed));
                break;
            }
            for &id in &changed {
                // The cut and constants are the only shared wires. Each other
                // wire's complete incidence list belongs to this component.
                if Some(id) == cut || matches!(graph.wires[id].source, Source::Constant(_)) {
                    continue;
                }
                self.work.reads += graph.wires[id].incident.len();
                spend(fuel, graph.wires[id].incident.len())?;
                for &j in &graph.wires[id].incident {
                    if !pending[j] && i != j {
                        pending[j] = true;
                        todo.push_back(j);
                    }
                }
            }
            proof.push((i, changed));
        }
        Ok(proof)
    }
}

// Slice backwards from the cut and any discovered contradiction. Prior
// visits matter only when they changed an operand of a retained transfer.
// Replay starts from scratch with only the pins in this slice.
fn slice(
    graph: &Graph<'_>,
    p: &Pool,
    cut: Id,
    trace: Vec<(usize, Vec<Id>)>,
    state: &[Cover],
    needed: &mut [bool],
    pins: &[Option<Word>],
) -> (Vec<usize>, Vec<(Id, Word)>) {
    let mut factors = Vec::new();
    let mut requires = Vec::new();
    needed[cut] = true;
    for (i, changed) in trace.into_iter().rev() {
        if changed.iter().any(|&v| {
            let d = &state[v];
            needed[v] || d.hull.empty(p) || d.mask == 0 || d.runs.is_empty()
        }) {
            factors.push(i);
            for &v in graph.factors[i].relation.ports() {
                if !needed[v] {
                    needed[v] = true;
                    if let Some(value) = pins[v] {
                        requires.push((v, value))
                    }
                }
            }
        }
    }
    factors.reverse();
    (factors, requires)
}

// Replay all deductions from the original relations. Only the checker
// contributes restrictions to the separator, never the planner's state.
fn replay(
    graph: &Graph<'_>,
    p: &mut Pool,
    proof: &[usize],
    cut: Id,
    state: &mut [Cover],
    fuel: &mut usize,
) -> Result<Cover, String> {
    let mut impossible_mask = false;
    let mut impossible_runs = false;
    for &i in proof {
        for id in step(graph.factors[i].relation, p, state, fuel)? {
            let d = &state[id];
            if d.hull.empty(p) {
                return Ok(d.clone());
            }
            impossible_mask |= d.mask == 0;
            impossible_runs |= d.runs.is_empty();
        }
    }
    let mut out = state[cut].clone();
    if impossible_mask {
        out.mask = 0;
    }
    if impossible_runs {
        out.runs.clear();
    }
    Ok(out)
}

struct Component {
    factors: Vec<usize>,
    ports: Vec<Id>,
    reason: Option<Reason>,
}

// Keep at most the last checked projection per component. A cache belongs
// to this graph, bit width and separator for its entire lifetime.
pub(super) struct Cache<'g, 'a> {
    graph: &'g Graph<'a>,
    bits: usize,
    cut: Id,
    groups: Vec<Component>,
    previous: Vec<Option<Word>>,
}

impl<'g, 'a> Cache<'g, 'a> {
    pub(super) fn new(graph: &'g Graph<'a>, bits: usize, cut: Id, parts: Vec<Vec<usize>>) -> Self {
        let mut seen = vec![None; graph.wires.len()];
        let groups = parts
            .into_iter()
            .enumerate()
            .map(|(i, factors)| {
                let ports = factors
                    .iter()
                    .flat_map(|&f| graph.factors[f].relation.ports().iter().copied())
                    .filter(|&v| seen[v].replace(i) != Some(i))
                    .collect();
                Component {
                    factors,
                    ports,
                    reason: None,
                }
            })
            .collect();
        Self {
            graph,
            bits,
            cut,
            groups,
            previous: Vec::new(),
        }
    }

    pub(super) fn scope(&self) -> (&'g Graph<'a>, usize, Id) {
        (self.graph, self.bits, self.cut)
    }

    pub(super) fn guards(&self) -> &[usize] {
        &self.groups.last().unwrap().factors
    }

    pub(super) fn clear(&mut self) {
        for group in &mut self.groups {
            group.reason = None;
        }
    }

    pub(super) fn project(
        &mut self,
        p: &mut Pool,
        pins: &[Option<Word>],
        fuel: &mut usize,
    ) -> Result<Projection, String> {
        let (graph, bits, cut) = self.scope();
        let mut work = Work {
            irrelevant: pins.iter().flatten().count(),
            changed: self
                .previous
                .iter()
                .zip(pins)
                .filter(|(a, b)| a != b)
                .count(),
            ..Work::default()
        };
        let mut max = one();
        for _ in 0..bits {
            let b = max;
            p.add(&mut max, b);
        }
        p.sub(&mut max, one());
        let initial = Cover::interval(p, Span(zero(), max));
        let mut summary = initial.clone();
        let mut needed = vec![false; graph.wires.len()];
        let blank = Cover {
            hull: initial.hull,
            mask: initial.mask,
            runs: Vec::new(),
        };
        let state = vec![blank; graph.wires.len()];
        let mut checked = state.clone();
        let mut discovery = Derivation {
            state,
            pending: vec![false; graph.factors.len()],
            work: &mut work,
        };
        for Component {
            factors: part,
            ports,
            reason: cache,
        } in &mut self.groups
        {
            if part.is_empty() {
                continue;
            }
            // Added bindings may make a weak projection more precise.
            // Changed or removed bindings matter only if the proof reads them.
            let reuse = cache
                .as_ref()
                .is_some_and(|r| r.conclusion != initial && r.applies(pins))
                && !ports
                    .iter()
                    .any(|&id| pins[id].is_some() && self.previous[id].is_none());
            if reuse {
                discovery.work.reuses += 1;
            } else {
                // Shared literals and the cut may have acquired contradictory
                // bounds in another group. Reset every input of this proof,
                // including the cut when this group is disconnected.
                checked[cut] = initial.clone();
                discovery.state[cut] = initial.clone();
                for &v in ports.iter() {
                    needed[v] = false;
                    checked[v] = match graph.wires[v].source {
                        Source::Constant(n) => Cover::interval(p, Span(n, n)),
                        _ => initial.clone(),
                    };
                    discovery.state[v] = match pins[v] {
                        Some(n) => Cover::interval(p, Span(n, n)),
                        None => checked[v].clone(),
                    };
                }
                let trace = discovery.derive(graph, p, Some(cut), part, fuel)?;
                spend(fuel, trace.len())?;
                let (factors, requires) =
                    slice(graph, p, cut, trace, &discovery.state, &mut needed, pins);
                for &(v, n) in &requires {
                    checked[v] = Cover::interval(p, Span(n, n));
                }
                let conclusion = replay(graph, p, &factors, cut, &mut checked, fuel)?;
                *cache = Some(Reason {
                    factors,
                    requires,
                    conclusion,
                });
            }
            let reason = cache.as_ref().unwrap();
            // A pinned private wire belongs to exactly one group.
            discovery.work.irrelevant -= reason.requires.len();
            if !reuse {
                discovery.work.deductions += reason.factors.len();
            }
            let result = &reason.conclusion;
            spend(fuel, summary.runs.len() + result.runs.len())?;
            summary.meet(p, result);
        }
        self.previous = pins.to_vec();
        let interval = if summary.hull.empty(p) {
            0
        } else {
            summary.hull.width(p).ok_or("separator interval too wide")?
        };
        spend(fuel, interval)?;
        let mut candidates = Vec::new();
        let mut residues = 0;
        let mut run = 0;
        let mut v = summary.hull.0;
        for _ in 0..interval {
            if summary.mask & (1 << p.residue64(v)) != 0 {
                residues += 1;
                while run < summary.runs.len() && p.less(summary.runs[run].1, v) {
                    run += 1
                }
                if run < summary.runs.len() && !p.less(v, summary.runs[run].0) {
                    candidates.push(v);
                }
            }
            p.add(&mut v, one());
        }
        Ok(Projection {
            interval,
            residues,
            work,
            candidates,
        })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{discovery, lf::Kernel};

    #[test]
    fn replay_needs_only_the_assumptions_read_by_the_reason() {
        let text = "%rule r : between 0 3 I -> I != 1 -> I < H -> S=K+3*I -> tile S K H. %query tile _ _ _.";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut p = kernel.pool().clone();
        let [cut, k, h] = graph.boundary[..] else {
            panic!()
        };
        let mut cache = Cache::new(&graph, 16, cut, vec![(0..graph.factors.len()).collect()]);
        let mut pins = vec![None; graph.wires.len()];
        pins[k] = Some(Word::small(5));
        pins[h] = Some(Word::small(20));
        let values = cache
            .project(&mut p, &pins, &mut 100_000)
            .unwrap()
            .candidates;
        assert!(values == [5, 11, 14].map(Word::small));
        let reason = cache.groups[0].reason.as_ref().unwrap();
        assert!(reason.requires == [(k, Word::small(5))]);
        pins[h] = None;
        assert!(reason.applies(&pins));
        let mut state = graph
            .wires
            .iter()
            .enumerate()
            .map(|(v, w)| {
                let domain = match w.source {
                    Source::Constant(n) => Span(n, n),
                    _ => pins[v].map_or(Span(zero(), Word::small(65535)), |n| Span(n, n)),
                };
                Cover::interval(&mut p, domain)
            })
            .collect::<Vec<_>>();
        let checked = replay(
            &graph,
            &mut p,
            &reason.factors,
            cut,
            &mut state,
            &mut 100_000,
        )
        .unwrap();
        assert!(checked == reason.conclusion);
        pins[k] = Some(Word::small(9));
        assert!(!reason.applies(&pins));
        let values = cache
            .project(&mut p, &pins, &mut 100_000)
            .unwrap()
            .candidates;
        assert!(values == [9, 15, 18].map(Word::small));
    }

    #[test]
    fn projections_keep_every_witness_under_translation_and_reflection() {
        for stride in [1, 3, 5, 8, 65] {
            for op in ["+", "-"] {
                let text = format!("%rule split : between 0 3 I -> I != 1 -> between 0 2 J -> S=13+{stride}*I{op}J -> r S I J. %query r _ _ _.");
                let mut k = Kernel::new(100_000);
                let mut parser = discovery::parser(&text).unwrap();
                parser.run(&mut k, false).unwrap();
                let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
                let parts = vec![(0..g.factors.len()).collect()];
                let projected = Cache::new(&g, 16, g.boundary[0], parts)
                    .project(
                        &mut k.pool().clone(),
                        &vec![None; g.wires.len()],
                        &mut 100_000,
                    )
                    .unwrap();
                let mut expected = Vec::new();
                for i in [0, 2, 3] {
                    let n = 13 + stride * i;
                    for j in 0..3 {
                        expected.push(if op == "+" { n + j } else { n - j });
                    }
                }
                expected.sort_unstable();
                expected.dedup();
                assert!(expected
                    .iter()
                    .all(|&v| projected.candidates.contains(&Word::small(v))));
                assert!(projected.work.deductions > 0);
                assert_eq!(projected.interval, 3 * stride + 3);
                assert!(projected.residues <= projected.interval);
                if stride <= 8 {
                    assert_eq!(
                        projected
                            .candidates
                            .iter()
                            .map(|v| v.index_value().unwrap())
                            .collect::<Vec<_>>(),
                        expected
                    );
                }
            }
        }
    }
}

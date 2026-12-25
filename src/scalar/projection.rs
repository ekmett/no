//! Necessary conditions on a separator, derived from the original factors.
//! For every valid assignment, each wire belongs to its hull, its residue
//! mask and its interval cover. Each transfer preserves these three facts
//! independently. Meeting constraints never discards a valid witness.
use super::*;
use crate::number::one;
use std::collections::VecDeque;

pub(super) struct Projection {
    pub interval: usize,
    pub residues: usize,
    pub steps: usize,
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

// A proof is just an ordered sequence of original factor IDs. Omitting
// a visit that changed no wire leaves all subsequent inputs unchanged.
fn derive(
    graph: &Graph<'_>,
    p: &mut Pool,
    cut: Id,
    part: &[usize],
    state: &mut [Cover],
    pending: &mut [bool],
    fuel: &mut usize,
) -> Result<Vec<usize>, String> {
    let mut todo = VecDeque::new();
    for &i in part {
        pending[i] = true;
        todo.push_back(i);
    }
    let mut proof = Vec::new();
    while let Some(i) = todo.pop_front() {
        pending[i] = false;
        let changed = step(graph.factors[i].relation, p, state, fuel)?;
        if !changed.is_empty() {
            proof.push(i)
        }
        for id in changed {
            if state[id].hull.empty(p) {
                return Ok(proof);
            }
            // The cut and constants are the only shared wires. Each other
            // wire's complete incidence list belongs to this component.
            if id == cut || matches!(graph.wires[id].source, Source::Constant(_)) {
                continue;
            }
            spend(fuel, graph.wires[id].incident.len())?;
            for &j in &graph.wires[id].incident {
                if !pending[j] && i != j {
                    pending[j] = true;
                    todo.push_back(j);
                }
            }
        }
    }
    Ok(proof)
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

pub(super) fn project(
    graph: &Graph<'_>,
    p: &mut Pool,
    bits: usize,
    cut: Id,
    parts: &[Vec<usize>],
    fuel: &mut usize,
) -> Result<Projection, String> {
    let mut max = one();
    for _ in 0..bits {
        let b = max;
        p.add(&mut max, b);
    }
    p.sub(&mut max, one());
    let mut state: Vec<_> = graph
        .wires
        .iter()
        .map(|w| {
            let hull = match w.source {
                Source::Constant(n) => Span(n, n),
                _ => Span(zero(), max),
            };
            Cover::interval(p, hull)
        })
        .collect();
    let mut checked = state.clone();
    let mut pending = vec![false; graph.factors.len()];
    let initial = state[cut].clone();
    let mut summary = initial.clone();
    let mut steps = 0;
    for part in parts {
        state[cut] = initial.clone();
        checked[cut] = initial.clone();
        let proof = derive(graph, p, cut, part, &mut state, &mut pending, fuel)?;
        let result = replay(graph, p, &proof, cut, &mut checked, fuel)?;
        steps += proof.len();
        spend(fuel, summary.runs.len() + result.runs.len())?;
        summary.meet(p, &result);
        if summary.hull.empty(p) {
            break;
        }
    }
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
        steps,
        candidates,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{discovery, lf::Kernel};

    #[test]
    fn projections_keep_every_witness_under_translation_and_reflection() {
        for stride in [1, 3, 5, 8, 65] {
            for op in ["+", "-"] {
                let text = format!("%rule split : between 0 3 I -> I != 1 -> between 0 2 J -> S=13+{stride}*I{op}J -> r S I J. %query r _ _ _.");
                let mut k = Kernel::new(100_000);
                let mut parser = discovery::parser(&text).unwrap();
                parser.run(&mut k, false).unwrap();
                let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
                let parts = [(0..g.factors.len()).collect()];
                let projected = project(
                    &g,
                    &mut k.pool().clone(),
                    16,
                    g.boundary[0],
                    &parts,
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
                assert!(projected.steps > 0);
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

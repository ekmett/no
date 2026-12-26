//! Rank single-wire cuts using only immutable factors. No rank or domain
//! estimate is evidence for dropping an assignment.
use super::*;
use crate::solver::Domain;

#[derive(Clone, Copy, Default)]
pub(super) struct Split {
    pub(super) wire: Id,
    pub(super) total: usize,
    pub(super) largest: usize,
    pub(super) pairs: u128,
    free_groups: usize,
}

impl Split {
    fn add(&mut self, n: usize, equations: usize) {
        self.largest = self.largest.max(n);
        self.pairs += (n as u128).pow(2);
        self.free_groups += usize::from(n > equations);
    }
}

// Iterative low-link traversal of the wire / factor graph. A tree edge
// i→j with low[j] ≥ entry[i] isolates the nonliteral wires below j on
// deleting i. Everything else in this connected component stays together.
// Singleton guards have no wire mass, even when several read one port.
#[cfg(test)]
pub(super) fn cuts(graph: &Graph<'_>, fixed: impl Fn(Id) -> bool) -> Vec<Split> {
    low_links(graph, fixed, false, None)
}

fn low_links(
    graph: &Graph<'_>,
    fixed: impl Fn(Id) -> bool,
    remove: bool,
    mut observed: Option<&mut quotient::Observations>,
) -> Vec<Split> {
    let n = graph.wires.len();
    let m = n + graph.factors.len();
    let local =
        |v: usize| !(matches!(graph.wires[v].source, Source::Constant(_)) || remove && fixed(v));
    let edge = |i: usize, pos: usize| {
        if i < n {
            graph.wires[i].incident.get(pos).map(|&f| n + f)
        } else {
            graph.factors[i - n].relation.ports().get(pos).copied()
        }
    };
    let mut entry = vec![0; m];
    let mut low = vec![0; m];
    let mut count = vec![0; m];
    let mut equations = vec![0; m];
    let mut below = vec![0; n];
    let mut used = vec![0; n];
    let mut splits = vec![Split::default(); n];
    let mut clock = 0;
    let mut answer = vec![];
    for root in 0..n {
        if entry[root] != 0 || !local(root) {
            continue;
        }
        if graph.wires[root].incident.is_empty() {
            return vec![];
        }
        let mut stack = vec![(root, 0)];
        let start = clock;
        let mut local_pair = quotient::Component::default();
        let mut group = Vec::new();
        while let Some(&(i, next)) = stack.last() {
            if next == 0 {
                clock += 1;
                entry[i] = clock;
                low[i] = clock;
                if i < n {
                    count[i] = 1;
                    // A wire bound in every case contributes one equation.
                    // Keep its place in the original factor graph.
                    equations[i] = usize::from(fixed(i));
                    group.push(i);
                } else {
                    match graph.factors[i - n].relation {
                        Relation::Equal([x, y]) => {
                            equations[i] = 1;
                            if observed.is_some() {
                                local_pair.note(graph, i - n, x, y);
                            }
                        }
                        Relation::Define(_) => equations[i] = 1,
                        _ => (),
                    }
                }
            }
            if let Some(j) = edge(i, next) {
                stack.last_mut().unwrap().1 += 1;
                // The incidence index coalesces duplicate operands.
                if i >= n
                    && (!local(j) || graph.factors[i - n].relation.ports()[..next].contains(&j))
                {
                    continue;
                }
                if entry[j] == 0 {
                    stack.push((j, 0));
                } else if stack.len() == 1 || stack[stack.len() - 2].0 != j {
                    low[i] = low[i].min(entry[j]);
                }
            } else {
                stack.pop();
                if let Some(&(v, _)) = stack.last() {
                    low[v] = low[v].min(low[i]);
                    count[v] += count[i];
                    equations[v] += equations[i];
                    if v < n && low[i] >= entry[v] {
                        below[v] += count[i];
                        used[v] += equations[i];
                        splits[v].add(count[i], equations[i]);
                    }
                }
            }
        }
        if let Some(found) = observed.as_deref_mut() {
            found.consider(local_pair, clock - start);
        }
        for i in group {
            let mut c = splits[i];
            c.total = count[root];
            c.wire = i;
            c.add(c.total - 1 - below[i], equations[root] - used[i]);
            if c.largest < c.total - 1 {
                answer.push(c)
            }
        }
    }
    if let Some(found) = observed {
        found.keep_index(entry);
    }
    answer
}

// Read direct interval guards with the given fixed inputs. The natural
// wire range supplies the lower bound of zero.
pub(super) fn domain(
    graph: &Graph<'_>,
    p: &mut Pool,
    v: Id,
    literal: impl Fn(Id) -> Option<Word>,
) -> Domain {
    let mut d = Domain::default();
    if let Some(k) = literal(v) {
        d.lower(p, k);
        d.upper(p, k);
        return d;
    }
    d.lower(p, zero());
    for &i in &graph.wires[v].incident {
        constrain(&mut d, p, v, graph.factors[i].relation, &literal);
    }
    d
}

// Consult only the supplied fixed ports. A caller checking a moving
// comparison must not use its old or new mutable bound as evidence.
pub(super) fn constrain(
    d: &mut Domain,
    p: &mut Pool,
    v: Id,
    r: Relation,
    literal: impl Fn(Id) -> Option<Word>,
) {
    match r {
        Relation::Between([lo, hi, x]) if v == x => {
            if let Some(x) = literal(lo) {
                d.lower(p, x)
            }
            if let Some(x) = literal(hi) {
                d.upper(p, x)
            }
        }
        Relation::Less(_, [x, y]) | Relation::AtMost([x, y]) => {
            let other = if x == v { y } else { x };
            if let Some(n) = literal(other) {
                d.compare(
                    p,
                    if matches!(r, Relation::Less(..)) {
                        "<"
                    } else {
                        "<="
                    },
                    y == v,
                    n,
                );
            }
        }
        _ => (),
    }
}

// Transport a sample at the lower end of a narrow span. No inferred
// value is ever installed in the graph or a component's search heap.
fn linked(
    p: &mut Pool,
    r: Relation,
    fixed: &[Option<Word>],
    id: Id,
    value: Word,
) -> Option<(Id, Word, bool)> {
    match r {
        Relation::Equal([x, y]) => Some((if id == x { y } else { x }, value, false)),
        Relation::Define(eq) => {
            let inputs = eq.ports.map(|i| if i == id { None } else { fixed[i] });
            eq.image(p, inputs, id, value)
        }
        _ => None,
    }
}

fn spread(graph: &Graph<'_>, p: &mut Pool, literal: &[Option<Word>], points: &mut [Option<Word>]) {
    let mut stack: Vec<_> = points
        .iter()
        .enumerate()
        .filter_map(|(i, w)| w.is_some().then_some(i))
        .collect();
    while let Some(id) = stack.pop() {
        if matches!(graph.wires[id].source, Source::Constant(_)) {
            continue;
        }
        let value = points[id].unwrap();
        for &i in &graph.wires[id].incident {
            if let Some((peer, v, _)) = linked(p, graph.factors[i].relation, literal, id, value) {
                if points[peer].is_none() {
                    points[peer] = Some(v);
                    stack.push(peer);
                }
            }
        }
    }
}

// More equations than wires can still leave a free coordinate. Look
// for a direction x = ±t + b preserving every touched equation. A
// conflicting slope or offset blocks the direction, as does an
// unsupported effect. Inequalities still need the real component solve.
fn independent(
    graph: &Graph<'_>,
    p: &mut Pool,
    cut: Id,
    groups: &[Vec<usize>],
    literal: &[Option<Word>],
    fixed: &[Option<Word>],
    mut needed: usize,
) -> bool {
    let mut labels = vec![None; graph.wires.len()];
    let mut stack = Vec::new();
    for part in groups {
        let ports = || part.iter().flat_map(|&i| graph.factors[i].relation.ports());
        if !ports().any(|&i| i == cut) {
            continue;
        }
        for &source in ports() {
            if fixed[source].is_some()
                || labels[source].is_some()
                || !matches!(graph.wires[source].source, Source::Choice)
            {
                continue;
            }
            labels[source] = Some((zero(), false));
            stack.push(source);
            let mut moves = true;
            while let Some(id) = stack.pop() {
                let (offset, flip) = labels[id].unwrap();
                for &i in &graph.wires[id].incident {
                    let r = graph.factors[i].relation;
                    // A trial value of a variable scale cannot make it
                    // a unit. Only a permanent multiplier establishes that.
                    let known = match r {
                        Relation::Define(Equation { op: Op::Mul, .. }) => literal,
                        Relation::Define(_) | Relation::Equal(_) => fixed,
                        _ => continue,
                    };
                    let Some((peer, b, neg)) = linked(p, r, known, id, offset) else {
                        moves = false;
                        continue;
                    };
                    if fixed[peer].is_some() {
                        moves = false;
                        continue;
                    }
                    let next = (b, flip != neg);
                    if let Some(old) = labels[peer] {
                        moves &= next == old;
                    } else {
                        labels[peer] = Some(next);
                        stack.push(peer);
                    }
                }
            }
            if moves {
                needed -= 1;
                if needed == 0 {
                    return true;
                }
                break;
            }
        }
    }
    false
}

pub(super) enum Aim {
    Conditioned,
    Join,
    Probe(usize),
}

pub(super) enum Plan<T = Candidate> {
    Direct(quotient::Filter),
    Cut(T),
    Pair(separator::pair::Pair),
}

pub(super) struct Candidate {
    pub wire: Id,
    pub parts: separator::Parts,
    pub aim: Aim,
}

// Use original factor incidence for connectivity. Unit links can
// put a narrow span on another wire, including a hidden articulation.
pub(super) fn reuse_cut(
    graph: &Graph<'_>,
    p: &mut Pool,
    bits: usize,
    pins: &[usize],
    cases: usize,
    budget: &mut usize,
) -> Result<Plan, String> {
    let constant = |i: Id| match graph.wires[i].source {
        Source::Constant(n) => Some(n),
        _ => None,
    };
    let literal: Vec<_> = graph
        .wires
        .iter()
        .enumerate()
        .map(|(v, w)| {
            constant(v).or_else(|| {
                w.incident
                    .iter()
                    .find_map(|&i| match graph.factors[i].relation {
                        Relation::Equal([x, y]) => constant(if v == x { y } else { x }),
                        Relation::Between([lo, hi, x]) if v == x && lo == hi => constant(lo),
                        _ => None,
                    })
            })
        })
        .collect();
    let mut choices = 0;
    let mut bounded = true;
    let mut any_pins = false;
    let mut least = usize::MAX;
    let mut spans = Vec::new();
    let mut bounds = vec![None; graph.wires.len()];
    for (v, w) in graph.wires.iter().enumerate() {
        if let Source::Constant(n) = w.source {
            bounds[v] = Some((n, n));
            continue;
        }
        let d = domain(graph, p, v, |i| literal[i]);
        bounds[v] = d.endpoints();
        any_pins |= pins[v] != 0;
        if pins[v] == cases {
            // A singleton per case, even without a static upper bound.
            // Zero is a trial origin, never a binding for the search.
            spans.push((v, 1, literal[v].unwrap_or_else(zero)));
            continue;
        }
        let width = d.window(p).map(|w| w.len());
        bounded &= matches!(w.source, Source::Choice) && width.is_some_and(|n| n > 1);
        if width != Some(1) && matches!(w.source, Source::Choice) {
            choices += 1;
        }
        let (Some(n), Some((sample, _))) = (width, bounds[v]) else {
            continue;
        };
        // Pinned and singleton spans can reach a distant separator.
        // Neither should hide a choice in an unrelated component.
        if n > 1 {
            least = least.min(n);
        }
        spans.push((v, n, sample));
    }
    if choices < 2 {
        return Ok(Plan::Direct(quotient::Filter::None));
    }
    let supplied = |v: Id| pins[v] == cases;
    let mut observed = quotient::Observations::default();
    let mut candidates = low_links(graph, supplied, false, Some(&mut observed));
    let funded = if any_pins { cases } else { 0 };
    let always_pinned = pins.contains(&cases);
    if candidates.is_empty() && !always_pinned {
        let plan = observed.finish(graph, p, &bounds, pins, funded);
        let size = graph.wires.len() + graph.factors.len();
        // A unary component needs a bound and two boundary edges.
        // Leave all earlier decisions, including shared-form vetoes, alone.
        if matches!(plan, Plan::Direct(quotient::Filter::None))
            && bounded
            && choices >= 4
            && graph.factors.len() >= 3 * choices - 4
            && least.saturating_mul(least) <= size
        {
            if let Some(pair) =
                separator::pair::probe(graph, p, bits, pins, &spans, &bounds, budget)?
            {
                return Ok(Plan::Pair(pair));
            }
        }
        return Ok(plan);
    }
    let mut points = vec![None; graph.wires.len()];
    for &(v, n, sample) in &spans {
        if n <= least {
            points[v] = Some(sample);
        }
    }
    spread(graph, p, &literal, &mut points);
    // Try the ordinary graph first. Only if it declines do we remove
    // additional vertices supplied in every case of this batch.
    for conditioned in [false, true] {
        if conditioned {
            if !always_pinned {
                break;
            }
            spend(budget, graph.wires.len() + graph.factors.len())?;
            candidates = low_links(graph, supplied, true, None);
        }
        let mut choice = candidates
            .iter()
            .filter(|c| pins[c.wire] == 0 && points[c.wire].is_some())
            .min_by_key(|c| (c.largest, c.pairs, c.wire))
            .map(|c| {
                (
                    *c,
                    points[c.wire],
                    if conditioned {
                        Aim::Conditioned
                    } else {
                        Aim::Join
                    },
                )
            });
        // A disjoint pair of writers is worth checking even when the
        // two sides have no affine freedom. A partition relying on pins
        // must replay under their actual values, never a pin-free probe.
        if choice.is_none() || conditioned {
            let limit = if least == usize::MAX { 1 } else { least };
            for &candidate in &candidates {
                let wire = candidate.wire;
                if pins[wire] != 0 {
                    continue;
                }
                let cap = if conditioned { 0 } else { limit };
                let Some((sample, n)) = projection::overlap(p, graph, wire, &bounds, cap, budget)?
                else {
                    continue;
                };
                if conditioned {
                    if n == 0 {
                        spend(budget, graph.wires.len() + graph.factors.len())?;
                        return Ok(Plan::Cut(Candidate {
                            wire,
                            parts: graph.partition_under(wire, supplied)?,
                            aim: Aim::Conditioned,
                        }));
                    }
                } else if n <= limit {
                    choice = Some((candidate, Some(sample), Aim::Probe(n)));
                    break;
                }
            }
        }
        let Some((best, sample, aim)) = choice else {
            continue;
        };
        let cut = best.wire;
        spend(budget, graph.wires.len() + graph.factors.len())?;
        let parts = graph.partition_under(cut, |v| conditioned && supplied(v))?;
        // Surplus variables estimate two branching groups. When the
        // pins expose a cut, check for at least one affine direction
        // as well. Products alone often have few local assignments.
        if (best.free_groups < 2 || conditioned) && !matches!(aim, Aim::Probe(0 | 1)) {
            spend(budget, graph.wires.len() + graph.factors.len())?;
            let mut fixed = literal.clone();
            for &(v, n, sample) in &spans {
                if n == 1 {
                    fixed[v] = Some(sample);
                }
            }
            fixed[cut] = sample;
            spread(graph, p, &literal, &mut fixed);
            let needed = if best.free_groups < 2 { 2 } else { 1 };
            if !independent(
                graph,
                p,
                cut,
                &parts[..parts.len() - 1],
                &literal,
                &fixed,
                needed,
            ) {
                continue;
            }
        }
        return Ok(Plan::Cut(Candidate {
            wire: cut,
            parts,
            aim,
        }));
    }
    Ok(observed.finish(graph, p, &bounds, pins, funded))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{discovery, lf::Kernel};

    #[test]
    fn low_links_agree_with_removing_every_original_coordinate() {
        // All labelled simple graphs on four variables, with and without
        // computed ports, a repeated operand and shared unary bounds.
        let edges = ["A=B", "A=C", "A=D", "B=C", "B=D", "C=D"];
        for mask in 0..1 << edges.len() {
            for extra in ["", "A*A=B -> C+D=A -> "] {
                let mut goals = String::new();
                for (i, e) in edges.iter().enumerate() {
                    if mask & (1 << i) != 0 {
                        goals += e;
                        goals += " -> ";
                    }
                }
                let text=format!("%rule p : between 0 3 A -> between 0 3 B -> between 0 3 C -> between 0 3 D -> {goals}{extra}link A D\n\
                    %query link _ _");
                let mut k = Kernel::new(100_000);
                let mut parser = discovery::parser(&text).unwrap();
                parser.run(&mut k, false).unwrap();
                let graph =
                    Graph::lower(&parser.program, &parser.program.queries[0], 100_000).unwrap();
                let candidates = cuts(&graph, |_| false);
                for v in 0..graph.wires.len() {
                    let useful = graph
                        .separator_at(&mut k.pool().clone(), 16, v, &mut 100_000)
                        .is_ok();
                    assert_eq!(
                        useful,
                        candidates.iter().any(|c| c.wire == v),
                        "{text} wire {v}"
                    );
                }
            }
        }
    }
}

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
pub(super) fn cuts(graph: &Graph<'_>) -> Vec<Split> {
    let n = graph.wires.len();
    let m = n + graph.factors.len();
    let local = |v: usize| !matches!(graph.wires[v].source, Source::Constant(_));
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
        let mut group = Vec::new();
        while let Some(&(i, next)) = stack.last() {
            if next == 0 {
                clock += 1;
                entry[i] = clock;
                low[i] = clock;
                if i < n {
                    count[i] = 1;
                    group.push(i);
                } else if matches!(
                    graph.factors[i - n].relation,
                    Relation::Equal(_) | Relation::Define(_)
                ) {
                    equations[i] = 1;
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

// Prefer a narrow first choice that can avoid repeated Cartesian work.
// Count variables in excess of defining equations as a proxy for private
// choices. Aliased and nonlinear equations may confound this estimate.
pub(super) fn reuse_cut(graph: &Graph<'_>, p: &mut Pool, pinned: &[bool]) -> Option<Id> {
    // A literal may guard another wire through a directly bound argument.
    // Count free choices after these guards. Even a fixed separator can
    // factor a Cartesian product if both sides still have choices.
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
    let mut least = usize::MAX;
    let mut options = Vec::new();
    for (v, w) in graph.wires.iter().enumerate() {
        if matches!(w.source, Source::Constant(_)) || pinned[v] {
            continue;
        }
        let width = domain(graph, p, v, |i| literal[i])
            .window(p)
            .map(|w| w.len());
        if matches!(w.source, Source::Choice) && width != Some(1) {
            choices += 1;
        }
        let Some(n) = width else { continue };
        // A literal bound and two separate groups each need a factor.
        // A forced leaf cannot be the first branching choice.
        let candidate = w.incident.len() >= 3;
        if n == 1 && !candidate {
            continue;
        }
        if n < least {
            options.clear();
            least = n;
        }
        if candidate && n == least {
            options.push(v);
        }
    }
    if options.is_empty() || choices < 2 {
        return None;
    }
    let mut eligible = vec![false; graph.wires.len()];
    for v in options {
        eligible[v] = true;
    }
    cuts(graph)
        .into_iter()
        .filter(|c| eligible[c.wire] && c.free_groups >= 2)
        .min_by_key(|c| (c.largest, c.pairs, c.wire))
        .map(|c| c.wire)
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
                let text=format!("%rule p : between 0 3 A -> between 0 3 B -> between 0 3 C -> between 0 3 D -> {goals}{extra}link A D. %query link _ _.");
                let mut k = Kernel::new(100_000);
                let mut parser = discovery::parser(&text).unwrap();
                parser.run(&mut k, false).unwrap();
                let graph =
                    Graph::lower(&parser.program, &parser.program.queries[0], 100_000).unwrap();
                let candidates = cuts(&graph);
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

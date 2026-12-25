//! A directed edge u → v of weight k proves v ≤ u + k. Endpoints
//! are signed original wires, never solver representatives. Negating
//! both endpoints and reversing an edge preserves its weight.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Node(Id, bool);
impl Node {
    fn neg(self) -> Self {
        Self(self.0, !self.1)
    }
}

#[derive(Clone, Copy)]
enum Offset {
    Zero,
    Strict,
    High(Id),
    NegLow(Id),
}
impl Offset {
    fn read(self) -> Option<Id> {
        match self {
            Self::Zero | Self::Strict => None,
            Self::High(i) | Self::NegLow(i) => Some(i),
        }
    }
    fn add(self, p: &mut Pool, value: &mut Word, state: &[Cover]) {
        match self {
            Self::Zero => (),
            Self::Strict => p.sub(value, one()),
            Self::High(i) => p.add(value, state[i].hull.1),
            Self::NegLow(i) => p.sub(value, state[i].hull.0),
        }
    }
}

// Give each inequality an address in its original factor. A certificate
// carries no claimed weights, endpoints or mutable bound values.
#[derive(Clone, Copy)]
struct Link {
    factor: usize,
    index: u8,
}

impl Link {
    fn resolve(self, graph: &Graph<'_>) -> Option<(Node, Node, Offset)> {
        use Offset::*;
        let k = self.index / 2;
        let pos = |v| Node(v, false);
        let (a, b, c) = match (graph.factors.get(self.factor)?.relation, k) {
            (Relation::Equal([x, y]), 0) | (Relation::AtMost([x, y]), 0) => (pos(y), pos(x), Zero),
            (Relation::Equal([x, y]), 1) => (pos(x), pos(y), Zero),
            (Relation::Less(_, [x, y]), 0) => (pos(y), pos(x), Strict),
            (Relation::Between([lo, _, x]), 0) => (pos(x), pos(lo), Zero),
            (Relation::Between([_, hi, x]), 1) => (pos(hi), pos(x), Zero),
            (Relation::Define(eq), _) => {
                // Normalize exact subtraction to x+y=z. For example
                // x≤z−y.lo and −y≤x−z.lo give different directions.
                let [a, y, b] = eq.ports;
                let (x, z) = match eq.op {
                    Op::Add => (a, b),
                    Op::Sub => (b, a),
                    Op::Mul => return None,
                };
                match k {
                    0 => (pos(x), pos(z), High(y)),
                    1 => (pos(y), pos(z), High(x)),
                    2 => (pos(z), pos(x), NegLow(y)),
                    3 => (pos(z), pos(y), NegLow(x)),
                    4 => (pos(x).neg(), pos(y), High(z)),
                    5 => (pos(x), pos(y).neg(), NegLow(z)),
                    _ => return None,
                }
            }
            _ => return None,
        };
        Some(if self.index % 2 == 0 {
            (a, b, c)
        } else {
            (b.neg(), a.neg(), c)
        })
    }
}

pub(super) struct Cycle(Vec<Link>);
impl Cycle {
    pub(super) fn reads<'a>(&'a self, graph: &'a Graph<'_>) -> impl Iterator<Item = Id> + 'a {
        self.0
            .iter()
            .filter_map(|link| link.resolve(graph)?.2.read())
    }

    // Check closure and strict negativity from fresh, replayed bounds.
    // Summing the resolved inequalities cancels every signed endpoint.
    pub(super) fn check(
        &self,
        graph: &Graph<'_>,
        part: &[usize],
        p: &mut Pool,
        state: &[Cover],
        fuel: &mut usize,
    ) -> Result<bool, String> {
        spend(fuel, self.0.len())?;
        let mut start = None;
        let mut last = None;
        let mut total = zero();
        for &link in &self.0 {
            if part.binary_search(&link.factor).is_err() {
                return Ok(false);
            }
            let Some((from, to, cost)) = link.resolve(graph) else {
                return Ok(false);
            };
            if last.is_some_and(|v| v != from) {
                return Ok(false);
            }
            start.get_or_insert(from);
            last = Some(to);
            cost.add(p, &mut total, state);
        }
        Ok(start == last && p.negative(total))
    }
}

// Bellman–Ford starts with every vertex reachable at zero. After a
// strict improvement, a cycle of predecessor edges suffices. Every
// older edge still has d[v] ≥ d[u]+weight since d[u] can only decrease.
// The new edge has strict inequality, so their sum must be negative.
// The checker uses none of these provisional distances.
pub(super) fn propose(
    graph: &Graph<'_>,
    part: &[usize],
    p: &mut Pool,
    state: &[Cover],
    fuel: &mut usize,
) -> Result<Option<Cycle>, String> {
    struct Edge {
        from: usize,
        to: usize,
        offset: Offset,
        link: Link,
    }
    let mut ids = HashMap::new();
    let mut index = |v| {
        let next = ids.len();
        *ids.entry(v).or_insert(next)
    };
    let mut edges = Vec::new();
    spend(fuel, part.len())?;
    for &factor in part {
        for index_in_factor in 0.. {
            let link = Link {
                factor,
                index: index_in_factor,
            };
            let Some((a, b, offset)) = link.resolve(graph) else {
                break;
            };
            spend(fuel, 1)?;
            edges.push(Edge {
                from: index(a),
                to: index(b),
                offset,
                link,
            });
        }
    }
    let n = ids.len();
    let mut outgoing = vec![Vec::new(); n];
    for (i, e) in edges.iter().enumerate() {
        outgoing[e.from].push(i);
    }
    let mut dist = vec![zero(); n];
    let mut pred: Vec<Option<&Edge>> = vec![None; n];
    let mut todo: VecDeque<_> = (0..n).collect();
    let mut pending = vec![true; n];
    let mut links = Vec::new();
    while let Some(u) = todo.pop_front() {
        pending[u] = false;
        for &i in &outgoing[u] {
            spend(fuel, 1)?;
            let edge = &edges[i];
            let mut value = dist[u];
            edge.offset.add(p, &mut value, state);
            if !p.less(value, dist[edge.to]) {
                continue;
            }
            pred[edge.to] = Some(edge);
            dist[edge.to] = value;
            links.clear();
            let mut v = edge.to;
            while let Some(e) = pred[v] {
                spend(fuel, 1)?;
                links.push(e.link);
                v = e.from;
                if v == edge.to {
                    links.reverse();
                    return Ok(Some(Cycle(links)));
                }
            }
            if !pending[edge.to] {
                pending[edge.to] = true;
                todo.push_back(edge.to);
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{discovery, lf::Kernel};

    #[test]
    fn certificate_requires_contiguous_edges_and_the_offset_read() {
        let mut k = Kernel::new(100_000);
        let mut parser =
            discovery::parser("%rule loop : U=U+K -> cycle U K. %query cycle _ _.").unwrap();
        parser.run(&mut k, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let p = &mut k.pool().clone();
        let all = (0..graph.factors.len()).collect::<Vec<_>>();
        let amount = p.integer(&format!("1{}", "0".repeat(95)));
        let mut limit = amount;
        p.add(&mut limit, amount);
        let mut state = vec![Cover::interval(p, Span(zero(), limit)); graph.wires.len()];
        let parameter = graph.boundary[1];
        state[parameter] = Cover::interval(p, Span(amount, amount));
        let certificate = propose(&graph, &all, p, &state, &mut 10_000)
            .unwrap()
            .unwrap();
        assert!(certificate
            .check(&graph, &all, p, &state, &mut 1000)
            .unwrap());
        assert!(certificate.reads(&graph).any(|i| i == parameter));
        let mut short = certificate.0.len() - 1;
        assert!(certificate
            .check(&graph, &all, p, &state, &mut short)
            .is_err());
        for i in 0..certificate.0.len() {
            let mut missing = Cycle(certificate.0.clone());
            missing.0.remove(i);
            assert!(!missing.check(&graph, &all, p, &state, &mut 1000).unwrap());
            let mut dual = Cycle(certificate.0.clone());
            dual.0[i].index ^= 1;
            assert!(!dual.check(&graph, &all, p, &state, &mut 1000).unwrap());
            let mut foreign = Cycle(certificate.0.clone());
            foreign.0[i].factor = graph.factors.len();
            assert!(!foreign.check(&graph, &all, p, &state, &mut 1000).unwrap());
        }
        state[parameter] = Cover::interval(p, Span(zero(), limit));
        assert!(!certificate
            .check(&graph, &all, p, &state, &mut 1000)
            .unwrap());
        assert!(propose(&graph, &all, p, &state, &mut 1000)
            .unwrap()
            .is_none());
    }
}

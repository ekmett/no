//! A temporary signed quotient for two small residual observations.
//! Only original, unpinned facts establish the shared coordinates.
use super::forms::Credit;
use super::*;
use crate::solver::View;

#[derive(Default)]
pub(super) struct Component(Option<[usize; 2]>);

impl Component {
    // Arrival order need not be declaration order.
    pub(super) fn note(&mut self, graph: &Graph<'_>, i: usize, x: Id, y: Id) {
        let computed = |v: Id| matches!(graph.wires[v].source, Source::Result(_));
        if x != y && computed(x) && computed(y) {
            let [first, last] = self.0.get_or_insert([i, i]);
            *first = (*first).min(i);
            *last = (*last).max(i);
        }
    }
}

#[derive(Default)]
pub(super) struct Observations {
    chosen: Option<([usize; 2], usize)>,
    index: Vec<usize>,
}
impl Observations {
    pub(super) fn consider(&mut self, group: Component, size: usize) {
        if let Some(pair) = group.0.filter(|[a, b]| a != b) {
            if self.chosen.is_none_or(|(old, _)| pair[0] < old[0]) {
                self.chosen = Some((pair, size));
            }
        }
    }

    pub(super) fn keep_index(&mut self, index: Vec<usize>) {
        if self.chosen.is_some() {
            self.index = index;
        }
    }

    pub(super) fn finish(
        self,
        graph: &Graph<'_>,
        p: &mut Pool,
        bounds: &[Option<(Word, Word)>],
        pins: &[usize],
        cases: usize,
    ) -> cuts::Plan {
        if self.index.len() < graph.wires.len() {
            return cuts::Plan::Direct(Filter::None);
        }
        let Some((pair, size)) = self.chosen else {
            return cuts::Plan::Direct(Filter::None);
        };
        // One pair per batch. Even a long unit chain or a large fanout
        // cannot earn more work than a 64-vertex component.
        let mut credit = Credit::new(16 * size.min(64));
        let mut q = Quotient {
            graph,
            input: bounds,
            index: self.index,
            nodes: Vec::new(),
        };
        let Some(rows) = forms::Rows::expand(graph, p, &mut q, pair, &mut credit) else {
            return cuts::Plan::Direct(Filter::None);
        };
        let filter = rows.check(q, credit, pins, cases).unwrap_or_default();
        cuts::Plan::Direct(filter)
    }
}

type Range = (i128, i128);

#[derive(Clone, Copy)]
struct Label {
    root: Id,
    reflected: bool,
    offset: i128,
}

impl Label {
    // Extend the signed map from the root to the next endpoint.
    fn follow(self, reflected: bool, offset: i128) -> Option<Self> {
        Some(Self {
            root: self.root,
            reflected: self.reflected != reflected,
            offset: if reflected {
                offset.checked_sub(self.offset)?
            } else {
                offset.checked_add(self.offset)?
            },
        })
    }

    fn inverse(self, (lo, hi): Range) -> Option<Range> {
        if self.reflected {
            Some((self.offset.checked_sub(hi)?, self.offset.checked_sub(lo)?))
        } else {
            Some((lo.checked_sub(self.offset)?, hi.checked_sub(self.offset)?))
        }
    }

    // Two paths to one wire agree on every assignment. On opposite
    // orientations their agreement can fix one integral root.
    fn agree(self, other: Self, bounds: &mut Option<Range>) -> Option<()> {
        if self.root != other.root {
            return None;
        }
        if self.reflected == other.reflected {
            return (self.offset == other.offset).then_some(());
        }
        let twice = if self.reflected {
            self.offset.checked_sub(other.offset)?
        } else {
            other.offset.checked_sub(self.offset)?
        };
        if twice % 2 != 0 {
            return None;
        }
        meet(bounds, (twice / 2, twice / 2))
    }
}

fn meet(prior: &mut Option<Range>, (a, b): Range) -> Option<()> {
    let (l, h) = prior.get_or_insert((a, b));
    *l = (*l).max(a);
    *h = (*h).min(b);
    (*l <= *h).then_some(())
}

struct Node {
    wire: Id,
    label: Label,
    range: Option<Range>,
}

#[derive(Default)]
pub(super) enum Filter {
    #[default]
    None,
    Empty,
    Cases(Cases),
}

pub(super) struct Cases {
    condition: forms::Condition,
    nodes: Vec<Node>,
    credit: Credit,
    calls_left: usize,
}

impl Filter {
    pub(super) fn rejects(&mut self, p: &Pool, pins: &[Option<Word>]) -> bool {
        let test = match self {
            Self::None => return false,
            Self::Empty => return true,
            Self::Cases(test) => test,
        };
        // Neither an additional call nor a missing pin replenishes the
        // batch. The very same credit paid for expansion and comparison.
        if test.calls_left == 0 {
            return false;
        }
        test.calls_left -= 1;
        test.condition.rejects(&mut test.credit, |i, c| {
            let root = &test.nodes[i];
            for node in &test.nodes[i..] {
                c.pay(1)?;
                if node.label.root != root.wire {
                    break;
                }
                if let Some(pin) = pins[node.wire] {
                    c.pay(1)?;
                    let n = c.integer(p, pin)?;
                    return Some(node.label.inverse((n, n))?.0);
                }
            }
            None
        }) == Some(true)
    }
}

pub(super) struct Quotient<'g, 'a> {
    graph: &'g Graph<'a>,
    input: &'g [Option<(Word, Word)>],
    // Reuse the paid low-link index as the sparse side of a sparse set.
    // Old DFS times are harmless since a lookup checks the original ID.
    index: Vec<usize>,
    nodes: Vec<Node>,
}

impl Quotient<'_, '_> {
    fn get(&self, wire: Id) -> Option<&Node> {
        self.nodes
            .get(*self.index.get(wire)?)
            .filter(|n| n.wire == wire)
    }
    fn insert(&mut self, wire: Id, label: Label, c: &mut Credit) -> Option<()> {
        c.pay(1)?;
        if self.nodes.len() == self.nodes.capacity() {
            c.pay(self.nodes.len() + 1)?;
            self.nodes.try_reserve(1).ok()?;
        }
        self.index[wire] = self.nodes.len();
        self.nodes.push(Node {
            wire,
            label,
            range: None,
        });
        Some(())
    }

    pub(super) fn bounds(&self, i: usize) -> Option<Range> {
        self.nodes[i].range
    }

    pub(super) fn supplied(&self, i: usize, pins: &[usize], c: &mut Credit) -> Option<bool> {
        for node in &self.nodes[i..] {
            c.pay(1)?;
            if node.label.root != self.nodes[i].wire {
                break;
            }
            if pins[node.wire] > 0 {
                return Some(true);
            }
        }
        Some(false)
    }

    pub(super) fn filter(
        self,
        condition: forms::Condition,
        credit: Credit,
        calls_left: usize,
    ) -> Filter {
        Filter::Cases(Cases {
            condition,
            nodes: self.nodes,
            credit,
            calls_left,
        })
    }

    // One activation per queried class. The growing dense side doubles
    // as a worklist. No original incidence is traversed more than once.
    // Return the dense index of the first node in this class.
    pub(super) fn coordinate(
        &mut self,
        p: &mut Pool,
        root: Id,
        c: &mut Credit,
    ) -> Option<(Id, bool, i128)> {
        c.pay(1)?;
        if let Some(node) = self.get(root) {
            let label = node.label;
            return Some((self.index[label.root], label.reflected, label.offset));
        }
        let start = self.nodes.len();
        let mut head = start;
        let mut domain = None;
        self.insert(
            root,
            Label {
                root,
                reflected: false,
                offset: 0,
            },
            c,
        )?;
        while head < self.nodes.len() {
            c.pay(1)?;
            let id = self.nodes[head].wire;
            let via = self.nodes[head].label;
            head += 1;
            if let Some((a, b)) = self.input[id] {
                c.pay(2)?;
                let span = (c.integer(p, a)?, c.integer(p, b)?);
                meet(&mut domain, via.inverse(span)?)?;
            }
            let incident = &self.graph.wires[id].incident;
            c.pay(incident.len())?;
            for &f in incident {
                let Some((x, h, y)) = self.edge(p, self.graph.factors[f].relation) else {
                    continue;
                };
                let (other, inverse) = if id == x {
                    (y, true)
                } else if id == y {
                    (x, false)
                } else {
                    continue;
                };
                c.pay(2)?;
                let mut offset = if h.offset() == zero() {
                    0
                } else {
                    c.integer(p, h.offset())?
                };
                if inverse && !h.reflected {
                    offset = offset.checked_neg()?;
                }
                let next = via.follow(h.reflected, offset)?;
                if let Source::Constant(k) = self.graph.wires[other].source {
                    // A literal is a fact, never a bridge to another component.
                    let k = c.integer(p, k)?;
                    meet(&mut domain, next.inverse((k, k))?)?;
                } else if let Some(previous) = self.get(other) {
                    c.pay(1)?;
                    previous.label.agree(next, &mut domain)?;
                } else {
                    self.insert(other, next, c)?;
                }
            }
        }
        self.nodes[start].range = domain;
        Some((start, false, 0))
    }

    fn edge(&self, p: &mut Pool, r: Relation) -> Option<(Id, View, Id)> {
        match r {
            Relation::Equal([x, y]) => Some((x, View::translation(zero()), y)),
            Relation::Define(eq) => eq.ports.iter().enumerate().find_map(|(i, &v)| {
                let (lo, hi) = self.input[v]?;
                if lo != hi || p.negative(lo) {
                    return None;
                }
                eq.pivot(p, i, lo)
            }),
            _ => None,
        }
    }
}

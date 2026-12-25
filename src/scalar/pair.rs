//! Two boundary choices with one independent interval per component.
//! Compile the original incidences once. No guessed value becomes a pin
//! in another case, and no table is indexed by a Cartesian product.
use super::*;
use crate::solver::Domain;

#[derive(Clone, Copy)]
struct Span {
    id: Id,
    lo: Word,
    hi: Word,
    width: usize,
}

impl Span {
    fn at(self, p: &mut Pool, offset: usize) -> Word {
        let mut value = self.lo;
        p.add(&mut value, Word::small(offset));
        value
    }
}

// Conjunction on one edge is flag union. For example, x <= s and
// s != x induce exactly the same restriction as x < s.
#[derive(Clone, Copy, Default)]
struct Link {
    lower: bool,
    upper: bool,
    different: bool,
}

struct Unary {
    span: Span,
    links: [Link; 2],
}

impl Unary {
    // With both values fixed this is exact. Otherwise use the strongest
    // possible lower/upper restrictions and debit one point per moving
    // exclusion. The surviving count is then a lower bound for EVERY lift.
    fn domain(
        &self,
        p: &mut Pool,
        axes: [Span; 2],
        pin: Option<Word>,
        fixed: Option<[Word; 2]>,
    ) -> (Domain, usize) {
        let mut d = Domain::default();
        d.lower(p, self.span.lo);
        d.upper(p, self.span.hi);
        if let Some(n) = pin {
            d.lower(p, n);
            d.upper(p, n);
        }
        let mut holes = 0;
        for (i, axis) in axes.into_iter().enumerate() {
            let link = self.links[i];
            if link.lower || link.upper {
                let end = if link.lower { axis.hi } else { axis.lo };
                let op = if link.different { "<" } else { "<=" };
                d.compare(p, op, link.lower, fixed.map_or(end, |v| v[i]));
            } else if let Some(values) = fixed {
                d.exclude(&[values[i]]);
            } else if pin.is_none_or(|n| !p.less(n, axis.lo) && !p.less(axis.hi, n)) {
                holes += 1;
            }
        }
        (d, holes)
    }

    fn values(
        &self,
        p: &mut Pool,
        axes: [Span; 2],
        pin: Option<Word>,
        fixed: [Word; 2],
        budget: &mut usize,
    ) -> Result<Vec<Word>, String> {
        spend(budget, self.span.width)?;
        let (d, _) = self.domain(p, axes, pin, Some(fixed));
        let w = d
            .window(p)
            .filter(|w| w.len() != 0)
            .ok_or("invalid separator support")?;
        Ok(w.offsets()
            .into_iter()
            .map(|offset| {
                let mut n = w.base;
                p.add(&mut n, Word::small(offset));
                n
            })
            .collect())
    }
}

pub(in crate::scalar) struct Pair {
    axes: [Span; 2],
    arms: Vec<Unary>,
}

impl Pair {
    pub(in crate::scalar) fn wires(&self) -> [Id; 2] {
        self.axes.map(|s| s.id)
    }

    fn compile(
        graph: &Graph,
        p: &mut Pool,
        bits: usize,
        ids: [Id; 2],
        spans: &[(Id, usize, Word)],
        bounds: &[Option<(Word, Word)>],
    ) -> Option<Self> {
        // All graph literals must be representable even when an ordinary
        // caller bypasses the AIR front end's validation.
        if graph.wires.iter().any(|w| {
            matches!(w.source, Source::Constant(n)
            if p.negative(n) || !p.fits_bits(n, bits))
        }) {
            return None;
        }
        let mut columns: Vec<_> = (0..graph.wires.len()).map(|_| None).collect();
        for &(id, width, lo) in spans {
            let hi = bounds[id]?.1;
            columns[id] = Some(Unary {
                span: Span { id, lo, hi, width },
                links: [Link::default(); 2],
            });
        }
        let axes = ids.map(|id| columns[id].take().unwrap().span);
        // Every nonsingleton span must come solely from literal bounds.
        // Its endpoints therefore survive the planning pool rewind.
        let constant = |i: Id| matches!(graph.wires[i].source, Source::Constant(_));
        for f in &graph.factors {
            match f.relation {
                Relation::Domain(Sort::Nat, _) => (),
                Relation::Equal([x, y]) | Relation::AtMost([x, y]) if x == y => (),
                Relation::Between([l, h, x]) if constant(l) && constant(h) && !constant(x) => (),
                r @ (Relation::Different(_, [x, y])
                | Relation::Less(_, [x, y])
                | Relation::AtMost([x, y])) => {
                    let (i, v) = if let Some(i) = ids.iter().position(|&id| id == x) {
                        (i, y)
                    } else {
                        (ids.iter().position(|&id| id == y)?, x)
                    };
                    let link = &mut columns[v].as_mut()?.links[i];
                    if !matches!(r, Relation::Different(..)) {
                        link.lower |= y == v;
                        link.upper |= x == v;
                    }
                    link.different |= !matches!(r, Relation::AtMost(_));
                }
                _ => return None,
            }
        }
        let arms = columns.into_iter().flatten().collect::<Vec<_>>();
        // Every component must meet both boundaries. An equality or
        // contradiction cannot leave a uniform interval across all lifts.
        for link in arms.iter().flat_map(|arm| &arm.links) {
            if link.lower && link.upper || !(link.lower || link.upper || link.different) {
                return None;
            }
        }
        let pair = Self { axes, arms };
        let size = graph.wires.len() + graph.factors.len();
        pair.pays(p, &[], 3 * size).then_some(pair)
    }

    fn lifts(&self) -> usize {
        self.axes[0].width * self.axes[1].width
    }

    fn pays(&self, p: &mut Pool, pins: &[Option<Word>], setup: usize) -> bool {
        // The direct assignment callback pays for every original choice
        // plus at least one driver step per row. Reconstruction is common.
        let mut rows = self.lifts();
        let mut per_lift = 1usize;
        for arm in &self.arms {
            let pin = pins.get(arm.span.id).copied().flatten();
            let (d, holes) = arm.domain(p, self.axes, pin, None);
            let Some(n) = d.window(p).and_then(|w| w.len().checked_sub(holes)) else {
                return false;
            };
            if n == 0 {
                return false;
            }
            per_lift = per_lift.saturating_add(1 + arm.span.width);
            rows = rows.saturating_mul(n);
        }
        let direct = rows.saturating_mul(self.arms.len() + 3);
        let projected = setup.saturating_add(self.lifts().saturating_mul(per_lift));
        projected < direct
    }

    pub(super) fn accepts(
        &self,
        graph: &Graph,
        p: &mut Pool,
        pins: &[Option<Word>],
        bindings: usize,
        budget: &mut usize,
    ) -> Result<bool, String> {
        if bindings == 0 {
            return Ok(true);
        }
        if self.axes.iter().any(|s| pins[s.id].is_some()) {
            return Ok(false);
        }
        // Charge even a declined case. No word from this estimate escapes.
        spend(budget, self.arms.len())?;
        let mark = p.mark();
        let setup = 3 * (graph.wires.len() + graph.factors.len()) + 2 * bindings + self.arms.len();
        let pays = self.pays(p, pins, setup);
        p.rewind(mark);
        Ok(pays)
    }

    pub(super) fn solve(
        &self,
        graph: &Graph,
        p: &mut Pool,
        bits: usize,
        pins: &[Option<Word>],
        budget: &mut usize,
        mut visit: impl FnMut(&Pool, &[Word]),
    ) -> Result<Stats, String> {
        let [a, b] = self.axes;
        let mut stats = Stats {
            components: self.arms.len(),
            interval: projection::Cardinality::Small(self.lifts()),
            residues: projection::Cardinality::Small(self.lifts()),
            exclusions: self.lifts(),
            ..Stats::default()
        };
        for i in 0..self.lifts() {
            spend(budget, 1 + self.arms.len())?;
            let fixed = [a.at(p, i / b.width), b.at(p, i % b.width)];
            let mut columns = Vec::with_capacity(self.arms.len());
            for arm in &self.arms {
                let values = arm.values(p, self.axes, pins[arm.span.id], fixed, budget)?;
                columns.push((arm.span.id, values));
            }
            let mut cursor = vec![0; columns.len()];
            loop {
                spend(budget, graph.wires.len() + graph.factors.len())?;
                let choices = self.wires().into_iter().zip(fixed).chain(
                    columns
                        .iter()
                        .zip(&cursor)
                        .map(|((id, values), &i)| (*id, values[i])),
                );
                let cells = graph
                    .reconstruct(p, choices, bits)
                    .ok_or("invalid separator join")?;
                visit(p, &cells);
                stats.witnesses += 1;
                if !advance(&mut cursor, columns.iter().map(|(_, v)| v.len())) {
                    break;
                }
            }
        }
        Ok(stats)
    }
}

// Only after the ordinary planner declines. A hub needs one distinct
// incident edge per private wire and a bound. Try one pair, breaking
// width ties by original ID. The rectangle itself must fit a graph pass.
pub(in crate::scalar) fn probe(
    graph: &Graph,
    p: &mut Pool,
    bits: usize,
    pins: &[usize],
    spans: &[(Id, usize, Word)],
    bounds: &[Option<(Word, Word)>],
    budget: &mut usize,
) -> Result<Option<Pair>, String> {
    spend(budget, spans.len())?;
    let mut axes = [(usize::MAX, 0); 2];
    for &(v, n, _) in spans {
        if pins[v] == 0 && graph.wires[v].incident.len() >= spans.len() - 1 && (n, v) < axes[1] {
            axes[1] = (n, v);
            if axes[1] < axes[0] {
                axes.swap(0, 1);
            }
        }
    }
    let size = graph.wires.len() + graph.factors.len();
    if axes[0].0.saturating_mul(axes[1].0) > size {
        return Ok(None);
    }
    spend(budget, size - spans.len())?;
    Ok(Pair::compile(
        graph,
        p,
        bits,
        axes.map(|(_, v)| v),
        spans,
        bounds,
    ))
}

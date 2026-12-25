//! Compare two affine observations after exact unit links. Both rows
//! come from immutable factor occurrences. Only a proved contradiction
//! changes search. Missing bounds, overflow or exhausted work decline.
use super::{quotient::Quotient, Graph, Id, Op, Pool, Relation, Source, Word};
use crate::number::Digits;

pub(super) struct Credit {
    remaining: usize,
    phase: usize,
}

impl Credit {
    pub(super) fn new(limit: usize) -> Self {
        Self {
            remaining: limit,
            phase: limit,
        }
    }
    pub(super) fn pay(&mut self, n: usize) -> Option<()> {
        let paid = n.min(self.phase).min(self.remaining);
        self.phase -= paid;
        self.remaining -= paid;
        (paid == n).then_some(())
    }

    // The enclosing component already limits every operation. A local
    // phase additionally caps work by the support actually reached.
    fn begin(&mut self, ports: usize) {
        self.phase = ports.saturating_mul(16).min(self.remaining);
    }

    fn writer(&mut self) {
        self.phase = self.phase.saturating_add(3 * 16).min(self.remaining);
    }

    // The unit walk debits the component while the producer walk
    // pauses. It cannot replenish that walk's remaining allowance.
    fn coordinate(
        &mut self,
        p: &mut Pool,
        q: &mut Quotient<'_, '_>,
        id: Id,
    ) -> Option<(Id, bool, i128)> {
        let row = self.phase;
        self.phase = self.remaining;
        let result = q.coordinate(p, id, self);
        self.phase = row.min(self.remaining);
        result
    }

    // The optional test never interns a coefficient. A borrowed
    // magnitude either fits a checked local operand or stops the test.
    pub(super) fn integer(&mut self, p: &Pool, n: Word) -> Option<i128> {
        self.pay(2)?;
        let value = match p.digits(n) {
            Digits::Inline([lo, hi, 0, 0]) => u128::from(lo) | (u128::from(hi) << 64),
            Digits::Pooled(xs) if xs.len() <= 4 => {
                self.pay(xs.len())?;
                xs.iter()
                    .rev()
                    .fold(0u128, |a, &x| (a << 32) | u128::from(x))
            }
            _ => return None,
        };
        let value = i128::try_from(value).ok()?;
        Some(if p.negative(n) { -value } else { value })
    }
}

type Pair = [i128; 2];

fn times([a, b]: Pair, k: i128) -> Option<Pair> {
    Some([a.checked_mul(k)?, b.checked_mul(k)?])
}

fn add(to: &mut Pair, [a, b]: Pair) -> Option<()> {
    to[0] = to[0].checked_add(a)?;
    to[1] = to[1].checked_add(b)?;
    Some(())
}

// Linear scans are intentional. Prepay the entire scan and, if the
// vector must grow, room for the new entry and copying the old ones.
fn include(group: &mut Vec<(Id, Pair)>, id: Id, value: Pair, c: &mut Credit) -> Option<()> {
    if value == [0, 0] {
        return Some(());
    }
    c.pay(group.len() + 2)?;
    if let Some((_, old)) = group.iter_mut().find(|(i, _)| *i == id) {
        return add(old, value);
    }
    if group.len() == group.capacity() {
        c.pay(group.len() + 1)?;
        group.try_reserve(1).ok()?;
    }
    group.push((id, value));
    Some(())
}

#[derive(Default)]
struct Rows {
    constant: Pair,
    columns: Vec<(Id, Pair)>,
}

impl Rows {
    fn expand(
        graph: &Graph<'_>,
        p: &mut Pool,
        q: &mut Quotient<'_, '_>,
        pair: [usize; 2],
        c: &mut Credit,
    ) -> Option<Self> {
        c.begin(4); // two equality occurrences
        let mut rows = Self::default();
        let mut pending = Vec::new();
        for (side, idx) in pair.into_iter().enumerate() {
            c.pay(3)?;
            let Relation::Equal([x, y]) = graph.factors.get(idx)?.relation else {
                return None;
            };
            let mut term = [0; 2];
            term[side] = 1;
            include(&mut pending, x, term, c)?;
            term[side] = -1;
            include(&mut pending, y, term, c)?;
        }
        while !pending.is_empty() {
            // Resolve newest writers first. Both consumers contribute
            // before expanding a shared definition, so cancellation can
            // also remove the work below a writer.
            c.pay(pending.len() + 2)?;
            let next = pending
                .iter()
                .enumerate()
                .max_by_key(|(_, (id, _))| match graph.wires[*id].source {
                    Source::Result(i) => Some(i),
                    _ => None,
                })?
                .0;
            let (id, value) = pending.swap_remove(next);
            if value == [0, 0] {
                continue;
            }
            match graph.wires[id].source {
                Source::Constant(k) => {
                    add(&mut rows.constant, times(value, c.integer(p, k)?)?)?;
                    continue;
                }
                Source::Result(index) => {
                    // Descending producer IDs coalesce all active users
                    // before this occurrence. Only this writer earns credit.
                    c.writer();
                    c.pay(5)?;
                    let Relation::Define(eq) = graph.factors[index].relation else {
                        return None;
                    };
                    let [x, y, z] = eq.ports;
                    if z != id {
                        return None;
                    }
                    match eq.op {
                        Op::Add | Op::Sub => {
                            include(&mut pending, x, value, c)?;
                            let right = if eq.op == Op::Add {
                                value
                            } else {
                                times(value, -1)?
                            };
                            include(&mut pending, y, right, c)?;
                            continue;
                        }
                        Op::Mul => {
                            if let Some((k, other)) =
                                [(x, y), (y, x)].into_iter().find_map(|(a, b)| {
                                    if let Source::Constant(k) = graph.wires[a].source {
                                        Some((k, b))
                                    } else {
                                        None
                                    }
                                })
                            {
                                include(&mut pending, other, times(value, c.integer(p, k)?)?, c)?;
                                continue;
                            }
                        }
                    }
                }
                Source::Choice => {}
            }
            // An opaque product remains an observed wire. Use a
            // representative only as a coordinate, never as a writer.
            let (root, reflected, offset) = c.coordinate(p, q, id)?;
            add(&mut rows.constant, times(value, offset)?)?;
            let signed = if reflected { times(value, -1)? } else { value };
            include(&mut rows.columns, root, signed, c)?;
        }
        c.pay(rows.columns.len())?;
        rows.columns.retain(|&(_, a)| a != [0, 0]);
        Some(rows)
    }
}

// First argument is already nonnegative. Exact divisibility is a
// necessary condition even when both projected intervals overlap.
fn gcd(mut a: i128, b: i128, c: &mut Credit) -> Option<i128> {
    let mut b = b.checked_abs()?;
    while b != 0 {
        c.pay(1)?;
        (a, b) = (b, a % b);
    }
    Some(a)
}

struct Rest {
    lo: i128,
    hi: i128,
    offset: i128,
    divisor: i128,
}

impl Rest {
    fn new(n: i128) -> Self {
        Self {
            lo: n,
            hi: n,
            offset: n,
            divisor: 0,
        }
    }
    fn include(&mut self, k: i128, lo: i128, hi: i128, c: &mut Credit) -> Option<()> {
        c.pay(4)?;
        let a = k.checked_mul(lo)?;
        let b = k.checked_mul(hi)?;
        self.lo = self.lo.checked_add(a.min(b))?;
        self.hi = self.hi.checked_add(a.max(b))?;
        if lo == hi {
            self.offset = self.offset.checked_add(a)?;
        } else {
            self.divisor = gcd(self.divisor, k, c)?;
        }
        Some(())
    }
    // k*form + rest = 0. Round both bounds inward. An impossible
    // exact quotient gives a crossed interval.
    fn pull(&self, k: i128) -> Option<Pair> {
        let (lo, hi) = if k < 0 {
            (self.lo, self.hi)
        } else {
            (self.hi.checked_neg()?, self.lo.checked_neg()?)
        };
        let d = k.checked_abs()?;
        Some([
            lo.div_euclid(d) + i128::from(lo.rem_euclid(d) != 0),
            hi.div_euclid(d),
        ])
    }
}

impl Rows {
    fn disjoint(self, q: &Quotient<'_, '_>, c: &mut Credit) -> Option<bool> {
        // Do not carry credit for cancelled columns or unrelated wires.
        c.begin(self.columns.len().saturating_add(2));
        let mut rests = self.constant.map(Rest::new);
        let mut pivot = None;
        let mut scale = 0;
        // Group the first shared column with columns in the same
        // rational direction. A shared coordinate is an integer form:
        // dividing one restricted row by its signed gcd gives the
        // primitive coefficients of that form for both observations.
        for (root, [a, b]) in self.columns {
            c.pay(4)?;
            let bounds = q.bounds(root);
            if a != 0 && b != 0 && bounds.is_none_or(|(l, h)| l != h) {
                if pivot.is_none() {
                    let g = gcd(a.checked_abs()?, b, c)?;
                    pivot = Some([a / g, b / g]);
                }
                let [x, y] = pivot?;
                let ratio = a.checked_div(x)?;
                if x.checked_mul(ratio)? == a && y.checked_mul(ratio)? == b {
                    scale = gcd(scale, ratio, c)?;
                    continue;
                }
            }
            let (lo, hi) = bounds?;
            if lo > hi {
                return Some(true);
            }
            for (term, k) in rests.iter_mut().zip([a, b]) {
                if k != 0 {
                    term.include(k, lo, hi, c)?;
                }
            }
        }
        let Some([a, b]) = pivot else {
            return Some(false);
        };
        let [x, y] = rests;
        c.pay(14)?;
        let [k, l] = times([a, b], scale)?;
        let [xl, xh] = x.pull(k)?;
        let [yl, yh] = y.pull(l)?;
        if xl.max(yl) > xh.min(yh) {
            return Some(true);
        }

        // Eliminate the common form once. The remaining equality must
        // be divisible by the gcd of the two scaled residual strides.
        c.pay(8)?;
        for (rest, factor) in [(&x, k), (&y, l)] {
            if rest.offset % gcd(rest.divisor, factor, c)? != 0 {
                return Some(true);
            }
        }
        let left = l.checked_abs()?.checked_mul(x.divisor)?;
        let right = k.checked_mul(y.divisor)?;
        let d = gcd(left, right, c)?;
        if d <= 1 {
            return Some(false);
        }
        let offset = l
            .checked_mul(x.offset)?
            .checked_sub(k.checked_mul(y.offset)?)?;
        Some(offset % d != 0)
    }
}

pub(super) fn reject(
    graph: &Graph<'_>,
    p: &mut Pool,
    q: &mut Quotient<'_, '_>,
    pair: [usize; 2],
    c: &mut Credit,
) -> Option<bool> {
    Rows::expand(graph, p, q, pair, c)?.disjoint(q, c)
}

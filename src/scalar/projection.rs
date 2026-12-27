//! Necessary conditions on a separator, derived from the original factors.
//! For every valid assignment, each wire belongs to its hull, its residue
//! mask and its interval cover. Each transfer preserves these three facts
//! independently. Meeting constraints never discards a valid witness.
use super::*;
use crate::number::one;
use crate::solver::{Domain, View};
use std::collections::VecDeque;

#[path = "difference.rs"]
mod difference;

#[cfg(all(test, feature = "bench"))]
#[path = "planning.rs"]
mod planning;

// Counts are diagnostics, never work allowances. Wide sparse cuts
// retain their exact decimal counts without borrowing the query pool.
#[derive(Debug)]
pub(super) enum Cardinality {
    Small(usize),
    Large(Box<str>),
}

impl Default for Cardinality {
    fn default() -> Self {
        Self::Small(0)
    }
}
impl std::fmt::Display for Cardinality {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Small(n) => n.fmt(f),
            Self::Large(n) => f.write_str(n),
        }
    }
}

pub(super) struct Projection {
    pub interval: Cardinality,
    pub residues: Cardinality,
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
    fn within(self, p: &mut Pool, limit: usize) -> bool {
        self.empty(p) || self.width(p).is_some_and(|n| n <= limit)
    }
    fn tail(self, p: &Pool, mask: u64, len: u32) -> usize {
        (mask.rotate_right(p.residue64(self.0)) & ((1u64 << len) - 1)).count_ones() as usize
    }
    fn residue_count(self, p: &Pool, mask: u64, n: usize) -> usize {
        n / 64 * mask.count_ones() as usize + self.tail(p, mask, (n % 64) as u32)
    }
    fn counts(self, p: &mut Pool, mask: u64) -> (Cardinality, Cardinality) {
        use Cardinality::*;
        if let Some(n) = self.width(p) {
            return (Small(n), Small(self.residue_count(p, mask, n)));
        }
        let mut n = self.1;
        p.sub(&mut n, self.0);
        p.add(&mut n, one());
        let mut blocks = p.divide(n, Word::small(64)).unwrap().0;
        p.mul(&mut blocks, Word::small(mask.count_ones() as usize));
        p.add(&mut blocks, Word::small(self.tail(p, mask, p.residue64(n))));
        (Large(p.show(n).into()), Large(p.show(blocks).into()))
    }

    fn mask(self, p: &mut Pool) -> u64 {
        match self.width(p) {
            Some(n) if n < 64 => (u64::MAX >> (64 - n)).rotate_left(p.residue64(self.0)),
            _ => u64::MAX,
        }
    }
    fn domain(self, p: &Pool) -> Domain {
        let mut d = Domain::default();
        d.lower(p, self.0);
        d.upper(p, self.1);
        d
    }

    // A variable cofactor projects an interval. Neither divisibility
    // nor holes are inferred by quotient bounds alone.
    fn factor(self, p: &mut Pool, scale: Span, out: Span) -> Option<Self> {
        let mut candidate = self.domain(p);
        let target = out.domain(p);
        let divisor = scale.domain(p);
        candidate.factor(p, &target, &divisor).ok()?;
        let (l, h) = candidate.endpoints()?;
        let span = Span(l, h);
        (span != self).then_some(span)
    }

    fn preimage(self, p: &mut Pool, factor: Word) -> Option<Self> {
        let (mut lo, rem) = p.divide(self.0, factor)?;
        let hi = p.divide(self.1, factor)?.0;
        // Euclidean remainders are nonnegative for either divisor sign.
        // Round the lower endpoint inward before reversing a negative scale.
        if p.negative(factor) {
            if rem != zero() {
                p.sub(&mut lo, one());
            }
            Some(Self(hi, lo))
        } else {
            if rem != zero() {
                p.add(&mut lo, one());
            }
            Some(Self(lo, hi))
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

// The declared outputs may meet at a wire through separate equalities.
// Preserve every occurrence and omit a writer that itself reads the cut.
fn writers<'g>(graph: &'g Graph<'_>, wire: Id) -> impl Iterator<Item = Equation> + 'g {
    graph.wires[wire].incident.iter().filter_map(move |&i| {
        let f = match graph.factors[i].relation {
            Relation::Equal([x, y]) => {
                let v = if wire == x { y } else { x };
                let Source::Result(f) = graph.wires[v].source else {
                    return None;
                };
                f
            }
            Relation::Define(eq) if eq.ports[2] == wire => i,
            _ => return None,
        };
        let Relation::Define(eq) = graph.factors[f].relation else {
            return None;
        };
        (!eq.ports[..2].contains(&wire)).then_some(eq)
    })
}

// The rectangle is only a superset of valid pairs. Repeated inputs
// and other constraints can make many of the combinations impossible.
struct Rectangle {
    x: Word,
    xs: usize,
    y: Word,
    ys: usize,
}

fn rectangle(
    p: &mut Pool,
    graph: &Graph<'_>,
    cut: Id,
    target: Span,
    bounds: impl Fn(Id) -> Option<Span>,
    limit: usize,
    fuel: &mut usize,
) -> Result<Option<Rectangle>, String> {
    for eq in writers(graph, cut) {
        if eq.op != Op::Mul {
            continue;
        }
        let [x, y, _] = eq.ports;
        let (Some(a), Some(b)) = (bounds(x), bounds(y)) else {
            continue;
        };
        spend(fuel, 4)?;
        let left = a.factor(p, b, target).unwrap_or(a);
        let right = b.factor(p, a, target).unwrap_or(b);
        let (Some(xs), Some(ys)) = (left.width(p), right.width(p)) else {
            continue;
        };
        // Guard both the multiplication and the allocation, even when
        // the endpoints and the distance between products are enormous.
        if xs <= limit / ys {
            return Ok(Some(Rectangle {
                x: left.0,
                xs,
                y: right.0,
                ys,
            }));
        }
    }
    Ok(None)
}

impl Rectangle {
    fn project(self, p: &mut Pool, summary: &mut Cover, fuel: &mut usize) -> Result<(), String> {
        let pairs = self.xs * self.ys;
        spend(fuel, pairs)?;
        let mut points = Vec::with_capacity(pairs);
        let mut x = self.x;
        for _ in 0..self.xs {
            let mut y = self.y;
            for _ in 0..self.ys {
                let z = Op::Mul.eval(p, x, y);
                points.push(Span(z, z));
                p.add(&mut y, one());
            }
            p.add(&mut x, one());
        }
        let values = ordered_union(p, points, fuel)?;
        spend(fuel, summary.runs.len() + values.len())?;
        summary.runs = intersect(p, &summary.runs, &values);
        summary.reduce(p);
        Ok(())
    }
}

// Test interval overlap without allocating a cover or visiting any
// boundary values. No guessed case value contributes an input span.
pub(super) fn overlap(
    p: &mut Pool,
    graph: &Graph<'_>,
    cut: Id,
    bounds: &[Option<(Word, Word)>],
    limit: usize,
    fuel: &mut usize,
) -> Result<Option<(Word, usize)>, String> {
    let mut images = writers(graph, cut).filter_map(|eq| {
        let [x, y, _] = eq.ports;
        Some((eq.op, bounds[x]?, bounds[y]?))
    });
    let (Some(first), Some(second)) = (images.next(), images.next()) else {
        return Ok(None);
    };
    let image = |p: &mut Pool, (op, (a, b), (u, v))| Span(a, b).image(p, op, Span(u, v));
    spend(fuel, 1)?;
    let mut meet = image(p, first);
    for writer in std::iter::once(second).chain(images) {
        spend(fuel, 1)?;
        let span = image(p, writer);
        meet = meet.meet(p, span);
        if meet.empty(p) {
            return Ok(Some((meet.0, 0)));
        }
    }
    if let Some(n) = meet.width(p).filter(|&n| n <= limit) {
        return Ok(Some((meet.0, n)));
    }
    if limit == 0 {
        return Ok(None);
    }
    let product = rectangle(
        p,
        graph,
        cut,
        meet,
        |v| bounds[v].map(|(lo, hi)| Span(lo, hi)),
        limit,
        fuel,
    )?;
    Ok(product.map(|r| (meet.0, r.xs * r.ys)))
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

// Images of disjoint private intervals can overlap or arrive out of order.
fn order(p: &Pool, images: &mut [Span]) -> usize {
    let mut comparisons = 0;
    images.sort_unstable_by(|a, b| {
        comparisons += 1;
        if a.0 == b.0 {
            std::cmp::Ordering::Equal
        } else if p.less(a.0, b.0) {
            std::cmp::Ordering::Less
        } else {
            std::cmp::Ordering::Greater
        }
    });
    comparisons
}

fn ordered_union(p: &Pool, mut images: Vec<Span>, fuel: &mut usize) -> Result<Vec<Span>, String> {
    spend(fuel, images.len())?;
    spend(fuel, order(p, &mut images))?;
    Ok(runs(p, images))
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

// A run stores its first value and exclusive rank end. Neither the
// origin nor the distance across a gap needs to fit in a machine word.
pub(crate) struct RankedRuns(Box<[(Word, usize)]>);

impl RankedRuns {
    fn from_ordered(p: &mut Pool, spans: Vec<Span>) -> Option<Self> {
        let mut end = 0usize;
        let mut index = Vec::with_capacity(spans.len());
        for span in spans {
            end = end.checked_add(span.width(p)?)?;
            index.push((span.0, end));
        }
        Some(Self(index.into_boxed_slice()))
    }

    pub(crate) fn points(p: &Pool, points: Vec<Word>) -> Self {
        let mut images: Vec<_> = points.into_iter().map(|n| Span(n, n)).collect();
        order(p, &mut images);
        images.dedup();
        Self(
            images
                .into_iter()
                .enumerate()
                .map(|(i, s)| (s.0, i + 1))
                .collect(),
        )
    }

    #[cfg(test)]
    pub(crate) fn union(
        p: &mut Pool,
        spans: Vec<(Word, Word)>,
        hull: bool,
    ) -> Result<Self, String> {
        let mut images = spans
            .into_iter()
            .map(|(a, b)| Span(a, b))
            .collect::<Vec<_>>();
        order(p, &mut images);
        let mut spans = runs(p, images);
        if hull && spans.len() > 1 {
            spans[0].1 = spans.last().unwrap().1;
            spans.truncate(1);
        }
        Self::from_ordered(p, spans).ok_or_else(|| "axis too wide".into())
    }

    // Clip and union closed holes once. A caller seeking just the
    // first survivor need not fit the total width in a machine index.
    fn complement(
        p: &mut Pool,
        (low, high): (Word, Word),
        holes: impl Iterator<Item = (Word, Word)>,
    ) -> Vec<Span> {
        let outer = Span(low, high);
        let mut cuts: Vec<_> = holes.map(|(l, h)| outer.meet(p, Span(l, h))).collect();
        order(p, &mut cuts);
        let mut spans = Vec::new();
        let mut start = low;
        for Span(mut l, h) in runs(p, cuts) {
            if p.less(start, l) {
                p.sub(&mut l, one());
                spans.push(Span(start, l));
            }
            start = h;
            p.add(&mut start, one());
        }
        if !p.less(high, start) {
            spans.push(Span(start, high));
        }
        spans
    }

    pub(crate) fn first_excluding(
        p: &mut Pool,
        bounds: (Word, Word),
        holes: impl Iterator<Item = (Word, Word)>,
    ) -> Option<Word> {
        Self::complement(p, bounds, holes).first().map(|s| s.0)
    }

    // None means rank overflow. An empty complement has zero ranks.
    pub(crate) fn excluding(
        p: &mut Pool,
        bounds: (Word, Word),
        holes: impl Iterator<Item = (Word, Word)>,
    ) -> Option<Self> {
        let spans = Self::complement(p, bounds, holes);
        Self::from_ordered(p, spans)
    }

    // Translation preserves each span's length and rank end.
    pub(crate) fn translate(&mut self, p: &mut Pool, by: Word) {
        for (lo, _) in self.0.iter_mut() {
            p.add(lo, by);
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.0.last().map_or(0, |&(_, end)| end)
    }

    // Expose one closed run in either order without expanding ranks.
    pub(crate) fn span(&self, p: &mut Pool, j: usize, reverse: bool) -> Option<(Word, Word)> {
        let i = if reverse {
            self.0.len().checked_sub(j.checked_add(1)?)?
        } else {
            j
        };
        let &(lo, end) = self.0.get(i)?;
        let mut hi = lo;
        p.add(&mut hi, Word::small(end - self.start(i) - 1));
        Some((lo, hi))
    }

    // Join sparse covers across alternative clauses without expanding
    // the included runs or visiting the gaps.
    #[cfg(test)]
    pub(crate) fn spans(&self, p: &mut Pool) -> Vec<(Word, Word)> {
        (0..self.0.len())
            .map(|i| self.span(p, i, false).unwrap())
            .collect()
    }

    pub(crate) fn cost(&self) -> usize {
        let words_per_run = size_of::<(Word, usize)>() / size_of::<usize>();
        words_per_run * self.0.len()
    }

    fn start(&self, i: usize) -> usize {
        if i == 0 {
            0
        } else {
            self.0[i - 1].1
        }
    }

    // Delete sorted original ordinals in one pass. Each cut emits
    // at most one additional span, regardless of the width of a gap.
    pub(crate) fn omit(&self, p: &mut Pool, cuts: &[usize], left: &mut usize) -> Option<Self> {
        let work = self.0.len().checked_add(cuts.len())?;
        *left = left.saturating_sub(work);
        if *left == 0 {
            return None;
        }
        let mut spans = Vec::with_capacity(work);
        let (mut cursor, mut removed) = (0, 0);
        for &(mut first, end) in &self.0 {
            while let Some(&cut) = cuts.get(removed).filter(|&&i| i < end) {
                let prefix = cut.checked_sub(cursor)?;
                if prefix != 0 {
                    spans.push((first, cut - removed));
                }
                removed += 1;
                cursor = cut + 1;
                if cursor < end {
                    p.add(&mut first, Word::small(prefix + 1));
                }
            }
            if cursor < end {
                spans.push((first, end - removed));
            }
            cursor = end;
        }
        (removed == cuts.len()).then(|| Self(spans.into_boxed_slice()))
    }

    pub(crate) fn rank(&self, p: &mut Pool, mut n: Word) -> Option<usize> {
        let j = self
            .0
            .partition_point(|&(lo, _)| !p.less(n, lo))
            .checked_sub(1)?;
        p.sub(&mut n, self.0[j].0);
        let rank = self.start(j).checked_add(n.index_value()?)?;
        (rank < self.0[j].1).then_some(rank)
    }

    pub(crate) fn select(&self, p: &mut Pool, rank: usize) -> Word {
        let j = self.0.partition_point(|&(_, end)| end <= rank);
        let mut n = self.0[j].0;
        p.add(&mut n, Word::small(rank - self.start(j)));
        debug_assert_eq!(self.rank(p, n), Some(rank));
        n
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Cover {
    hull: Span,
    mask: u64,
    runs: Vec<Span>,
}
impl Cover {
    fn full(p: &mut Pool, bits: usize) -> Self {
        let mut max = one();
        for _ in 0..bits {
            let b = max;
            p.add(&mut max, b);
        }
        p.sub(&mut max, one());
        Self::interval(p, Span(zero(), max))
    }
    fn wire(&self, p: &mut Pool, source: Source) -> Self {
        match source {
            Source::Constant(n) => Self::interval(p, Span(n, n)),
            _ => self.clone(),
        }
    }
    fn empty() -> Self {
        Self {
            hull: Span(one(), zero()),
            mask: 0,
            runs: Vec::new(),
        }
    }
    fn interval(p: &mut Pool, hull: Span) -> Self {
        if hull.empty(p) {
            return Self::empty();
        }
        Self {
            hull,
            mask: hull.mask(p),
            runs: vec![hull],
        }
    }
    // Project the conjunction back onto each of its summaries. One
    // rotation of the mask from each endpoint skips at most 63 values.
    // No holes are enumerated and no run is split.
    fn reduce(&mut self, p: &mut Pool) {
        let allowed = self.mask;
        if allowed == 0 || self.hull.empty(p) {
            *self = Self::empty();
            return;
        }
        let mut surviving = 0;
        self.runs.retain_mut(|span| {
            if *span != self.hull {
                *span = span.meet(p, self.hull);
                if span.empty(p) {
                    return false;
                }
            }
            let available = allowed & span.mask(p);
            if available == 0 {
                return false;
            }
            surviving |= available;
            let skip = available.rotate_right(p.residue64(span.0)).trailing_zeros();
            let back = available
                .rotate_left(63 - p.residue64(span.1))
                .leading_zeros();
            if skip != 0 {
                p.add(&mut span.0, Word::small(skip as usize));
            }
            if back != 0 {
                p.sub(&mut span.1, Word::small(back as usize));
            }
            true
        });
        if let [first, ..] = self.runs.as_slice() {
            self.hull = Span(first.0, self.runs.last().unwrap().1);
            self.mask = surviving;
        } else {
            *self = Self::empty();
        }
    }
    fn meet(&mut self, p: &mut Pool, b: &Self) {
        self.hull = self.hull.meet(p, b.hull);
        self.mask &= b.mask;
        self.runs = intersect(p, &self.runs, &b.runs);
        self.reduce(p);
    }
    fn omit(&mut self, p: &mut Pool, n: Word) {
        let mut left = n;
        p.sub(&mut left, one());
        let mut right = n;
        p.add(&mut right, one());
        let pieces = runs(p, [Span(self.hull.0, left), Span(right, self.hull.1)]);
        self.runs = intersect(p, &self.runs, &pieces);
        self.reduce(p);
    }
    // Walk the hull in order, emitting the intersection of all three
    // summaries. Count residue matches before exclusions for diagnostics.
    fn scan(&self, p: &mut Pool, width: usize, mut emit: impl FnMut(Word)) -> usize {
        let mut residues = 0;
        let mut run = 0;
        let mut v = self.hull.0;
        for _ in 0..width {
            if self.mask & (1 << p.residue64(v)) != 0 {
                residues += 1;
                while run < self.runs.len() && p.less(self.runs[run].1, v) {
                    run += 1
                }
                if run < self.runs.len() && !p.less(v, self.runs[run].0) {
                    emit(v);
                }
            }
            p.add(&mut v, one());
        }
        residues
    }
    // With a fixed scale, multiplying singleton runs gives the exact
    // strided image. Exposing them preserves the input support, even
    // when the two operands are related elsewhere in the graph.
    fn points(&mut self, p: &mut Pool, quota: &mut usize, fuel: &mut usize) -> Result<(), String> {
        let Some(n) = self.hull.width(p).filter(|&n| n > 1 && n <= *quota) else {
            return Ok(());
        };
        *quota -= n;
        spend(fuel, n + self.runs.len())?;
        let mut points = Vec::with_capacity(n);
        self.scan(p, n, |v| points.push(Span(v, v)));
        self.runs = points;
        Ok(())
    }
    // A single uninterrupted output span containing the whole
    // forward hull leaves only residue classes to check.
    fn contains_hull(&self, p: &Pool, image: Span) -> bool {
        self.runs.as_slice() == [self.hull] && self.hull.meet(p, image) == image
    }

    // Multiplication need not be invertible modulo 64. Check every
    // input residue against its own image, even for a multiple of 64.
    fn inverse_mask(&self, stride: u32) -> u64 {
        if self.mask == u64::MAX || self.mask == 0 || stride == 1 {
            return self.mask;
        }
        let mut allowed = 0;
        for i in 0..64 {
            if self.mask & (1 << ((i * stride) % 64)) != 0 {
                allowed |= 1 << i;
            }
        }
        allowed
    }

    // Pull back each ordered run independently. Exact Euclidean
    // division never needs a machine-sized end point or stride.
    fn preimage(&self, p: &mut Pool, factor: Word) -> Option<Self> {
        if factor == zero() {
            return None;
        }
        if factor == one() {
            return Some(self.clone());
        }
        let mask = self.inverse_mask(p.residue64(factor));
        if mask == 0 {
            return Some(Self::empty());
        }
        let mut runs = Vec::with_capacity(self.runs.len());
        for &span in &self.runs {
            let hit = span.preimage(p, factor)?;
            if !hit.empty(p) {
                runs.push(hit);
            }
        }
        if p.negative(factor) {
            runs.reverse();
        }
        let Some(first) = runs.first() else {
            return Some(Self::empty());
        };
        let hull = Span(first.0, runs.last().unwrap().1);
        Some(Self { hull, mask, runs })
    }
    fn image(&self, p: &mut Pool, op: Op, y: &Self, same_wire: bool) -> Self {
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
            mask: op.wire_residues(self.mask, y.mask, same_wire),
            runs: intersect(p, &runs(p, left), &runs(p, right)),
        }
    }

    fn through(&mut self, p: &mut Pool, h: View) {
        if h == View::translation(zero()) || self.hull.empty(p) {
            return;
        }
        let before = self.hull;
        let image = |p: &mut Pool, Span(lo, hi)| {
            let (a, b) = h.interval(p, (lo, hi));
            Span(a, b)
        };
        self.hull = image(p, before);
        self.mask = h.residues(p, self.mask);
        for s in &mut self.runs {
            *s = if *s == before {
                self.hull
            } else {
                image(p, *s)
            };
        }
        if h.reflected {
            self.runs.reverse();
        }
    }
}

// A repeated port needs a fixed point. Distinct ports need just one
// meet since the right result is the inverse image of the intersection.
fn link(p: &mut Pool, state: &mut [Cover], ports: &[Id], (x, h, y): (Id, View, Id)) -> Vec<Id> {
    let (left, right) = if x == y {
        let next = match h.fixed(p) {
            Ok(None) => return Vec::new(),
            Err(()) => Cover::empty(),
            Ok(Some(k)) => {
                let mut point = Cover::interval(p, Span(k, k));
                point.meet(p, &state[x]);
                point
            }
        };
        if state[x] == next {
            return Vec::new();
        }
        state[x] = next;
        (true, true)
    } else {
        if h == View::translation(zero()) && state[x] == state[y] {
            return Vec::new();
        }
        let mut common = state[y].clone();
        common.through(p, h);
        if common == state[x] {
            return Vec::new();
        }
        common.meet(p, &state[x]);
        let left = common != state[x];
        if left {
            state[x].clone_from(&common);
        }
        let back = h.inverse(p);
        common.through(p, back);
        let right = common != state[y];
        if right {
            state[y] = common;
        }
        (left, right)
    };
    // Preserve all occurrences in the original order for wakeups.
    ports
        .iter()
        .copied()
        .filter(|&v| v == x && left || v == y && right)
        .collect()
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
    let edge = match r {
        Relation::Equal([x, y]) => Some((x, View::translation(zero()), y)),
        Relation::Define(eq) => ports.iter().enumerate().find_map(|(i, &v)| {
            let Span(k, hi) = state[v].hull;
            if k == hi {
                eq.pivot(p, i, k)
            } else {
                None
            }
        }),
        _ => None,
    };
    if let Some(edge) = edge {
        return Ok(link(p, state, ports, edge));
    }
    let old: Vec<_> = ports.iter().map(|&id| state[id].clone()).collect();
    let mut narrow = |v: Id, rhs: Cover, p: &mut Pool| state[v].meet(p, &rhs);
    match r {
        Relation::Domain(..) => (),
        Relation::Equal(_) => unreachable!("equality always has an identity edge"),
        Relation::Different(_, [x, y]) | Relation::Less(_, [x, y]) if x == y => {
            state[x] = Cover::empty();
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
            let forward = old[0].image(p, op, &old[1], x == y);
            let hull = forward.hull;
            let mask = forward.mask;
            narrow(z, forward, p);
            match op {
                Op::Add => {
                    narrow(x, old[2].image(p, Op::Sub, &old[1], z == y), p);
                    narrow(y, old[2].image(p, Op::Sub, &old[0], z == x), p);
                }
                Op::Sub => {
                    narrow(x, old[2].image(p, Op::Add, &old[1], z == y), p);
                    narrow(y, old[0].image(p, Op::Sub, &old[2], x == z), p);
                }
                Op::Mul => {
                    // When the scale is zero the forward check is the
                    // only restriction. Both input orders use the same
                    // old covers, including for aliased source ports.
                    for (scale, input, id) in [(&old[0], &old[1], y), (&old[1], &old[0], x)] {
                        let Span(k, hi) = scale.hull;
                        if input.hull.0 == input.hull.1 || hi == zero() {
                            continue;
                        }
                        if k != hi {
                            // If 0*input = 0 remains possible this direction
                            // cannot reject any input value.
                            let out = old[2].hull;
                            if !(k == zero() && out.0 == zero()) && out.meet(p, hull) != hull {
                                spend(fuel, 2)?;
                                if let Some(next) = input.hull.factor(p, scale.hull, out) {
                                    narrow(id, Cover::interval(p, next), p);
                                }
                            }
                            if x == y {
                                break;
                            }
                        } else if old[2].contains_hull(p, hull) {
                            if mask & !old[2].mask != 0 {
                                let mut bound = input.clone();
                                bound.mask = old[2].inverse_mask(p.residue64(k));
                                narrow(id, bound, p);
                            }
                        } else if let Some(bound) = old[2].preimage(p, k) {
                            narrow(id, bound, p);
                        }
                    }
                }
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
    split_reuses: usize,
    split_steps: usize,
    cycles: usize,
    cycle_steps: usize,
}

impl std::fmt::Display for Work {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "visits={} reads={} deductions={} reuses={} changed={} irrelevant={} split_reuses={} split_steps={} cycles={} cycle_steps={}",
            self.visits,
            self.reads,
            self.deductions,
            self.reuses,
            self.changed,
            self.irrelevant,
            self.split_reuses,
            self.split_steps,
            self.cycles,
            self.cycle_steps
        )
    }
}

// Discovery returns a witness in original wire and factor IDs. Replay
// must justify a conclusion before it can be reused under these pins.
struct Witness {
    factors: Vec<usize>,
    requires: Vec<(Id, Word)>,
    cycle: Option<difference::Cycle>,
}
struct Reason {
    proof: Witness,
    // The wire and branch count reconstruct the balanced partition
    // from the checked bounds. No branch assumption survives.
    split: Option<(Id, usize)>,
    conclusion: Cover,
}
impl Witness {
    fn applies(&self, pins: &[Option<Word>]) -> bool {
        self.requires
            .iter()
            .all(|&(id, n)| pins.get(id) == Some(&Some(n)))
    }
}

struct Derivation<'a> {
    state: Vec<Cover>,
    pending: Vec<bool>,
    work: &'a mut Work,
}

#[derive(Default)]
struct Trace {
    steps: Vec<(usize, Vec<Id>)>,
    cycle: Option<difference::Cycle>,
}

impl Derivation<'_> {
    fn derive(
        &mut self,
        graph: &Graph<'_>,
        p: &mut Pool,
        boundary: Option<(Id, &[Option<Word>])>,
        part: &[usize],
        cyclic: bool,
        fuel: &mut usize,
    ) -> Result<Trace, String> {
        let state = &mut self.state;
        let pending = &mut self.pending;
        let mut todo = VecDeque::new();
        for &i in part {
            pending[i] = true;
            todo.push_back(i);
        }
        let mut proof = Trace::default();
        let mut reconsider = part.len();
        while let Some(i) = todo.pop_front() {
            pending[i] = false;
            self.work.visits += 1;
            let changed = step(graph.factors[i].relation, p, state, fuel)?;
            if changed.is_empty() {
                continue;
            }
            if changed.iter().any(|&id| state[id].hull.empty(p)) {
                proof.steps.push((i, changed));
                break;
            }
            for &id in &changed {
                // Shared ports are either initialized as singletons
                // or form the cut. Neither schedules a sibling here.
                if boundary.is_some_and(|(cut, pins)| id == cut || pins[id].is_some())
                    || matches!(graph.wires[id].source, Source::Constant(_))
                {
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
            proof.steps.push((i, changed));
            // More productive visits than factors implies repeated
            // tightening. Check for drift, revisiting if new bounds
            // accumulate. A missing certificate never rejects a branch.
            if cyclic && proof.steps.len() > reconsider && !todo.is_empty() {
                let start = *fuel;
                proof.cycle = difference::propose(graph, part, p, state, fuel)?;
                self.work.cycle_steps += start - *fuel;
                if proof.cycle.is_some() {
                    break;
                }
                reconsider = reconsider.saturating_mul(2);
            }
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
    trace: Trace,
    state: &[Cover],
    needed: &mut [bool],
    pins: &[Option<Word>],
) -> Witness {
    let mut factors = Vec::new();
    let mut requires = Vec::new();
    let mark = |v: Id, needed: &mut [bool], requires: &mut Vec<_>| {
        if !needed[v] {
            needed[v] = true;
            if let Some(n) = pins[v] {
                requires.push((v, n))
            }
        }
    };
    if let Some(cycle) = &trace.cycle {
        for v in cycle.reads(graph) {
            mark(v, needed, &mut requires)
        }
    } else {
        needed[cut] = true;
    }
    for (i, changed) in trace.steps.iter().rev() {
        if changed.iter().any(|&v| {
            let d = &state[v];
            needed[v] || d.hull.empty(p)
        }) {
            factors.push(*i);
            for &v in graph.factors[*i].relation.ports() {
                mark(v, needed, &mut requires);
            }
        }
    }
    factors.reverse();
    Witness {
        factors,
        requires,
        cycle: trace.cycle,
    }
}

struct Component {
    factors: Vec<usize>,
    ports: Vec<Id>,
    cyclic: bool,
    reason: Option<Reason>,
}

// The workspace may contain arbitrary values from another component or
// an abandoned branch. Always rebuild this component's complete input
// domain, including the cut even when the component is disconnected.
impl Component {
    fn seed(
        &self,
        cache: &Cache,
        p: &mut Pool,
        state: &mut [Cover],
        fixed: impl Iterator<Item = (Id, Word)>,
    ) {
        state[cache.cut] = cache.initial.clone();
        for &v in &self.ports {
            if v != cache.cut {
                state[v] = cache.initial.wire(p, cache.graph.wires[v].source);
            }
        }
        for (v, n) in fixed {
            state[v] = Cover::interval(p, Span(n, n));
        }
    }
}

// A replay has a checked scope, but no access to the planner's bounds.
// The same witness is reused when checking each cell of a private split.
struct Replay<'a> {
    cache: &'a Cache<'a, 'a>,
    part: &'a Component,
    proof: &'a Witness,
}

impl Replay<'_> {
    fn run(
        &self,
        p: &mut Pool,
        state: &mut [Cover],
        region: Option<(Id, Span, usize)>,
        fuel: &mut usize,
    ) -> Result<(Cover, usize), String> {
        let (graph, _, cut) = self.cache.scope();
        self.part
            .seed(self.cache, p, state, self.proof.requires.iter().copied());
        let mut quota = 0;
        if let Some((wire, span, points)) = region {
            quota = points;
            let range = Cover::interval(p, span);
            state[wire].meet(p, &range);
        }
        let mut deductions = 0;
        let conclusion = 'proof: {
            for &i in &self.proof.factors {
                deductions += 1;
                let r = graph.factors[i].relation;
                if let Relation::Define(Equation {
                    op: Op::Mul,
                    ports: [x, y, _],
                    ..
                }) = r
                {
                    for (k, v) in [(x, y), (y, x)] {
                        let Span(lo, hi) = state[k].hull;
                        // Zero and unit scales already have exact interval images.
                        if quota > 1 && lo == hi && p.less(one(), lo) {
                            state[v].points(p, &mut quota, fuel)?;
                        }
                    }
                }
                for id in step(r, p, state, fuel)? {
                    let d = &state[id];
                    if d.hull.empty(p) {
                        break 'proof d.clone();
                    }
                }
            }
            state[cut].clone()
        };
        if let Some(cycle) = &self.proof.cycle {
            if !cycle.check(graph, &self.part.factors, p, state, fuel)? {
                return Err("invalid difference cycle".into());
            }
            return Ok((Cover::empty(), deductions));
        }
        Ok((conclusion, deductions))
    }

    fn check_split(
        &self,
        p: &mut Pool,
        split: &Split,
        spans: usize,
        state: &mut [Cover],
        fuel: &mut usize,
    ) -> Result<Option<(Vec<Span>, usize)>, String> {
        if split.wire == self.cache.cut || self.part.ports.binary_search(&split.wire).is_err() {
            return Ok(None);
        }
        let replay = |p: &mut Pool, state: &mut [Cover], region, fuel: &mut usize| {
            spend(fuel, self.part.ports.len() + self.proof.requires.len())?;
            self.run(p, state, region, fuel)
        };
        let (_, mut deductions) = replay(p, state, None, fuel)?;
        spend(fuel, split.parts.len())?;
        if !split.covers(p, state[split.wire].hull) {
            return Ok(None);
        }
        let mut images = Vec::new();
        // Reserving this many spans per branch also bounds the
        // union before sorting. Use the hull if a branch is larger.
        let quota = spans / split.parts.len();
        for &piece in &split.parts {
            let (branch, steps) = replay(p, state, Some((split.wire, piece, quota)), fuel)?;
            deductions += steps;
            if !branch.hull.empty(p) {
                if branch.runs.len() <= quota {
                    spend(fuel, branch.runs.len())?;
                    images.extend(branch.runs);
                } else {
                    images.push(branch.hull);
                }
            }
        }
        Ok(Some((ordered_union(p, images, fuel)?, deductions)))
    }
}

// The checker reconstructs the original bounds and validates ordered,
// nonempty, adjacent intervals independently of the proposed split.
struct Split {
    wire: Id,
    parts: Vec<Span>,
}

impl Split {
    fn input(
        graph: &Graph,
        p: &mut Pool,
        cut: Id,
        proof: &[usize],
        checked: &[Cover],
    ) -> Option<(usize, Id)> {
        let mut best = None;
        for &i in proof {
            let Relation::Define(Equation {
                op: Op::Mul,
                ports: [x, y, _],
                ..
            }) = graph.factors[i].relation
            else {
                continue;
            };
            if [x, y]
                .iter()
                .any(|&v| checked[v].hull.0 == checked[v].hull.1)
            {
                continue;
            }
            for wire in [x, y] {
                if wire == cut {
                    continue;
                }
                let Some(width) = checked[wire].hull.width(p) else {
                    continue;
                };
                if best.is_none_or(|(n, _)| width < n) {
                    best = Some((width, wire));
                }
            }
        }
        best
    }

    fn balanced(p: &mut Pool, wire: Id, mut lo: Word, mut width: usize, count: usize) -> Self {
        debug_assert!(count > 0 && count <= width);
        // Divide the remaining length, avoiding width * index overflow.
        let mut parts = Vec::with_capacity(count);
        for remaining in (1..=count).rev() {
            let n = width / remaining;
            let mut hi = lo;
            p.add(&mut hi, Word::small(n - 1));
            parts.push(Span(lo, hi));
            width -= n;
            lo = hi;
            p.add(&mut lo, one());
        }
        Self { wire, parts }
    }

    fn covers(&self, p: &mut Pool, hull: Span) -> bool {
        let mut next = hull.0;
        for &part in &self.parts {
            if part.0 != next || part.empty(p) {
                return false;
            }
            next = part.1;
            p.add(&mut next, one());
        }
        self.parts.last().is_some_and(|span| span.1 == hull.1)
    }
}

struct Analysis {
    summary: Cover,
    checked: Vec<Cover>,
    proposal: Option<(usize, Id, Word, usize, usize)>,
    work: Work,
}

// The plan owns the graph, separator and pool borrow for the cache's
// lifetime. Its initial range and every checked reason use that same pool.
pub(super) struct Cache<'g, 'a> {
    graph: &'g Graph<'a>,
    bits: usize,
    cut: Id,
    initial: Cover,
    groups: Vec<Component>,
    previous: Vec<Option<Word>>,
    // A check under no case pins is valid across every revision.
    // Keep its bound apart from the mutable, case-specific reasons.
    unconditional: Option<(Cover, Work)>,
}

impl<'g, 'a> Cache<'g, 'a> {
    pub(super) fn new(
        graph: &'g Graph<'a>,
        p: &mut Pool,
        bits: usize,
        cut: Id,
        parts: Vec<Vec<usize>>,
    ) -> Self {
        let mut seen = vec![None; graph.wires.len()];
        let groups = parts
            .into_iter()
            .enumerate()
            .map(|(i, factors)| {
                // Each connected group has a cycle precisely when it has
                // at least as many incidences as wire and factor vertices.
                // Count repeated operands but omit shared literals.
                let mut repeated = 0;
                let mut ports: Vec<_> = factors
                    .iter()
                    .flat_map(|&f| graph.factors[f].relation.ports().iter().copied())
                    .filter(|&v| {
                        let fresh = seen[v].replace(i) != Some(i);
                        if !fresh && !matches!(graph.wires[v].source, Source::Constant(_)) {
                            repeated += 1;
                        }
                        fresh
                    })
                    .collect();
                ports.sort_unstable();
                Component {
                    cyclic: repeated >= factors.len(),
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
            initial: Cover::full(p, bits),
            groups,
            previous: Vec::new(),
            unconditional: None,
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

    fn replay<'s>(
        &'s self,
        group: usize,
        proof: &'s Witness,
        pins: &[Option<Word>],
    ) -> Result<Replay<'s>, String> {
        let part = self
            .groups
            .get(group)
            .ok_or("unknown projection component")?;
        if !proof.applies(pins)
            || proof.requires.iter().any(|&(v, _)| {
                v == self.cut
                    || part.ports.binary_search(&v).is_err()
                    || !matches!(self.graph.wires[v].source, Source::Choice)
            })
            || proof
                .factors
                .iter()
                .any(|i| part.factors.binary_search(i).is_err())
        {
            return Err("projection witness outside component scope".into());
        }
        Ok(Replay {
            cache: self,
            part,
            proof,
        })
    }

    fn analyze(
        &mut self,
        p: &mut Pool,
        pins: &[Option<Word>],
        fuel: &mut usize,
        preflight: bool,
    ) -> Result<Analysis, String> {
        let (graph, _, cut) = self.scope();
        let initial = &self.initial;
        let (mut summary, mut work) = if let Some((bound, first)) = &mut self.unconditional {
            spend(fuel, bound.runs.len())?;
            (bound.clone(), std::mem::take(first))
        } else {
            (initial.clone(), Work::default())
        };
        work.irrelevant = pins.iter().flatten().count();
        work.changed = self
            .previous
            .iter()
            .zip(pins)
            .filter(|(a, b)| a != b)
            .count();
        if self.unconditional.is_some() && (work.irrelevant == 0 || summary.hull.empty(p)) {
            pins.clone_into(&mut self.previous);
            return Ok(Analysis {
                summary,
                work,
                checked: Vec::new(),
                proposal: None,
            });
        }
        let mut needed = Vec::new();
        let mut discovery = Derivation {
            state: Vec::new(),
            pending: Vec::new(),
            work: &mut work,
        };
        let mut proposal = None;
        let mut read_pins = std::collections::HashSet::new();
        for group in 0..self.groups.len() {
            let part = &self.groups[group];
            if preflight && summary.hull.empty(p) {
                break;
            }
            if part.factors.is_empty() || (preflight && part.ports.binary_search(&cut).is_err()) {
                continue;
            }
            // Added bindings may make a weak projection more precise.
            // Changed or removed bindings matter only if the proof reads them.
            let reuse = part
                .reason
                .as_ref()
                .is_some_and(|r| r.conclusion != *initial && r.proof.applies(pins))
                && !part
                    .ports
                    .iter()
                    .any(|&id| pins[id].is_some() && self.previous[id].is_none());
            if reuse {
                discovery.work.reuses += 1;
            } else {
                // All-hit revisions allocate no graph-sized scratch arrays.
                needed.resize(graph.wires.len(), false);
                discovery.pending.resize(graph.factors.len(), false);
                discovery.state.resize_with(graph.wires.len(), || Cover {
                    hull: initial.hull,
                    mask: initial.mask,
                    runs: Vec::new(),
                });
                for &v in &part.ports {
                    needed[v] = false;
                }
                let fixed = part.ports.iter().filter_map(|&v| pins[v].map(|n| (v, n)));
                part.seed(self, p, &mut discovery.state, fixed);
                let trace = discovery.derive(
                    graph,
                    p,
                    Some((cut, pins)),
                    &part.factors,
                    part.cyclic,
                    fuel,
                )?;
                spend(fuel, trace.steps.len())?;
                let proof = slice(graph, p, cut, trace, &discovery.state, &mut needed, pins);
                let start = *fuel;
                let (conclusion, steps) =
                    self.replay(group, &proof, pins)?
                        .run(p, &mut discovery.state, None, fuel)?;
                discovery.work.deductions += steps;
                if proof.cycle.is_some() {
                    discovery.work.cycle_steps += start - *fuel;
                }
                if !preflight && !conclusion.hull.empty(p) && proposal.is_none() {
                    spend(fuel, proof.factors.len())?;
                    discovery.work.split_steps += proof.factors.len();
                    if let Some((width, wire)) =
                        Split::input(graph, p, cut, &proof.factors, &discovery.state)
                    {
                        let cost = start - *fuel + part.ports.len() + proof.requires.len();
                        proposal = Some((group, wire, discovery.state[wire].hull.0, width, cost));
                    }
                }
                self.groups[group].reason = Some(Reason {
                    proof,
                    split: None,
                    conclusion,
                });
            }
            let reason = self.groups[group].reason.as_ref().unwrap();
            // Several reasons may depend on the same original pin.
            read_pins.extend(reason.proof.requires.iter().map(|&(v, _)| v));
            discovery.work.split_reuses += usize::from(reason.split.is_some());
            discovery.work.cycles += usize::from(reason.proof.cycle.is_some());
            spend(fuel, summary.runs.len() + reason.conclusion.runs.len())?;
            summary.meet(p, &reason.conclusion);
        }
        discovery.work.irrelevant -= read_pins.len();
        let checked = discovery.state;
        pins.clone_into(&mut self.previous);
        Ok(Analysis {
            checked,
            work,
            proposal,
            summary,
        })
    }

    // Charge either a bounded scan or a bounded product of input
    // ranges. The planner supplies only a cap and a separator.
    // The replay sees the immutable graph and no pins.
    pub(super) fn verify_width(
        &mut self,
        p: &mut Pool,
        limit: usize,
        fuel: &mut usize,
    ) -> Result<bool, String> {
        let pins = vec![None; self.graph.wires.len()];
        let mut result = self.analyze(p, &pins, fuel, true)?;
        if !result.summary.hull.within(p, limit) {
            // Read the writers again from original factor occurrences.
            // Each unpinned component has just been replayed from its own
            // inputs. Private slots keep those bounds across other groups.
            let bound = |v: Id| {
                result
                    .checked
                    .get(v)
                    .filter(|c| !c.runs.is_empty())
                    .map(|c| c.hull)
            };
            let Some(product) = rectangle(
                p,
                self.graph,
                self.cut,
                result.summary.hull,
                bound,
                limit,
                fuel,
            )?
            else {
                return Ok(false);
            };
            product.project(p, &mut result.summary, fuel)?;
        }
        self.unconditional = Some((result.summary, result.work));
        Ok(true)
    }

    pub(super) fn project(
        &mut self,
        p: &mut Pool,
        pins: &[Option<Word>],
        fuel: &mut usize,
    ) -> Result<Projection, String> {
        let Analysis {
            summary,
            mut checked,
            proposal,
            mut work,
        } = self.analyze(p, pins, fuel, false)?;
        let mut candidates = Vec::new();
        let (interval, residues) = if summary.hull.empty(p) {
            (Cardinality::Small(0), Cardinality::Small(0))
        } else if self.unconditional.is_some() && summary.runs.iter().all(|r| r.0 == r.1) {
            // A later meet only removes points. Count the hull and
            // residue stage arithmetically, including gaps wider than usize.
            spend(fuel, summary.runs.len())?;
            candidates.extend(summary.runs.iter().map(|r| r.0));
            summary.hull.counts(p, summary.mask)
        } else {
            let n = summary.hull.width(p).ok_or("separator interval too wide")?;
            spend(fuel, n)?;
            let hits = summary.scan(p, n, |v| candidates.push(v));
            (Cardinality::Small(n), Cardinality::Small(hits))
        };
        // Plan from the input and completed measurements only. Each
        // starting budget therefore pays for a prefix of the same work.
        if let Some((group, wire, lo, width, cost)) = proposal {
            let start = *fuel;
            let part = &self.groups[group];
            let search = part.ports.len() + 2 * part.factors.len();
            let allowance = candidates.len().saturating_mul(search);
            // Prefer fixing the private input exactly when all its values
            // fit the replay estimate. A piece needs two words, so cap
            // their storage at the size of the candidate list.
            let spans = candidates.len() / 2;
            let limit = spans.min((allowance / cost).saturating_sub(1));
            let branches = if width <= limit {
                width
            } else {
                // For grouped intervals reserve the root replay and final
                // candidate scan. Count two passes over pieces (build and
                // coverage), two over images (merge and intersection), and
                // estimate sorting at one comparison per level per image.
                let levels = usize::BITS - limit.saturating_sub(1).leading_zeros();
                let fixed =
                    cost + candidates.len() + part.reason.as_ref().unwrap().conclusion.runs.len();
                limit.min(allowance.saturating_sub(fixed) / (cost + 4 + levels as usize))
            };
            if branches >= 2 {
                spend(fuel, branches)?;
                let split = Split::balanced(p, wire, lo, width, branches);
                let replay = self.replay(group, &part.reason.as_ref().unwrap().proof, pins)?;
                if let Some((images, deductions)) =
                    replay.check_split(p, &split, spans, &mut checked, fuel)?
                {
                    let reason = self.groups[group].reason.as_mut().unwrap();
                    work.deductions += deductions;
                    spend(
                        fuel,
                        images.len() + reason.conclusion.runs.len() + candidates.len(),
                    )?;
                    let refined = intersect(p, &reason.conclusion.runs, &images);
                    if refined != reason.conclusion.runs {
                        reason.split = Some((wire, branches));
                        reason.conclusion.runs = refined;
                        reason.conclusion.reduce(p);
                    }
                    let mut at = 0;
                    candidates.retain(|&n| {
                        while at < images.len() && p.less(images[at].1, n) {
                            at += 1;
                        }
                        at < images.len() && !p.less(n, images[at].0)
                    });
                }
            }
            work.split_steps += start - *fuel;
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

    fn contains(c: &Cover, p: &Pool, n: Word) -> bool {
        let inside = |s: &Span| !p.less(n, s.0) && !p.less(s.1, n);
        inside(&c.hull) && c.mask & (1 << p.residue64(n)) != 0 && c.runs.iter().any(inside)
    }

    #[test]
    fn only_repeated_ports_use_diagonal_residues() {
        let p = &mut Pool::new();
        let input = Cover::full(p, 6);
        let output = Cover::full(p, 12);
        let squares = (0..64).fold(0u64, |mask, r| mask | 1 << (r * r % 64));
        for (op, diagonal) in [
            (Op::Add, 0x5555_5555_5555_5555),
            (Op::Sub, 1),
            (Op::Mul, squares),
        ] {
            for (right, expected) in [(0, diagonal), (1, u64::MAX)] {
                let mut state = [input.clone(), input.clone(), output.clone()];
                let relation = Relation::Define(Equation {
                    op,
                    sort: Sort::Nat,
                    ports: [0, right, 2],
                });
                step(relation, p, &mut state, &mut 6).unwrap();
                assert_eq!(state[2].mask, expected);
            }
        }
    }

    #[test]
    fn reducing_preserves_joint_support_and_is_idempotent() {
        let p = &mut Pool::new();
        let large = p.limb_mask(9);
        for origin in [p.integer("-129"), zero(), large] {
            let xs: Vec<_> = (0..200)
                .map(|n| {
                    let mut x = origin;
                    p.add(&mut x, Word::small(n));
                    x
                })
                .collect();
            for width in [0, 1, 2, 63, 64, 65, 127, 128, 129, 193] {
                for mask in [
                    0,
                    1,
                    1 << 63,
                    0x8000_0000_0000_0003,
                    0xaaaa_aaaa_aaaa_aaaa,
                    u64::MAX,
                ] {
                    let mut c = Cover {
                        hull: Span(xs[3], xs[2 + width]),
                        mask,
                        runs: vec![
                            Span(xs[0], xs[31]),
                            Span(xs[32], xs[65]),
                            Span(xs[68], xs[199]),
                        ],
                    };
                    let expected: Vec<_> =
                        xs.iter().copied().filter(|&x| contains(&c, p, x)).collect();
                    c.reduce(p);
                    assert!(xs
                        .iter()
                        .all(|&x| contains(&c, p, x) == expected.contains(&x)));
                    assert_eq!(
                        c.mask,
                        expected
                            .iter()
                            .fold(0, |bits, &x| bits | (1 << p.residue64(x)))
                    );
                    if expected.is_empty() {
                        assert!(c == Cover::empty());
                    } else {
                        assert!(c.hull.0 == expected[0] && c.hull.1 == *expected.last().unwrap());
                        assert!(c
                            .runs
                            .iter()
                            .all(|s| expected.contains(&s.0) && expected.contains(&s.1)));
                    }
                    let prior = c.clone();
                    c.reduce(p);
                    assert!(c == prior);
                }
            }
        }
    }

    #[test]
    fn empty_intersection_keeps_its_original_pin_reason() {
        let src="%rule r : between 0 2 I -> X=64*I -> X != 0 -> X != 64 -> X != K -> X<S -> S<201 -> p S K\n\
            %query p _ _";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(src).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let [cut, k] = g.boundary[..] else { panic!() };
        let mut p = kernel.pool().clone();
        let mut cache = Cache::new(&g, &mut p, 16, cut, vec![(0..g.factors.len()).collect()]);
        let mut pins = vec![None; g.wires.len()];
        pins[k] = Some(Word::small(128));
        assert!(cache
            .project(&mut p, &pins, &mut 100_000)
            .unwrap()
            .candidates
            .is_empty());
        let reason = cache.groups[0].reason.as_ref().unwrap();
        assert!(reason.proof.requires == [(k, Word::small(128))]);
        pins[k] = Some(Word::small(127));
        assert!(cache.replay(0, &reason.proof, &pins).is_err());
        let restored = cache.project(&mut p, &pins, &mut 100_000).unwrap();
        assert!(restored
            .candidates
            .into_iter()
            .eq((129..=200).map(Word::small)));
    }

    #[test]
    fn scale_preimage_keeps_exact_values_in_either_orientation() {
        let p = &mut Pool::new();
        let mut output = Cover {
            hull: Span(p.integer("-256"), Word::small(273)),
            mask: 0xb301_5097_48df_99ad,
            runs: vec![
                Span(p.integer("-256"), p.integer("-104")),
                Span(p.integer("-73"), Word::small(79)),
                Span(Word::small(135), Word::small(273)),
            ],
        };
        output.reduce(p);
        assert!(output.preimage(p, zero()).is_none());
        for factor in [-65, -64, -3, -1, 1, 2, 3, 8, 63, 64, 65] {
            let k = p.integer(&factor.to_string());
            let input = output.preimage(p, k).unwrap();
            assert!(input.runs.len() <= output.runs.len());
            assert!(input.runs.windows(2).all(|w| p.less(w[0].1, w[1].0)));
            for x in -300..=300 {
                let n = p.integer(&x.to_string());
                let product = p.integer(&(factor * x).to_string());
                assert_eq!(contains(&input, p, n), contains(&output, p, product));
            }
        }
    }

    #[test]
    fn signed_links_move_residue_classes_and_private_holes() {
        // A missing residue repeats every 64. A missing point does not.
        let allowed = |i: usize, n: usize| n % 64 != i + 2 && n != 65 + i;
        for (op, pivot, k) in [
            (Op::Add, 0, 65),
            (Op::Add, 1, 65),
            (Op::Add, 2, 129),
            (Op::Sub, 0, 129),
            (Op::Sub, 1, 65),
            (Op::Sub, 2, 65),
            (Op::Mul, 0, 1),
            (Op::Mul, 1, 1),
        ] {
            let p = &mut Pool::new();
            let a = (pivot + 1) % 3;
            let b = (pivot + 2) % 3;
            let mut state = [0, 1, 2].map(|i| {
                if i == pivot {
                    return Cover::interval(p, Span(Word::small(k), Word::small(k)));
                }
                let mut d = Cover::interval(p, Span(zero(), Word::small(130)));
                d.mask &= !(1u64 << (i + 2));
                d.omit(p, Word::small(65 + i));
                d
            });
            let r = Relation::Define(Equation {
                op,
                sort: Sort::Nat,
                ports: [0, 1, 2],
            });
            step(r, p, &mut state, &mut 10_000).unwrap();
            let mut expected = [[false; 131]; 3];
            for x in 0..=130 {
                for y in 0..=130 {
                    let mut v = [k; 3];
                    v[a] = x;
                    v[b] = y;
                    let [l, t, u] = v;
                    let holds = match op {
                        Op::Add => l + t == u,
                        Op::Sub => l == t + u,
                        Op::Mul => l * t == u,
                    };
                    if allowed(a, x) && allowed(b, y) && holds {
                        expected[a][x] = true;
                        expected[b][y] = true;
                    }
                }
            }
            for i in [a, b] {
                let mut actual = [false; 131];
                let width = state[i].hull.width(p).unwrap();
                state[i].scan(p, width, |v| actual[v.index_value().unwrap()] = true);
                assert_eq!(actual, expected[i]);
            }
        }
    }

    #[test]
    fn a_failed_probe_never_scans_the_boundary() {
        // Even all 512-bit values are possible when one factor is one.
        let text = "%rule f : A*B=S -> U*V=S -> q S\n%query q _";
        let mut k = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut k, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let cut = graph.boundary[0];
        let p = &mut k.pool().clone();
        let mut cache = Cache::new(&graph, p, 512, cut, graph.partition(cut).unwrap());
        assert!(!cache.verify_width(p, 1, &mut 10_000).unwrap());
    }

    #[test]
    fn rank_and_select_after_clipping_holes() {
        let p = &mut Pool::new();
        let values: Vec<_> = (-3..=3).map(|x| p.integer(&x.to_string())).collect();
        let intervals: Vec<_> = (0..7).flat_map(|l| (l..7).map(move |h| (l, h))).collect();
        for &(a, b) in &intervals {
            for &(c, d) in &intervals {
                let cuts = [(a, b), (c, d), (a, b)].map(|(l, h)| (values[l], values[h]));
                let runs =
                    RankedRuns::excluding(p, (values[1], values[5]), cuts.into_iter()).unwrap();
                let mut count = 0;
                for (i, &x) in values.iter().enumerate() {
                    if (1..=5).contains(&i) && !(a..=b).contains(&i) && !(c..=d).contains(&i) {
                        assert_eq!(runs.rank(p, x), Some(count));
                        assert!(runs.select(p, count) == x);
                        count += 1;
                    } else {
                        assert_eq!(runs.rank(p, x), None);
                    }
                }
                assert_eq!(runs.len(), count);
            }
        }
        let big = p.integer(&"9".repeat(90));
        let whole = (zero(), big);
        assert!(RankedRuns::excluding(p, whole, std::iter::empty()).is_none());
        assert_eq!(
            RankedRuns::excluding(p, whole, std::iter::once(whole))
                .unwrap()
                .len(),
            0
        );
    }

    #[test]
    fn omit_original_ranks() {
        let p = &mut Pool::new();
        let lo = p.integer(&format!("1{}", "0".repeat(100)));
        let mut hi = lo;
        p.add(&mut hi, Word::small(usize::MAX - 1));
        let raw = RankedRuns::excluding(p, (lo, hi), std::iter::empty()).unwrap();
        let cuts = [0, 1, usize::MAX - 2];
        let mut short = raw.0.len() + cuts.len();
        assert!(raw.omit(p, &cuts, &mut short).is_none());
        let kept = raw.omit(p, &cuts, &mut 100).unwrap();
        assert_eq!(kept.len(), usize::MAX - 3);
        for (original, rank) in [(2, 0), (usize::MAX - 1, usize::MAX - 4)] {
            let value = raw.select(p, original);
            assert_eq!(kept.rank(p, value), Some(rank));
            assert!(kept.select(p, rank) == value);
        }
        for invalid in [[1, 1], [2, 1], [3, usize::MAX]] {
            assert!(raw.omit(p, &invalid, &mut 100).is_none());
        }
    }

    #[test]
    fn large_coordinates_and_machine_length_ranges() {
        let p = &mut Pool::new();
        let lo = p.integer(&format!("1{}", "0".repeat(120)));
        let mut hi = lo;
        p.add(&mut hi, Word::small(usize::MAX - 1));
        let split = Split::balanced(p, 0, lo, usize::MAX, 3);
        assert!(split.covers(p, Span(lo, hi)));
        p.add(&mut hi, one());
        assert!(Span(lo, hi).width(p).is_none());
        assert!(!split.covers(p, Span(lo, hi)));
    }

    #[test]
    fn discharge_requires_every_branch_of_the_proved_hull() {
        // These five viable inputs cross a residue wrap. Only K appears
        // in the explanation, although H is in the same component.
        let text =
            "%rule r : between 61 65 X -> X < H -> S=X*X+K -> between 0 1 Y -> tile S X K H Y\n\
            %query tile _ _ _ _ _";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let [s, x, k, h, y] = graph.boundary[..] else {
            panic!()
        };
        let foreign = graph.wires[y].incident[0];
        let local = (0..graph.factors.len()).filter(|&i| i != foreign).collect();
        let p = &mut kernel.pool().clone();
        let mut cache = Cache::new(&graph, p, 16, s, vec![local, vec![foreign]]);
        let mut pins = vec![None; graph.wires.len()];
        pins[k] = Some(Word::small(2));
        pins[h] = Some(Word::small(99));
        pins[y] = Some(one());
        let projection = cache.project(p, &pins, &mut 100_000).unwrap();
        let expected = (61..=65)
            .map(|v| Word::small(v * v + 2))
            .collect::<Vec<_>>();
        assert!(projection.candidates == expected);
        let reason = cache.groups[0].reason.take().unwrap();
        let mut proof = reason.proof;
        assert!(proof.requires == [(k, Word::small(2))]);
        let check = |proof: &Witness, p: &mut Pool, split: &Split, fuel: &mut usize| {
            let mut state = vec![Cover::empty(); graph.wires.len()];
            cache.replay(0, proof, &pins)?.check_split(
                p,
                split,
                split.parts.len(),
                &mut state,
                fuel,
            )
        };
        let (wire, count) = reason.split.unwrap();
        assert_eq!(wire, x);
        let all = Split::balanced(p, wire, Word::small(61), expected.len(), count);
        let mut left = 100_000;
        assert!(check(&proof, p, &all, &mut left).unwrap().is_some());
        let mut short = 100_000 - left - 1;
        assert!(check(&proof, p, &all, &mut short).is_err());
        for i in 0..expected.len() {
            let mut missing = Split {
                wire: x,
                parts: all.parts.clone(),
            };
            missing.parts.remove(i);
            assert!(check(&proof, p, &missing, &mut 100_000).unwrap().is_none());
        }
        let mut overlap = Split::balanced(p, x, Word::small(61), 5, 2);
        assert!(check(&proof, p, &overlap, &mut 100_000).unwrap().is_some());
        overlap.parts[1].0 = overlap.parts[0].1;
        assert!(check(&proof, p, &overlap, &mut 100_000).unwrap().is_none());
        // A real factor in the wrong component and a real pin with a
        // different value cannot contribute evidence for this split.
        proof.factors.push(foreign);
        assert!(check(&proof, p, &all, &mut 100_000).is_err());
        proof.factors.pop();
        proof.requires.push((y, one()));
        assert!(check(&proof, p, &all, &mut 100_000).is_err());
        proof.requires.pop();
        proof.requires[0].1 = Word::small(3);
        assert!(check(&proof, p, &all, &mut 100_000).is_err());
        proof.requires[0].1 = Word::small(2);
        // Missing an original bound invalidates an otherwise exact partition.
        proof
            .factors
            .retain(|&i| !matches!(graph.factors[i].relation, Relation::Between(_)));
        assert!(check(&proof, p, &all, &mut 100_000).unwrap().is_none());
    }

    #[test]
    fn replay_needs_only_the_assumptions_read_by_the_reason() {
        let text = "%rule r : between 0 3 I -> I != 1 -> I < H -> S=K+3*I -> tile S K H\n%query tile _ _ _";
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let mut p = kernel.pool().clone();
        let [cut, k, h] = graph.boundary[..] else {
            panic!()
        };
        let mut cache = Cache::new(
            &graph,
            &mut p,
            16,
            cut,
            vec![(0..graph.factors.len()).collect()],
        );
        let mut pins = vec![None; graph.wires.len()];
        pins[k] = Some(Word::small(5));
        pins[h] = Some(Word::small(20));
        let values = cache
            .project(&mut p, &pins, &mut 100_000)
            .unwrap()
            .candidates;
        assert!(values == [5, 11, 14].map(Word::small));
        let reason = cache.groups[0].reason.as_ref().unwrap();
        assert!(reason.proof.requires == [(k, Word::small(5))]);
        pins[h] = None;
        assert!(reason.proof.applies(&pins));
        let mut state = vec![Cover::interval(&mut p, Span(one(), zero())); graph.wires.len()];
        let (checked, _) = cache
            .replay(0, &reason.proof, &pins)
            .unwrap()
            .run(&mut p, &mut state, None, &mut 100_000)
            .unwrap();
        assert!(checked == reason.conclusion);
        pins[k] = Some(Word::small(9));
        assert!(!reason.proof.applies(&pins));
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
                let text = format!("%rule split : between 0 3 I -> I != 1 -> between 0 2 J -> S=13+{stride}*I{op}J -> r S I J\n\
                    %query r _ _ _");
                let mut k = Kernel::new(100_000);
                let mut parser = discovery::parser(&text).unwrap();
                parser.run(&mut k, false).unwrap();
                let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
                let parts = vec![(0..g.factors.len()).collect()];
                let mut p = k.pool().clone();
                let projected = Cache::new(&g, &mut p, 16, g.boundary[0], parts)
                    .project(&mut p, &vec![None; g.wires.len()], &mut 100_000)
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
                let (Cardinality::Small(width), Cardinality::Small(hits)) =
                    (projected.interval, projected.residues)
                else {
                    panic!("small span");
                };
                assert_eq!(width, 3 * stride + 3);
                assert!(hits <= width);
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

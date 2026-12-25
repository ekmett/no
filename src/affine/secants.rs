//! For a fixed factor r-u, observations of (r-u)*(s-v) are affine in v.
//! Bound the common slope using upper and lower endpoints of different
//! observations. A group of n offsets needs no list of all n² pairs.
use super::*;

#[derive(Clone, Copy)]
struct Column {
    offset: Word,
    low: Option<Word>,
    high: Option<Word>,
}

#[derive(Clone, Copy)]
struct Point {
    x: Word,
    y: Word,
}

// Increasing abscissas. True iff the third point is on or above
// the extension of the first segment. Discard temporary wide products.
fn above(p: &mut Pool, a: Point, b: Point, c: Point) -> bool {
    let mark = p.mark();
    let mut dx = b.x;
    let mut dy = b.y;
    let mut x = c.x;
    let mut y = c.y;
    p.sub(&mut dx, a.x);
    p.sub(&mut dy, a.y);
    p.sub(&mut x, a.x);
    p.sub(&mut y, a.y);
    p.mul(&mut dx, y);
    p.mul(&mut dy, x);
    let answer = !p.less(dx, dy);
    p.rewind(mark);
    answer
}

#[derive(Default)]
struct Hull(Vec<Point>);

impl Hull {
    fn push(&mut self, p: &mut Pool, q: Point) {
        while let [.., a, b] = self.0.as_slice() {
            if !above(p, *a, *b, q) {
                break;
            }
            self.0.pop();
        }
        self.0.push(q);
    }

    // The upper hull has decreasing slopes. At a query to its right
    // the extended segments have decreasing heights. The first one
    // below the query starts at a minimum-slope tangent point.
    fn slope(&self, p: &mut Pool, q: Point) -> Option<Word> {
        let mut l = 0;
        let mut r = self.0.len().checked_sub(1)?;
        while l < r {
            let i = l + (r - l) / 2;
            if above(p, self.0[i], self.0[i + 1], q) {
                r = i;
            } else {
                l = i + 1;
            }
        }
        let mut dx = q.x;
        let mut dy = q.y;
        p.sub(&mut dx, self.0[l].x);
        p.sub(&mut dy, self.0[l].y);
        Some(p.divide(dy, dx).unwrap().0)
    }
}

fn compare(p: &Pool, a: Word, b: Word) -> std::cmp::Ordering {
    if a == b {
        std::cmp::Ordering::Equal
    } else if p.less(a, b) {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Greater
    }
}

fn constrain(p: &mut Pool, d: &mut Domain, zero_at: Word, cols: &mut Vec<Column>) {
    if cols.len() < 2
        || !cols.iter().any(|c| c.low.is_some())
        || !cols.iter().any(|c| c.high.is_some())
    {
        return;
    }
    cols.sort_unstable_by(|a, b| compare(p, a.offset, b.offset));
    cols.dedup_by(|a, b| {
        if a.offset != b.offset {
            return false;
        }
        if let Some(lo) = a.low {
            if b.low.is_none_or(|n| p.less(n, lo)) {
                b.low = Some(lo);
            }
        }
        if let Some(hi) = a.high {
            if b.high.is_none_or(|n| p.less(hi, n)) {
                b.high = Some(hi);
            }
        }
        true
    });
    // L(v) ≤ (r-u)*(s-v), (r-u)*(s-w) ≤ H(w) and v<w imply
    // u-r ≤ floor((H(w)-L(v))/(w-v)). Reverse offsets for r-u.
    for reverse in [false, true] {
        let mut hull = Hull::default();
        if reverse {
            cols.reverse();
        }
        for col in cols.iter() {
            let x = if reverse {
                negate(p, col.offset)
            } else {
                col.offset
            };
            if let Some(y) = col.high {
                if let Some(k) = hull.slope(p, Point { x, y }) {
                    let mut n = zero_at;
                    if reverse {
                        p.add(&mut n, k);
                        d.upper(p, n);
                    } else {
                        p.sub(&mut n, k);
                        d.lower(p, n);
                    }
                }
            }
            if let Some(y) = col.low {
                hull.push(p, Point { x, y });
            }
        }
    }
}

type Target = (Id, View);
type Shifted = ((Id, bool), Column);

// If r−σ*t belongs to delta, r belongs to delta+σ*t.
fn absolute(
    p: &mut Pool,
    delta: &Domain,
    reflected: bool,
    target: &Domain,
    limit: usize,
) -> Domain {
    let mut signed = Domain::default();
    signed.intersect_bounds(
        p,
        View {
            reflected,
            offset: zero(),
        },
        target,
    );
    let mut out = Domain::sum(p, delta, &signed);
    out.limit(p, limit);
    out
}

impl Column {
    fn tighten(&mut self, p: &mut Pool, view: View, src: &Domain) -> bool {
        if src.limits() == (None, None) {
            return false;
        }
        let mut d = Domain::default();
        if let Some(lo) = self.low {
            d.lower(p, lo);
        }
        if let Some(hi) = self.high {
            d.upper(p, hi);
        }
        d.intersect_bounds(p, view, src);
        let changed = d.limits() != (self.low, self.high);
        (self.low, self.high) = d.limits();
        changed
    }

    fn signed(mut self, p: &mut Pool, peer: Option<Id>, (id, reflected): (Id, bool)) -> Shifted {
        // At a grounded peer the second factor is 0-v. Negating
        // its offset and interval flips the entire product, letting
        // both target signs use the same group.
        if reflected && peer.is_none() {
            self.offset = negate(p, self.offset);
            (self.low, self.high) = (
                self.high.map(|n| negate(p, n)),
                self.low.map(|n| negate(p, n)),
            );
            ((id, false), self)
        } else {
            ((id, reflected), self)
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Source {
    Output(Target),
    Shift(Target),
}

impl Source {
    fn slot(self) -> Target {
        match self {
            Self::Output(x) | Self::Shift(x) => x,
        }
    }
}

type Group = std::ops::Range<usize>;

#[derive(Clone, Copy)]
struct Batch<'a> {
    root: Id,
    groups: &'a [Group],
    publish: bool,
}

type Anchor = (Id, Option<Id>, Word);
#[derive(Default)]
pub(super) struct Secants {
    rows: Vec<(Anchor, Column, Option<Source>)>,
    differences: Differences,
    shared: std::collections::HashMap<Id, bool>,
    // Only stored differences with live source addresses can learn
    // new endpoints. Initially unbounded links must not change the
    // fan-out decision of the initial pass.
    pending: Vec<((Id, Id, bool), Vec<Target>)>,
    doubles: Vec<(Id, Restrictions)>,
    groups: Vec<Group>,
}

impl Secants {
    pub(super) fn new(differences: Differences) -> Self {
        Self {
            differences,
            ..Self::default()
        }
    }

    pub(super) fn observe(
        &mut self,
        p: &mut Pool,
        [a, b]: [(Option<Id>, Word); 2],
        reflected: bool,
        out: &Domain,
        mut source: Option<Source>,
    ) {
        let (mut low, mut high) = out.limits();
        if low.is_none() && high.is_none() && source.is_none() {
            return;
        }
        if reflected {
            (low, high) = (high.map(|n| negate(p, n)), low.map(|n| negate(p, n)));
            if let Some(Source::Output((_, view)) | Source::Shift((_, view))) = &mut source {
                *view = View::reflection(zero()).compose(p, *view);
            }
        }
        if !self.differences.is_empty() {
            if let Some(Source::Output((r, _))) = source {
                self.shared
                    .entry(r)
                    .and_modify(|more| *more = true)
                    .or_insert(false);
            }
        }
        for ((root, anchor), (peer, offset)) in [(a, b), (b, a)] {
            let Some(root) = root else { continue };
            self.rows
                .push(((root, peer, anchor), Column { offset, low, high }, source));
            if a == b {
                break;
            }
        }
    }

    // The normalized product is view(r). Its exact difference from
    // the signed r is the offset. A bound on r-σ*t also bounds the
    // product minus the corresponding signed t.
    fn relative(
        &self,
        p: &mut Pool,
        key @ (_, peer, _): Anchor,
        (r, view): Target,
        offset: Word,
        out: &mut Vec<Shifted>,
    ) {
        let value = Some(view.offset);
        out.push(
            Column {
                offset,
                low: value,
                high: value,
            }
            .signed(p, peer, (r, view.reflected)),
        );

        self.links(key, r, |t, minus, delta| {
            let mut interval = Domain::default();
            interval.intersect_bounds(p, view, delta);
            let (low, high) = interval.limits();
            out.push(Column { offset, low, high }.signed(p, peer, (t, view.reflected != minus)));
        });
    }

    fn links(&self, (root, peer, _): Anchor, r: Id, mut visit: impl FnMut(Id, bool, &Domain)) {
        // When both sides fan out, keep r as the shared boundary.
        // Otherwise each extra column belongs to one product or one
        // difference. The original constraints stay in the live queue.
        if self.differences.is_empty() {
            return;
        }
        let mut links = self.differences.range((r, 0, false)..=(r, Id::MAX, true));
        let Some(first) = links.next() else { return };
        if self.shared[&r] && links.next().is_some() {
            return;
        }
        for (&(_, t, minus), link) in std::iter::once(first).chain(links) {
            if t == root || Some(t) == peer {
                continue;
            }
            visit(t, minus, &link.fixed);
        }
    }

    pub(super) fn apply(mut self, p: &mut Pool, roots: &mut Domains) -> Result<Option<Self>, ()> {
        self.differences.retain(|&(r, t, flipped), d| {
            if r == t {
                if flipped {
                    self.doubles.push((r, std::mem::take(d)));
                }
                return false;
            }
            // Only a real product output can use r−σ*t as a
            // relative observation. Each sum has up to six orientations.
            if !self.shared.contains_key(&r) {
                return false;
            }
            if !d.sources.is_empty() {
                self.pending
                    .push(((r, t, flipped), std::mem::take(&mut d.sources)));
            }
            d.fixed.limits() != (None, None)
        });
        self.rows
            .sort_unstable_by(|((r, s, u), _, _), ((a, b, v), _, _)| {
                (r, s).cmp(&(a, b)).then_with(|| compare(p, *u, *v))
            });
        let mut cols = vec![];
        let mut shifted = vec![];
        let mut end = 0;
        for group in self.rows.chunk_by(|a, b| a.0 == b.0) {
            let start = end;
            end += group.len();
            if group.len() < 2 {
                continue;
            }
            let (root, _, anchor) = group[0].0;
            cols.clear();
            shifted.clear();
            let mut dynamic = false;
            for &(_, col, source) in group {
                dynamic |= source.is_some();
                if col.low.is_some() || col.high.is_some() {
                    cols.push(col);
                }
                if let Some(Source::Output(target)) = source {
                    self.relative(p, group[0].0, target, col.offset, &mut shifted);
                }
            }
            if dynamic {
                self.groups.push(start..end);
            }
            let d = roots.entry(root).or_default();
            constrain(p, d, anchor, &mut cols);
            constrain_signed(p, d, anchor, &mut cols, &mut shifted);
            if d.empty(p) {
                return Err(());
            }
        }
        Ok((!self.groups.is_empty()).then_some(self))
    }

    // An output can feed another product group as an absolute
    // endpoint. All groups narrowing the same root form one job.
    // Register each distinct supplier once, even with repeated ports.
    fn schedule(&self) -> Vec<Batch<'_>> {
        let root = |g: &Group| {
            let (r, ..) = self.rows[g.start].0;
            r
        };
        let jobs: Vec<_> = self
            .groups
            .chunk_by(|a, b| root(a) == root(b))
            .map(|gs| Batch {
                root: root(&gs[0]),
                groups: gs,
                publish: false,
            })
            .collect();
        if jobs.len() < 2 {
            return jobs;
        }
        let mut readers: std::collections::HashMap<_, Vec<usize>> =
            jobs.iter().map(|j| (j.root, vec![])).collect();
        let mut waiting = vec![0usize; jobs.len()];
        let mut order = Vec::with_capacity(jobs.len());
        for (i, job) in jobs.iter().enumerate() {
            let mut reads = |id| {
                if id == job.root {
                    return;
                }
                if let Some(used) = readers.get_mut(&id) {
                    if used.last() != Some(&i) {
                        used.push(i);
                        waiting[i] += 1;
                    }
                }
            };
            for range in job.groups {
                for &(key, _, source) in &self.rows[range.clone()] {
                    let Some(source) = source else { continue };
                    let (r, _) = source.slot();
                    reads(r);
                    if matches!(source, Source::Output(_)) {
                        self.links(key, r, |t, _, _| reads(t));
                    }
                }
            }
            if waiting[i] == 0 {
                order.push(*job);
            }
        }
        let mut head = 0;
        while head < order.len() {
            let edges = &readers[&order[head].root];
            order[head].publish = !edges.is_empty();
            for &i in edges {
                waiting[i] -= 1;
                if waiting[i] == 0 {
                    order.push(jobs[i]);
                }
            }
            head += 1;
        }
        // Cycles and jobs still waiting on them read the same final
        // acyclic snapshot. No edge can cause a job to run twice.
        order.extend(
            jobs.into_iter()
                .zip(waiting)
                .filter_map(|(job, n)| (n != 0).then_some(job)),
        );
        order
    }

    fn snapshot(
        &mut self,
        p: &mut Pool,
        roots: &Domains,
        limit: usize,
    ) -> Result<(Domains, std::collections::HashSet<Id>), ()> {
        // In a+b=c the two inputs may be images of one root.
        // The existing difference table then records r−(−r)=2r.
        // Read the original boundary even if an additive aggregate
        // eliminated the intermediate r. This temporary overlay
        // supplies endpoints only to the corresponding observations.
        let mut inputs = Domains::new();
        for (r, mut double) in std::mem::take(&mut self.doubles) {
            for (id, view) in double.sources {
                if let Some(source) = roots.get(&id) {
                    double.fixed.intersect_bounds(p, view, source);
                }
            }
            let mut d = Domain::default();
            d.factor(p, &double.fixed, &Domain::point(Word::small(2)))?;
            d.limit(p, limit);
            if let Some(old) = roots.get(&r) {
                d.intersect_bounds(p, View::translation(zero()), old);
            }
            if d.empty(p) {
                return Err(());
            }
            inputs.insert(r, d);
        }
        let mut updated = std::collections::HashSet::new();
        for (key, sources) in std::mem::take(&mut self.pending) {
            let mut bounds = Domain::default();
            for (root, view) in sources {
                if let Some(source) = inputs.get(&root).or_else(|| roots.get(&root)) {
                    bounds.intersect_bounds(p, view, source);
                }
            }
            if bounds.limits() == (None, None) {
                continue;
            }
            let d = &mut self.differences.entry(key).or_default().fixed;
            let old = d.limits();
            d.intersect_bounds(p, View::translation(zero()), &bounds);
            if old != d.limits() {
                updated.insert(key.0);
            }
        }
        Ok((inputs, updated))
    }

    // Consume each group at most once. New supplier bounds feed
    // absolute endpoints. Relative observations share one snapshot.
    pub(super) fn refresh(
        mut self,
        p: &mut Pool,
        roots: &mut Domains,
        limit: usize,
    ) -> Result<Vec<Id>, ()> {
        let (mut inputs, updated) = self.snapshot(p, roots, limit)?;
        let mut result = Domains::new();
        let mut cols = vec![];
        let mut shifted = vec![];
        for job in self.schedule() {
            let root = job.root;
            let mut bound = Domain::default();
            let input = |r| inputs.get(&r).or_else(|| roots.get(&r));
            for range in job.groups {
                let group = &self.rows[range.clone()];
                let (_, _, anchor) = group[0].0;
                let mut live = false;
                let mut relative = false;
                cols.clear();
                shifted.clear();
                for &(key, mut col, source) in group {
                    if let Some(source) = source {
                        let (r, view) = source.slot();
                        if let Some(src) = input(r) {
                            live |= col.tighten(p, view, src);
                        }
                        if matches!(source, Source::Output(_)) {
                            relative |= updated.contains(&r);
                            // A fixed interval on r−σ*t becomes an absolute
                            // bound on r once the supplier t is bounded.
                            if !inputs.is_empty() {
                                self.links(key, r, |t, reflected, delta| {
                                    let Some(d) = inputs.get(&t) else { return };
                                    let interval = absolute(p, delta, reflected, d, limit);
                                    live |= col.tighten(p, view, &interval);
                                });
                            }
                        }
                    }
                    if col.low.is_some() || col.high.is_some() {
                        cols.push(col);
                    }
                }
                if live {
                    constrain(p, &mut bound, anchor, &mut cols);
                }
                if relative {
                    for &(key, col, source) in group {
                        if let Some(Source::Output(target)) = source {
                            self.relative(p, key, target, col.offset, &mut shifted);
                        }
                    }
                    constrain_signed(p, &mut bound, anchor, &mut cols, &mut shifted);
                }
            }
            bound.limit(p, limit);
            if bound.limits() == (None, None) {
                continue;
            }
            if job.publish {
                let local = inputs.entry(root).or_default();
                if let Some(old) = roots.get(&root) {
                    local.intersect_bounds(p, View::translation(zero()), old);
                }
                local.intersect_bounds(p, View::translation(zero()), &bound);
                if local.empty(p) {
                    return Err(());
                }
            }
            result.insert(root, bound);
        }
        let mut changed = Vec::new();
        for (root, bound) in result {
            let d = roots.entry(root).or_default();
            let old = d.limits();
            d.intersect_bounds(p, View::translation(zero()), &bound);
            if d.empty(p) {
                return Err(());
            }
            if old != d.limits() {
                changed.push(root);
            }
        }
        Ok(changed)
    }
}

fn constrain_signed(
    p: &mut Pool,
    d: &mut Domain,
    anchor: Word,
    cols: &mut Vec<Column>,
    shifted: &mut [Shifted],
) {
    shifted.sort_unstable_by_key(|(k, _)| *k);
    for target in shifted.chunk_by(|a, b| a.0 == b.0) {
        if target.len() >= 2 {
            cols.clear();
            cols.extend(target.iter().map(|&(_, c)| c));
            constrain(p, d, anchor, cols);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tangent_bounds_match_all_pairs() {
        let p = &mut Pool::new();
        let endpoints = [
            (None, None),
            (None, Some(-4)),
            (Some(-1), None),
            (Some(5), None),
            (Some(-2), Some(3)),
            (Some(-2), Some(-2)),
            (Some(1), Some(1)),
            (Some(4), Some(6)),
        ];
        let offsets = [-5i32, -2, 1, 6];
        for mut code in 0..endpoints.len().pow(4) {
            let mut cols = vec![];
            let mut lo = None;
            let mut hi = None;
            let mut points = vec![];
            let mut word = |v: i32| p.integer(&v.to_string());
            for x in offsets {
                let (l, h) = endpoints[code % endpoints.len()];
                code /= endpoints.len();
                // Supply lower and upper separately, including duplicates.
                for (low, high) in [(l, None), (None, h), (l, h)] {
                    cols.push(Column {
                        offset: word(x),
                        low: low.map(&mut word),
                        high: high.map(&mut word),
                    });
                }
                points.push((x, l, h));
                for &(y, a, b) in &points {
                    if y == x {
                        continue;
                    }
                    if let (Some(left), Some(right)) = (a, h) {
                        let n = 3 - (right - left).div_euclid(x - y);
                        lo = Some(lo.map_or(n, |m: i32| m.max(n)));
                    }
                    if let (Some(left), Some(right)) = (b, l) {
                        let n = 3 + (left - right).div_euclid(x - y);
                        hi = Some(hi.map_or(n, |m: i32| m.min(n)));
                    }
                }
            }
            let expected = (lo.map(&mut word), hi.map(&mut word));
            cols.reverse();
            let mut d = Domain::default();
            constrain(p, &mut d, Word::small(3), &mut cols);
            assert!(d.limits() == expected, "{points:?}");
        }
    }

    #[test]
    fn both_anchor_directions() {
        // Write x = r-u. With x*(s+5) = 24, x*(s-1) = 0 and
        // (x-2)*(s+5) = 12, subtraction fixes x = 4 and s = 1.
        let p = &mut Pool::new();
        let u = p.integer(&"9".repeat(90));
        let mut shifted = u;
        p.add(&mut shifted, Word::small(2));
        let mut expected = u;
        p.add(&mut expected, Word::small(4));
        let a = (Some(0), u);
        let b = (Some(1), p.integer("-5"));
        let neg = Domain::point(p.integer("-24"));
        for conflict in [false, true] {
            let mut facts = Secants::default();
            facts.observe(p, [b, a], true, &neg, None);
            facts.observe(
                p,
                [(Some(0), shifted), b],
                false,
                &Domain::point(Word::small(12)),
                None,
            );
            let mut low = Domain::default();
            low.lower(p, zero());
            let mut high = Domain::default();
            high.upper(p, zero());
            facts.observe(p, [a, (Some(1), one())], false, &low, None);
            facts.observe(p, [(Some(1), one()), a], false, &high, None);
            // Same numerical offset on another peer gives no bound.
            facts.observe(
                p,
                [a, (Some(2), one())],
                false,
                &Domain::point(Word::small(8)),
                None,
            );
            let mut roots = Domains::new();
            if conflict {
                roots.insert(0, Domain::point(u));
            }
            assert_eq!(facts.apply(p, &mut roots).is_err(), conflict);
            if !conflict {
                assert!(roots[&0].endpoints() == Some((expected, expected)));
                assert!(roots[&1].endpoints() == Some((one(), one())));
                assert!(!roots.contains_key(&2));
            }
        }
    }
}

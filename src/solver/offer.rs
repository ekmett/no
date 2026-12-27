//! Literal proposals for a suspended scalar binding. Only an
//! independently checked concrete continuation can accept the result.
use super::{zero, Domain, Pool, RankedRuns, Word};
use crate::lf::{Id, Kernel, Node};
use crate::lf_parse::{Candidates, Request, ScalarTest};
use crate::number::Digits;
use ScalarTest::*;
mod links;

// The first prefix is stable across retries. Later requests see
// concrete checked assignments and possibly new facts. Retain their
// comparisons, never the literal inventory of an opaque trial.
#[derive(Default)]
pub(crate) struct OfferRun {
    first: Option<Offers>,
    later: Vec<Deferred>,
    pool: Option<Pool>,
    resumed: bool,
}

struct Deferred {
    ty: Id,
    tests: Vec<ScalarTest>,
    inferred: Option<links::Window>,
}

fn width_of(p: &Pool, n: Word) -> usize {
    match p.digits(n) {
        Digits::Pooled(xs) => xs.len().div_ceil(8) + 1,
        _ => 1,
    }
}

// A disequality is a hole, kept separately for ranked selection.
fn impose(domain: &mut Domain, pool: &mut Pool, test: ScalarTest, n: Word) -> bool {
    match test {
        Above(_) => domain.compare(pool, "<", true, n),
        Below(_) => domain.compare(pool, "<", false, n),
        Different(_) => return false,
        Equal(_) => {
            domain.lower(pool, n);
            domain.upper(pool, n);
        }
        LessThan(_) | Apart(_) | Point(..) => unreachable!(),
    }
    true
}

fn copy(
    k: &mut Kernel,
    pool: &mut Pool,
    from: Option<&Pool>,
    width: &mut usize,
    n: Word,
) -> Result<Word, String> {
    *width = (*width).max(width_of(from.unwrap_or_else(|| k.pool()), n));
    k.charge(*width);
    k.check_budget()?;
    Ok(pool.import(from.unwrap_or_else(|| k.pool()), n))
}

// Lift a comparison against a checked earlier assignment as a direct
// bound when the slot is new. On overlap keep the original proposals:
// a named proof may support a value outside the arithmetic projection.
fn prior_bounds(
    k: &mut Kernel,
    rows: &mut [(Id, Vec<ScalarTest>)],
    earlier: Vec<(usize, ScalarTest)>,
) -> Result<(), String> {
    if earlier.is_empty() {
        return Ok(());
    }
    let size = rows
        .iter()
        .fold(rows.len(), |n, (_, xs)| n.saturating_add(xs.len()));
    k.charge(size.saturating_add(earlier.len()));
    k.check_budget()?;
    let mut used = vec![false; rows.len()];
    for (i, (_, tests)) in rows.iter().enumerate() {
        for test in tests {
            match test {
                Point(..) => continue,
                LessThan(j) | Apart(j) => used[*j] = true,
                _ => (),
            }
            used[i] = true;
        }
    }
    if earlier.iter().all(|(i, _)| !used[*i]) {
        for (i, t) in earlier {
            rows[i].1.push(t);
        }
        return Ok(());
    }
    // Combine all reached constraints once to propose a consistent
    // endpoint per affected slot, without narrowing the original graph.
    k.charge(size.saturating_add(earlier.len()));
    k.check_budget()?;
    let mut combined = rows.to_vec();
    let mut active = vec![false; rows.len()];
    for (i, t) in earlier {
        active[i] = true;
        combined[i].1.push(t);
        if !used[i] {
            rows[i].1.push(t);
        }
    }
    let mut pool = Pool::new();
    let hints = links::project(k, &mut pool, &mut combined, &active)?;
    for ((_, tests), hint) in rows.iter_mut().zip(hints) {
        let Some(w) = hint else { continue };
        let Some(n) = w.anchor.or(w.bounds.0).or(w.bounds.1) else {
            continue;
        };
        k.charge(width_of(&pool, n));
        k.check_budget()?;
        let id = k.import_literal(&pool, n);
        let (Node::Num(n) | Node::Integer(n)) = k.node(id) else {
            unreachable!()
        };
        tests.push(Point(n, 1));
    }
    Ok(())
}

impl OfferRun {
    pub(crate) fn prepare(
        k: &mut Kernel,
        source: Candidates<'_>,
        mut limits: Vec<(Id, Vec<ScalarTest>)>,
        earlier: Vec<(usize, ScalarTest)>,
        resumed: bool,
    ) -> Result<Self, String> {
        prior_bounds(k, &mut limits, earlier)?;
        let mut run = Self {
            resumed,
            ..Self::default()
        };
        let linked = limits
            .iter()
            .any(|(_, tests)| tests.iter().any(|t| matches!(t, LessThan(_) | Apart(_))));
        let mut windows = if linked {
            links::project(k, run.pool.get_or_insert_with(Pool::new), &mut limits, &[])?
        } else {
            Vec::new()
        }
        .into_iter();
        let mut slots = limits.into_iter();
        if let Some((ty, tests)) = slots.next() {
            run.first = Offers::prepare(
                k,
                ty,
                source,
                &tests,
                run.pool.as_ref(),
                windows.next().flatten().as_ref(),
                resumed,
            )?;
        }
        for (ty, mut tests) in slots {
            if !linked && !tests.is_empty() {
                let pool = run.pool.get_or_insert_with(Pool::new);
                let mut width = 1;
                for test in &mut tests {
                    let (Above(n) | Below(n) | Equal(n) | Different(n) | Point(n, _)) = test else {
                        unreachable!()
                    };
                    *n = copy(k, pool, None, &mut width, *n)?;
                }
            }
            run.later.push(Deferred {
                ty,
                tests,
                inferred: windows.next().flatten(),
            });
        }
        Ok(run)
    }

    pub(crate) fn at<'a>(
        &'a mut self,
        k: &mut Kernel,
        source: Candidates<'_>,
        request: Request,
        slot: usize,
        local: &'a mut Option<Offers>,
    ) -> Result<Option<&'a mut Offers>, String> {
        if slot == 0 {
            return Ok(self.first.as_mut());
        }
        let Some(d) = self.later.get(slot - 1) else {
            return Ok(None);
        };
        if !matches!(request, Request::Synthesize { ty, .. } if ty == d.ty) {
            return Ok(None);
        }
        *local = Offers::prepare(
            k,
            d.ty,
            source,
            &d.tests,
            self.pool.as_ref(),
            d.inferred.as_ref(),
            self.resumed,
        )?;
        Ok(local.as_mut())
    }
}

// The original window, additional propagated ranks, one shifted
// point and sparse observations from direct facts, in that order. Ranks
// are local to each run, so earlier positions never have to move.
#[derive(Default)]
struct Menu(Vec<RankedRuns>);

impl Menu {
    fn len(&self) -> usize {
        self.0.iter().map(RankedRuns::len).sum()
    }
    fn select(&self, p: &mut Pool, mut i: usize) -> Word {
        for run in &self.0 {
            if i < run.len() {
                return run.select(p, i);
            }
            i -= run.len();
        }
        unreachable!("scalar rank outside menu")
    }
    fn rank(&self, p: &mut Pool, n: Word) -> Option<usize> {
        let mut offset = 0;
        for run in &self.0 {
            if let Some(i) = run.rank(p, n) {
                return Some(offset + i);
            }
            offset += run.len();
        }
        None
    }
    // Return the rank of the first incoming point. The original
    // scalar window is either complete or a single wide-domain
    // endpoint. A projected window lies inside the original domain.
    fn admit(
        &mut self,
        k: &mut Kernel,
        p: &mut Pool,
        width: usize,
        mut incoming: RankedRuns,
    ) -> Result<usize, String> {
        let offset = self.len();
        let work = 3 + offset.max(1).ilog2() as usize + incoming.len().ilog2() as usize;
        k.charge(width.saturating_mul(work));
        k.check_budget()?;
        let point = incoming.select(p, 0);
        let known = self.rank(p, point);
        if incoming.len() == 1 {
            if let Some(rank) = known {
                return Ok(rank);
            }
        } else if offset > 1 {
            // The complete original window already owns this subset.
            return known.ok_or_else(|| "projection outside scalar domain".into());
        } else if offset == 1 {
            if known.is_some() {
                // The earlier singleton is already first.
                self.0[0] = incoming;
                return Ok(0);
            }
            // Only one old endpoint can overlap an expanded window.
            let old = self.select(p, 0);
            if let Some(i) = incoming.rank(p, old) {
                k.charge(incoming.cost().saturating_mul(width - 1));
                k.check_budget()?;
                let mut left = k.available_steps();
                let reduced = incoming.omit(p, &[i], &mut left);
                k.charge(k.available_steps() - left);
                k.check_budget()?;
                incoming = reduced.ok_or("invalid scalar rank")?;
            }
        }
        self.0.push(incoming);
        Ok(known.unwrap_or(offset))
    }
}

pub(crate) struct Offers {
    pool: Pool,
    menu: Menu,
    width: usize,
    pub(crate) preferred: Option<usize>,
}
impl Offers {
    fn prepare(
        k: &mut Kernel,
        ty: Id,
        source: Candidates<'_>,
        limits: &[ScalarTest],
        from: Option<&Pool>,
        inferred: Option<&links::Window>,
        resumed: bool,
    ) -> Result<Option<Self>, String> {
        if limits.is_empty() && inferred.is_none() {
            return Ok(None);
        }
        let prior = crate::synth::query_naturals(k, source)?;
        let mut pool = Pool::new();
        let mut domain = Domain::default();
        match ty {
            crate::lf::NAT => domain.lower(&pool, zero()),
            crate::lf::INT => domain.signed(),
            _ => return Ok(None),
        }
        let mut holes = Vec::new();
        let mut width = 1;
        let mut points = Vec::new();
        let mut best = None;
        let mut support = 0;
        for &bound in limits {
            if let Point(n, count) = bound {
                let point = copy(k, &mut pool, from, &mut width, n)?;
                if count > support {
                    support = count;
                    best = Some(point);
                }
                points.push(point);
                continue;
            }
            let (Above(n) | Below(n) | Equal(n) | Different(n)) = bound else {
                unreachable!()
            };
            let n = copy(k, &mut pool, from, &mut width, n)?;
            if !impose(&mut domain, &mut pool, bound, n) {
                holes.push(n);
            }
        }
        // Preserve different expressions at the same numeric value.
        // Only an actual prior numeral owns the corresponding literal.
        let start = holes.len();
        for &id in prior.iter() {
            if let Node::Num(n) = k.node(id) {
                holes.push(copy(k, &mut pool, None, &mut width, n)?);
            }
        }
        let earlier = start..holes.len();
        // The original scalar window has priority over arithmetic
        // hints. A full window already owns every supported literal.
        // A wider domain may have offered a single endpoint. Preserve
        // it even if a named comparison could violate the new bounds.
        let mut menu = Menu::default();
        if limits.len() > points.len() {
            Self::charge_window(k, holes.len(), width)?;
            domain.exclude(&holes);
            if let Some(initial) = Self::rank(&mut pool, &domain, &holes) {
                menu.0.push(initial);
            }
        }
        // On a resumed trial, try the newly reached interval before
        // aliases of earlier choices. Preserve stronger advice below.
        let first_bound = (resumed && menu.len() != 0).then_some(0);
        let mut preferred = None;
        if let Some(w) = inferred.filter(|w| w.bounds != (None, None) || !w.exclusions.is_empty()) {
            if let Some(n) = w.bounds.0 {
                let n = copy(k, &mut pool, from, &mut width, n)?;
                domain.lower(&pool, n);
            }
            if let Some(n) = w.bounds.1 {
                let n = copy(k, &mut pool, from, &mut width, n)?;
                domain.upper(&pool, n);
            }
            for &n in &w.exclusions {
                holes.push(copy(k, &mut pool, from, &mut width, n)?);
            }
            Self::charge_window(k, holes.len(), width)?;
            domain.retain_bounds();
            domain.exclude(&holes);
            if let Some(values) = Self::rank(&mut pool, &domain, &holes) {
                preferred = Some(menu.admit(k, &mut pool, width, values)?);
            }
        }
        if let Some(anchor) = inferred.and_then(|w| w.anchor) {
            let n = copy(k, &mut pool, from, &mut width, anchor)?;
            k.charge(holes.len().saturating_add(width));
            k.check_budget()?;
            // A prior fact can own the identical literal. Its named
            // producers still have their own separate LF paths.
            if !holes.contains(&n) {
                let single = RankedRuns::excluding(&mut pool, (n, n), std::iter::empty())
                    .ok_or("invalid scalar singleton")?;
                preferred = Some(menu.admit(k, &mut pool, width, single)?);
            }
        }
        if !points.is_empty() {
            // Preserve original ranks and named proofs, even if a
            // comparison can be proved contrary to arithmetic.
            let work = points.len().saturating_mul(
                5 + menu.len().max(1).ilog2() as usize + points.len().ilog2() as usize,
            );
            k.charge(prior.len().saturating_add(work.saturating_mul(width)));
            k.check_budget()?;
            let known: std::collections::HashSet<_> = holes[earlier].iter().copied().collect();
            let mark = pool.mark();
            points.retain(|n| !known.contains(n) && menu.rank(&mut pool, *n).is_none());
            pool.rewind(mark);
            if !points.is_empty() {
                menu.0.push(RankedRuns::points(&pool, points));
            }
            if preferred.is_none() {
                preferred = best.and_then(|n| menu.rank(&mut pool, n));
            }
        }
        Ok((menu.len() != 0).then_some(Self {
            menu,
            pool,
            width,
            preferred: preferred.or(first_bound),
        }))
    }
    fn charge_window(k: &mut Kernel, count: usize, width: usize) -> Result<(), String> {
        k.charge(
            count
                .saturating_mul(count.max(1).ilog2() as usize + 3)
                .saturating_mul(width),
        );
        k.check_budget()
    }
    fn rank(pool: &mut Pool, domain: &Domain, holes: &[Word]) -> Option<RankedRuns> {
        if domain.empty(pool) {
            return None;
        }
        // Follow the ordinary scalar window bound. A wider or unbounded
        // domain only supplies a first witness. Neither closes a census.
        let values = if let Some(values) = domain.ranked_window(pool) {
            values
        } else {
            // Probe at most one more point than the number of holes,
            // starting at the known endpoint. An unconstrained integer
            // with only exclusions can start at zero.
            let span = Word::small(holes.len());
            let (lo, hi) = domain.limits();
            let backwards = lo.is_none() && hi.is_some();
            let range = if let (None, Some(end)) = (lo, hi) {
                let mut start = end;
                pool.sub(&mut start, span);
                (start, end)
            } else {
                let start = lo.unwrap_or_else(zero);
                let mut end = start;
                pool.add(&mut end, span);
                if let Some(h) = hi.filter(|&h| pool.less(h, end)) {
                    end = h;
                }
                (start, end)
            };
            let window = RankedRuns::excluding(pool, range, holes.iter().copied().map(|x| (x, x)))?;
            if window.len() == 0 {
                return None;
            }
            let first = window.select(pool, if backwards { window.len() - 1 } else { 0 });
            RankedRuns::excluding(pool, (first, first), std::iter::empty())?
        };
        (values.len() != 0).then_some(values)
    }
    pub(crate) fn len(&self) -> usize {
        self.menu.len()
    }
    pub(crate) fn charge_labels(&self, k: &mut Kernel) -> Result<(), String> {
        k.charge(
            self.len()
                .saturating_mul(self.width.saturating_mul(self.width)),
        );
        k.check_budget()
    }
    pub(crate) fn label(&mut self, i: usize) -> String {
        let start = self.pool.mark();
        let word = self.menu.select(&mut self.pool, i);
        let text = self.pool.show(word);
        self.pool.rewind(start);
        text
    }
    pub(crate) fn select(&mut self, k: &mut Kernel, i: usize) -> Result<crate::lf::Id, String> {
        k.charge(self.width.saturating_mul(self.width));
        k.check_budget()?;
        let start = self.pool.mark();
        let word = self.menu.select(&mut self.pool, i);
        let id = k.import_literal(&self.pool, word);
        self.pool.rewind(start);
        Ok(id)
    }
}

impl Offers {
    pub(crate) fn literal_spans(
        &mut self,
        k: &mut Kernel,
        p: &mut Pool,
        cuts: &mut Vec<(Word, Word)>,
        negative: bool,
        width: &mut usize,
    ) -> Result<(), String> {
        *width = (*width).max(self.width + 1);
        for run in &self.menu.0 {
            k.charge(run.cost().saturating_mul(*width));
            k.check_budget()?;
            let mark = self.pool.mark();
            let mut i = 0;
            while let Some((lo, hi)) = run.span(&mut self.pool, i, false) {
                i += 1;
                if negative {
                    if !self.pool.negative(lo) {
                        continue;
                    }
                    let mut upper = zero();
                    let a = p.import(&self.pool, lo);
                    p.sub(&mut upper, a);
                    let mut lower = zero();
                    if self.pool.negative(hi) {
                        let b = p.import(&self.pool, hi);
                        p.sub(&mut lower, b);
                    } else {
                        lower = crate::number::one();
                    }
                    cuts.push((lower, upper));
                } else if !self.pool.negative(hi) {
                    let lower = if self.pool.negative(lo) {
                        zero()
                    } else {
                        p.import(&self.pool, lo)
                    };
                    cuts.push((lower, p.import(&self.pool, hi)));
                }
            }
            self.pool.rewind(mark);
        }
        Ok(())
    }
}

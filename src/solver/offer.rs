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
        LessThan(_) | Apart(_) => unreachable!(),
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

impl OfferRun {
    pub(crate) fn prepare(
        k: &mut Kernel,
        source: Candidates<'_>,
        mut limits: Vec<(Id, Vec<ScalarTest>)>,
    ) -> Result<Self, String> {
        let mut run = Self::default();
        let linked = limits
            .iter()
            .any(|(_, tests)| tests.iter().any(|t| matches!(t, LessThan(_) | Apart(_))));
        let mut windows = if linked {
            links::project(k, run.pool.get_or_insert_with(Pool::new), &mut limits)?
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
            )?;
        }
        for (ty, mut tests) in slots {
            if !linked && !tests.is_empty() {
                let pool = run.pool.get_or_insert_with(Pool::new);
                let mut width = 1;
                for test in &mut tests {
                    let (Above(n) | Below(n) | Equal(n) | Different(n)) = test else {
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
        )?;
        Ok(local.as_mut())
    }
}

pub(crate) struct Offers {
    pool: Pool,
    values: RankedRuns,
    first: Option<Word>,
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
        for &bound in limits {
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
        for &id in prior.iter() {
            if let Node::Num(n) = k.node(id) {
                holes.push(copy(k, &mut pool, None, &mut width, n)?);
            }
        }
        // The original scalar window has priority over arithmetic
        // hints. A full window already owns every supported literal.
        // A wider domain may have offered a single endpoint. Preserve
        // it even if a named comparison could violate the new bounds.
        let mut original = None;
        if !limits.is_empty() {
            Self::charge_window(k, holes.len(), width)?;
            domain.exclude(&holes);
            original = Self::rank(&mut pool, &domain, &holes);
        }
        let mut first = None;
        let mut preferred = None;
        if let Some(w) = inferred {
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
            if let Some(mut values) = Self::rank(&mut pool, &domain, &holes) {
                // Only a wide or unbounded original interval can gain
                // new values. Its old endpoint retains first position.
                k.charge(width.saturating_mul(3 + values.len().ilog2() as usize));
                k.check_budget()?;
                let hint = values.select(&mut pool, 0);
                if let Some(old) = original.as_ref().filter(|v| v.len() > 1) {
                    preferred = old.rank(&mut pool, hint);
                } else {
                    if let Some(old) = original {
                        let n = old.select(&mut pool, 0);
                        if n != hint {
                            if let Some(rank) = values.rank(&mut pool, n) {
                                let mut left = k.available_steps();
                                let reduced = values.omit(&mut pool, &[rank], &mut left);
                                k.charge(k.available_steps() - left);
                                k.check_budget()?;
                                values = reduced.ok_or("invalid scalar rank")?;
                            }
                            first = Some(n);
                        }
                    }
                    preferred = Some(usize::from(first.is_some()));
                    original = Some(values);
                }
            }
        }
        Ok(original.map(|values| Self {
            values,
            first,
            pool,
            width,
            preferred,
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
    fn word(&mut self, i: usize) -> Word {
        if let Some(n) = self.first {
            if i == 0 {
                return n;
            }
            return self.values.select(&mut self.pool, i - 1);
        }
        self.values.select(&mut self.pool, i)
    }
    pub(crate) fn len(&self) -> usize {
        self.values.len() + usize::from(self.first.is_some())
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
        let word = self.word(i);
        let text = self.pool.show(word);
        self.pool.rewind(start);
        text
    }
    pub(crate) fn select(&mut self, k: &mut Kernel, i: usize) -> Result<crate::lf::Id, String> {
        k.charge(self.width.saturating_mul(self.width));
        k.check_budget()?;
        let start = self.pool.mark();
        let word = self.word(i);
        let id = k.import_literal(&self.pool, word);
        self.pool.rewind(start);
        Ok(id)
    }
}

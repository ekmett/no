//! Literal proposals for a suspended scalar binding. Only an
//! independently checked concrete continuation can accept the result.
use super::{zero, Domain, Pool, RankedRuns, Word};
use crate::lf::{Id, Kernel, Node};
use crate::lf_parse::{Candidates, Request, ScalarTest};
use crate::number::Digits;
use ScalarTest::*;

// The first prefix is stable across retries. Later requests see
// concrete checked assignments and possibly new facts. Retain their
// comparisons, never the literal inventory of an opaque trial.
#[derive(Default)]
pub(crate) struct OfferRun {
    first: Option<Offers>,
    later: Vec<Option<Deferred>>,
}

struct Deferred {
    ty: Id,
    pool: Pool,
    tests: Vec<ScalarTest>,
}

fn copy(
    k: &mut Kernel,
    pool: &mut Pool,
    from: Option<&Pool>,
    width: &mut usize,
    n: Word,
) -> Result<Word, String> {
    if let Digits::Pooled(xs) = from.unwrap_or_else(|| k.pool()).digits(n) {
        *width = (*width).max(xs.len().div_ceil(8) + 1);
    }
    k.charge(*width);
    k.check_budget()?;
    Ok(pool.import(from.unwrap_or_else(|| k.pool()), n))
}

impl OfferRun {
    pub(crate) fn prepare(
        k: &mut Kernel,
        source: Candidates<'_>,
        limits: Vec<(Id, Vec<ScalarTest>)>,
    ) -> Result<Self, String> {
        let mut slots = limits.into_iter();
        let mut run = Self::default();
        if let Some((ty, tests)) = slots.next() {
            run.first = Offers::prepare(k, ty, source, &tests, None)?;
        }
        for (ty, mut tests) in slots {
            if tests.is_empty() {
                run.later.push(None);
                continue;
            }
            let mut pool = Pool::new();
            let mut width = 1;
            for test in &mut tests {
                let (Above(n) | Below(n) | Equal(n) | Different(n)) = test;
                *n = copy(k, &mut pool, None, &mut width, *n)?;
            }
            run.later.push(Some(Deferred { ty, pool, tests }));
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
        let Some(Some(d)) = self.later.get(slot - 1) else {
            return Ok(None);
        };
        if !matches!(request, Request::Synthesize { ty, .. } if ty == d.ty) {
            return Ok(None);
        }
        *local = Offers::prepare(k, d.ty, source, &d.tests, Some(&d.pool))?;
        Ok(local.as_mut())
    }
}

pub(crate) struct Offers {
    pool: Pool,
    values: RankedRuns,
    width: usize,
}
impl Offers {
    fn prepare(
        k: &mut Kernel,
        ty: Id,
        source: Candidates<'_>,
        limits: &[ScalarTest],
        from: Option<&Pool>,
    ) -> Result<Option<Self>, String> {
        if limits.is_empty() {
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
            let n = match bound {
                Above(n) | Below(n) | Equal(n) | Different(n) => {
                    copy(k, &mut pool, from, &mut width, n)?
                }
            };
            match bound {
                Above(_) => domain.compare(&mut pool, "<", true, n),
                Below(_) => domain.compare(&mut pool, "<", false, n),
                Different(_) => holes.push(n),
                Equal(_) => {
                    domain.lower(&pool, n);
                    domain.upper(&pool, n);
                }
            }
        }
        // Preserve different expressions at the same numeric value.
        // Only an actual prior numeral owns the corresponding literal.
        for &id in prior.iter() {
            if let Node::Num(n) = k.node(id) {
                holes.push(copy(k, &mut pool, None, &mut width, n)?);
            }
        }
        k.charge(
            holes
                .len()
                .saturating_mul(holes.len().max(1).ilog2() as usize + 3)
                .saturating_mul(width),
        );
        k.check_budget()?;
        domain.exclude(&holes);
        if domain.empty(&pool) {
            return Ok(None);
        }
        // Follow the ordinary scalar window bound. A wider or unbounded
        // domain only supplies a first witness. Neither closes a census.
        let values = if let Some(values) = domain.ranked_window(&mut pool) {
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
            let Some(window) =
                RankedRuns::excluding(&mut pool, range, holes.into_iter().map(|x| (x, x)))
            else {
                return Ok(None);
            };
            if window.len() == 0 {
                return Ok(None);
            }
            let first = window.select(&mut pool, if backwards { window.len() - 1 } else { 0 });
            let Some(single) = RankedRuns::excluding(&mut pool, (first, first), std::iter::empty())
            else {
                return Ok(None);
            };
            single
        };
        Ok((values.len() != 0).then_some(Self {
            pool,
            values,
            width,
        }))
    }
    pub(crate) fn len(&self) -> usize {
        self.values.len()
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
        let word = self.values.select(&mut self.pool, i);
        let text = self.pool.show(word);
        self.pool.rewind(start);
        text
    }
    pub(crate) fn select(&mut self, k: &mut Kernel, i: usize) -> Result<crate::lf::Id, String> {
        k.charge(self.width.saturating_mul(self.width));
        k.check_budget()?;
        let start = self.pool.mark();
        let word = self.values.select(&mut self.pool, i);
        let id = k.import_literal(&self.pool, word);
        self.pool.rewind(start);
        Ok(id)
    }
}

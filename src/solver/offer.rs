//! Literal proposals for a suspended natural binding. Only an
//! independently checked concrete continuation can accept the result.
use super::{zero, Domain, Pool, RankedRuns, Word};
use crate::lf::{Kernel, Node};
use crate::lf_parse::{Candidates, NaturalTest};
use crate::number::Digits;
pub(crate) struct Offers {
    pool: Pool,
    values: RankedRuns,
    width: usize,
}
impl Offers {
    pub(crate) fn prepare(
        k: &mut Kernel,
        source: Candidates<'_>,
        limits: Vec<NaturalTest>,
    ) -> Result<Option<Self>, String> {
        use NaturalTest::*;
        let prior = crate::synth::query_naturals(k, source)?;
        let mut pool = Pool::new();
        let mut domain = Domain::default();
        domain.lower(&pool, zero());
        let mut holes = Vec::new();
        let mut width = 1;
        let mut copy = |k: &mut Kernel, pool: &mut Pool, n: Word| -> Result<Word, String> {
            if let Digits::Pooled(xs) = k.pool().digits(n) {
                width = width.max(xs.len().div_ceil(8) + 1);
            }
            k.charge(width);
            k.check_budget()?;
            Ok(pool.import(k.pool(), n))
        };
        for bound in limits {
            let n = match bound {
                Above(n) | Below(n) | Equal(n) | Different(n) => copy(k, &mut pool, n)?,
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
                holes.push(copy(k, &mut pool, n)?);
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
            // With n excluded points, the first n+1 consecutive values
            // contain a survivor unless the interval ends sooner.
            let (Some(lo), hi) = domain.limits() else {
                return Ok(None);
            };
            let mut end = lo;
            pool.add(&mut end, Word::small(holes.len()));
            if let Some(h) = hi {
                if pool.less(h, end) {
                    end = h;
                }
            }
            let Some(first) = RankedRuns::first_excluding(
                &mut pool,
                (lo, end),
                holes.into_iter().map(|x| (x, x)),
            ) else {
                return Ok(None);
            };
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
        let id = k.import_natural(&self.pool, word);
        self.pool.rewind(start);
        Ok(id)
    }
}

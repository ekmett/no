//! An address is a finite prefix of a number in [0,1). Decode a choice
//! only if the entire dyadic prefix lies inside a single child. Uniform
//! paths can use exact rationals. Weighted paths use a 32-bit range coder.
use crate::frontend::{Program, Query};
use crate::number::{one, zero, Pool, Word};
use crate::solver;
use std::collections::HashMap;
mod answers;
pub(crate) use answers::Mixed;
mod queries;
#[cfg(all(test, feature = "bench"))]
mod range_law;
#[cfg(test)]
pub(crate) use answers::remove_rank;
#[path = "frontier.rs"]
mod frontier;
use frontier::Frontier;

pub struct Walk {
    pub mode: Mode,
    pub finite: bool,
    pub weights: HashMap<String, u32>,
    pub seed: u64,
    pub adaptive: bool,
    pub mutate: bool,
    pub log: bool,
    pub cold: bool,
}
impl Walk {
    pub fn ordinary() -> Self {
        Self {
            mode: Mode::Ordinary,
            finite: true,
            weights: HashMap::new(),
            seed: 0,
            adaptive: false,
            mutate: false,
            log: false,
            cold: false,
        }
    }
}
pub enum Mode {
    Ordinary,
    Draw,
    Answers,
    Luby(usize),
    Address(String),
    Tree(usize),
}

// SplitMix64 supplies reproducible search bits. No cryptographic use.
struct Draw(u64);
impl Draw {
    fn fraction(&mut self) -> f64 {
        (self.word() >> 11) as f64 / 9007199254740992.0
    }
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        x ^ (x >> 31)
    }
}

// Fair draws in execution order. The address used for replay and the
// randomness used to sample the live complement are different objects.
struct Tape {
    bits: Vec<bool>,
    used: usize,
    word: u64,
    left: u32,
}
impl Tape {
    fn new() -> Self {
        Self {
            bits: Vec::new(),
            used: 0,
            word: 0,
            left: 0,
        }
    }
    fn bit(&mut self, rng: &mut Draw) -> bool {
        if self.used == self.bits.len() {
            if self.left == 0 {
                self.word = rng.word();
                self.left = 64;
            }
            self.left -= 1;
            self.bits.push((self.word >> self.left) & 1 == 1);
        }
        let bit = self.bits[self.used];
        self.used += 1;
        bit
    }
    fn below(&mut self, n: usize, rng: &mut Draw) -> usize {
        if n == 1 {
            return 0;
        }
        let width = usize::BITS - (n - 1).leading_zeros();
        loop {
            let mut v = 0;
            for _ in 0..width {
                v = 2 * v + usize::from(self.bit(rng));
            }
            if v < n {
                return v;
            }
        }
    }
    fn restart(&mut self, rng: &mut Draw) -> Option<usize> {
        let n = std::mem::take(&mut self.used);
        self.left = 0;
        if n == 0 {
            return None;
        }
        let mut coin = Tape::new();
        let i = coin.below(n, rng);
        self.bits[i] = coin.bit(rng);
        Some(i)
    }
}

// The bounded membership experiment needs fresh fair indices, with no
// address transcript retained beyond the current rejection sample.
#[cfg(test)]
pub(crate) fn indices(seed: u64) -> impl FnMut(usize) -> usize {
    let mut rng = Draw(seed);
    move |n| Tape::new().below(n, &mut rng)
}

// The initial slice can grow at each decision up to this ceiling.
// Later rounds can exceed it. Neither depends on the total allowance.
pub(crate) const FIRST: usize = 256;
pub(crate) const CEILING: usize = 65_536;

// Charge an ordinary path in units no smaller than its deterministic
// prefix. The first fork earns a doubling, and the same finite number of
// doublings is available on cheap and expensive entries.
pub(crate) fn allowance(prefix: usize) -> (usize, usize) {
    let unit = FIRST.max(prefix);
    (unit.saturating_mul(2), unit.saturating_mul(CEILING / FIRST))
}

pub(crate) struct PathPrefix {
    choices: Box<[(usize, usize)]>,
    prelude: usize,
    effort: usize,
    height: usize,
    incomplete: bool,
    uncovered: bool,
}
impl PathPrefix {
    pub(crate) fn len(&self) -> usize {
        self.choices.len()
    }
}

pub struct Decoder {
    prefix: Vec<(usize, usize)>,
    recording: bool,
    range: Option<crate::range::Range>,
    weights: HashMap<String, u32>,
    random: Option<(Tape, Draw)>,
    limit: usize,
    too_wide: bool,

    bits: Vec<u8>,
    used: usize,
    left: Word,
    scale: Word,
    // The residual dyadic window is [lo/den, (lo+scale)/den).
    lo: Word,
    den: Word,

    pub pending: usize,
    pub(crate) progressive: bool,
    height: usize,
    pub(crate) deferred: bool,
    literals: usize,
    literal_pause: bool,
    literal_cap: usize,
    ordinary: bool,
    pub(crate) census: bool,
    preferred: Option<usize>,
    advised: Option<usize>,
    hint_depth: usize,
    blocked: Option<crate::range::Range>,
    revised: bool,
    follow: Option<usize>,
    pub(crate) combined: bool,
    // Coverage is independent of a successful answer. In particular a
    // checked proposition can itself be named no_answer or unresolved.
    pub(crate) answered: bool,
    pub(crate) incomplete: bool,
    // An uncovered sibling affects exhaustive reports even when this
    // particular address has a decisive success or failure.
    pub(crate) uncovered: bool,
    pub(crate) rejected: Option<String>,
    // Global steps outside this probe's current watchdog slice stay
    // available to subsequent draws. A direct address has no watchdog.
    quantum: usize,
    ceiling: usize,
    start: usize,
    reserve: usize,
    origin: Option<usize>,
    #[cfg(all(test, feature = "bench"))]
    requests: Option<Vec<range_law::Request>>,
}

impl Decoder {
    fn new(prefix: &str, walk: &Walk) -> Result<Self, String> {
        if !prefix.bytes().all(|b| matches!(b, b'0' | b'1')) {
            return Err("expected a binary prefix".to_string());
        }
        Ok(Self {
            prefix: Vec::new(),
            recording: false,
            range: (walk.finite || !matches!(walk.mode, Mode::Address(_)))
                .then(crate::range::Range::new),
            limit: if let Mode::Tree(n) = walk.mode {
                n
            } else {
                usize::MAX
            },
            weights: walk.weights.clone(),
            random: None,
            too_wide: false,

            bits: prefix.as_bytes().to_vec(),
            used: 0,
            left: zero(),
            scale: one(),
            lo: zero(),
            den: one(),

            pending: 0,
            progressive: false,
            height: crate::lf::MAX_CHECK_DEPTH,
            deferred: false,
            literals: usize::MAX,
            literal_pause: false,
            literal_cap: usize::MAX,
            ordinary: matches!(walk.mode, Mode::Ordinary),
            census: matches!(walk.mode, Mode::Answers),
            preferred: None,
            advised: None,
            hint_depth: 0,
            blocked: None,
            revised: false,
            follow: None,
            answered: false,
            incomplete: false,
            uncovered: false,
            rejected: None,
            combined: false,
            quantum: usize::MAX,
            ceiling: if matches!(walk.mode, Mode::Ordinary) {
                usize::MAX
            } else {
                CEILING
            },
            start: 0,
            reserve: 0,
            origin: None,
            #[cfg(all(test, feature = "bench"))]
            requests: range_law::requests(),
        })
    }

    // A bounded log is enough to qualify a reusable prefix. Longer
    // paths remain ordinary cold probes, with all choices intact.
    fn record(&mut self, n: usize, i: usize) {
        if self.recording {
            if self.prefix.len() < crate::lf::MAX_CHECK_DEPTH {
                self.prefix.push((n, i));
            } else {
                self.recording = false;
            }
        }
    }

    pub(crate) fn begin_prefix(&mut self) {
        self.recording = true;
    }

    pub(crate) fn path_prefix(
        &mut self,
        k: &crate::lf::Kernel,
        previous: &mut Option<Vec<(usize, usize)>>,
    ) -> Option<PathPrefix> {
        if !std::mem::take(&mut self.recording)
            || self.pending != 0
            || self.deferred
            || self.rejected.is_some()
        {
            return None;
        }
        // Alternate the same two bounded buffers through misses. Once
        // the semantic prefix repeats, move it into the checkpoint.
        if previous.as_ref() != Some(&self.prefix) {
            std::mem::swap(&mut self.prefix, previous.get_or_insert_with(Vec::new));
            return None;
        }
        let choices = previous.take()?.into_boxed_slice();
        let effort = match self.origin {
            Some(start) => start.checked_sub(k.available_steps())?,
            None => 0,
        };
        let prelude = self
            .start
            .checked_sub(k.remaining_steps())?
            .checked_sub(effort)?;
        Some(PathPrefix {
            choices,
            prelude,
            effort,
            height: self.height,
            incomplete: self.incomplete,
            uncovered: self.uncovered,
        })
    }

    // Reconstruct the *current* cylinder. Cached preferences are never
    // used to resolve a fresh decision.
    pub(crate) fn seek(
        &mut self,
        prefix: &PathPrefix,
        k: &mut crate::lf::Kernel,
        charge: usize,
    ) -> bool {
        if !self.ordinary
            || self.used != 0
            || self.origin.is_some()
            || (self.progressive && self.height < prefix.height)
        {
            return false;
        }
        let mut range = crate::range::Range::new();
        let mut bits = self.bits.iter();
        // A range selection takes at most 32 input bits and each
        // boundary search needs at most 30 comparisons. Charge the
        // decisions inspected even on a miss. No stale choice can
        // move the real decoder until the entire replay succeeds.
        if k.available_steps() <= prefix.len() {
            return false;
        }
        for (step, &(n, i)) in prefix.choices.iter().enumerate() {
            if range.select(n, &[], || bits.next().map(|&b| b == b'1')) != Some(i) {
                k.charge(step + 1);
                return false;
            }
        }
        let used = self.bits.len() - bits.len();
        // Charge actual work against the shared balance. The active
        // watchdog also sees the cost of the original prefix, including
        // the allowance earned before its first split.
        k.charge(charge);
        if !prefix.choices.is_empty() {
            let (first, ceiling) = allowance(prefix.prelude);
            self.quantum = self.quantum.max(first.min(self.ceiling));
            self.ceiling = self.ceiling.min(ceiling);
            for _ in 1..prefix.choices.len() {
                self.advance();
            }
            let mut left = k.remaining_steps();
            self.resume(&mut left, prefix.effort);
            self.restore_slice(k);
        } else {
            self.start = k.remaining_steps().saturating_add(prefix.prelude);
        }
        self.used = used;
        self.range = Some(range);
        self.incomplete = prefix.incomplete;
        self.uncovered = prefix.uncovered;
        true
    }

    // Reward actual decisions, regardless of how many bits encode
    // them. A branch can never earn an unlimited slice by branching.
    pub(crate) fn advance(&mut self) {
        if self.quantum < self.ceiling {
            self.quantum = self.quantum.saturating_mul(2).min(self.ceiling);
        }
    }

    // Cost since the first choice includes the work a checkpoint
    // skipped. Only executed steps come out of the global balance.
    pub(crate) fn resume(&mut self, left: &mut usize, cost: usize) {
        *left += self.reserve;
        self.reserve = left.saturating_sub(self.quantum.saturating_sub(cost));
        *left -= self.reserve;
        self.origin = Some(cost + *left);
    }

    pub(crate) fn checkpoint(&mut self, left: &mut usize) -> usize {
        if self.combined && !self.ordinary {
            return 0;
        }
        let cost = if let Some(start) = self.origin {
            self.advance();
            start - *left
        } else {
            if self.ordinary {
                let prefix = self.start - *left;
                let (first, ceiling) = allowance(prefix);
                self.quantum = self.quantum.max(first.min(self.ceiling));
                self.ceiling = self.ceiling.min(ceiling);
            }
            // Until the first split no other interval can make progress.
            0
        };
        self.resume(left, cost);
        cost
    }

    // No competing path exists before a real decision. LF code keeps
    // the total balance, whereas the scalar solver sees the current slice.
    pub(crate) fn split(&mut self, k: &mut crate::lf::Kernel, n: usize) {
        self.split_at(k, k.remaining_steps(), n)
    }

    pub(crate) fn split_at(&mut self, k: &mut crate::lf::Kernel, total: usize, n: usize) {
        if self.ordinary && n > 1 && total > self.reserve {
            let mut left = total - self.reserve;
            self.checkpoint(&mut left);
            k.reserve_steps(self.reserve);
        }
    }

    // A completed search path gets an independently bounded verifier
    // pass. If it fails, debit that work from the entire walk before
    // trying a sibling. The probe watchdog no longer owns a slice.
    pub(crate) fn charge_rejection(&mut self, left: &mut usize, spent: usize) {
        if !self.ordinary {
            *left += self.reserve;
        }
        self.reserve = 0;
        *left = left.saturating_sub(spent);
    }

    pub(crate) fn reject(&mut self, reason: String, left: &mut usize, cost: usize) {
        self.charge_rejection(left, cost);
        self.rejected = Some(reason);
    }

    pub(crate) fn available(&self, total: usize) -> usize {
        if self.ordinary {
            total - self.reserve
        } else {
            total
        }
    }

    pub(crate) fn total(&self, left: usize) -> usize {
        if self.ordinary {
            left + self.reserve
        } else {
            left
        }
    }

    pub(crate) fn restore_slice(&self, k: &mut crate::lf::Kernel) {
        if self.ordinary {
            k.reserve_steps(self.reserve);
        }
    }

    pub(crate) fn lf_uniform(
        &mut self,
        k: &mut crate::lf::Kernel,
        n: usize,
        p: &mut Pool,
    ) -> Option<usize> {
        self.split(k, n);
        self.uniform(n, p)
    }

    // A hint for the next choice can only influence the unprovided
    // suffix of an ordinary walk. Addresses and draws ignore hints.
    pub(crate) fn prefer(&mut self, index: usize) {
        self.preferred = Some(index);
    }

    // This is a scheduling yield, never a rejection. No fork means
    // there is no sibling to service and restarting would waste work.
    pub(crate) fn defer(&mut self, remaining: usize) -> bool {
        if self.progressive
            && self.origin.is_some()
            && crate::lf::MAX_CHECK_DEPTH - remaining > self.height
        {
            self.deferred = true;
        }
        self.deferred
    }

    // Enumerate complete doubling rounds. More steps can buy the
    // next round, never a different first menu or stopping code.
    pub(crate) fn bound_literals(&mut self, budget: usize) {
        let rounds = (budget / crate::DEFAULT_STEPS).max(1).ilog2();
        self.literal_cap = 1usize << rounds;
        self.literals = self.literals.min(self.literal_cap);
    }

    pub(crate) fn literal_step(&mut self) -> bool {
        if self.literals == 0 {
            self.literal_pause = true;
            self.deferred = true;
            false
        } else {
            self.literals -= 1;
            true
        }
    }

    pub(crate) fn weighted(&self) -> bool {
        !self.weights.is_empty()
    }

    // The root pass has already resolved the suggested declaration in
    // this trial's real menu, including all earlier checked choices.
    pub(crate) fn prefer_root(&mut self, index: usize) {
        self.advised = Some(index);
        self.prefer(index);
    }

    pub(crate) fn revise_hints(&mut self) -> usize {
        self.revised = true;
        self.quantum
    }

    pub(crate) fn follow_hint(
        &mut self,
        grant: usize,
        tried: usize,
        fund: impl FnOnce(usize) -> bool,
    ) -> usize {
        // One turn per advance along the advised choices. Prepay both
        // bounded endpoints, two edge scans and one copied leaf.
        if self.blocked.is_some() && self.hint_depth > tried && fund(3 * PRECISION + 2 * EDGE) {
            self.follow = Some(grant);
            self.hint_depth
        } else {
            tried
        }
    }

    pub(crate) fn ordinary(&self) -> bool {
        self.ordinary
    }

    // A census requires complete support at every reached site.
    // Other traversals can still report the selected path exactly.
    pub(crate) fn mark_uncovered(&mut self) {
        if self.census {
            self.unresolved();
        } else {
            self.uncovered = true;
        }
    }

    // This path stopped at a local bound. Other siblings are still live.
    pub(crate) fn unresolved(&mut self) {
        self.incomplete = true;
    }

    pub fn select(
        &mut self,
        n: usize,
        p: &mut Pool,
        label: impl FnMut(usize, &mut Pool) -> String,
    ) -> Option<usize> {
        self.select_with(n, p, Some(label))
    }

    // Data values have no evidence labels and take equal mass.
    pub(crate) fn uniform(&mut self, n: usize, p: &mut Pool) -> Option<usize> {
        self.select_with(n, p, None::<fn(usize, &mut Pool) -> String>)
    }

    fn select_with(
        &mut self,
        n: usize,
        p: &mut Pool,
        label: Option<impl FnMut(usize, &mut Pool) -> String>,
    ) -> Option<usize> {
        let preferred = self.preferred.take().unwrap_or(0);
        let advised = self.advised.take() == Some(preferred) && self.blocked.is_none();
        if n == 1 {
            #[cfg(all(test, feature = "bench"))]
            if let Some(requests) = &mut self.requests {
                requests.push((1, Vec::new(), 0));
            }
            return Some(0);
        }
        if let Some(range) = &mut self.range {
            if n > 1 << 30 {
                self.too_wide = true;
                return None;
            }
            if self.ordinary {
                // The first missed root is the only proposed sibling.
                // Below a mismatch later ranks describe another path.
                let sibling =
                    (advised && range.mass().1 <= PRECISION).then(|| range.child(n, preferred));
                // Consume supplied bits first. Only choose freely
                // inside their intersection with the live window.
                let fixed = if self.used < self.bits.len() {
                    range.select(n, &[], || {
                        let bit = *self.bits.get(self.used)?;
                        self.used += 1;
                        Some(bit == b'1')
                    })
                } else {
                    None
                };
                let i = fixed.unwrap_or_else(|| {
                    let i = range.prefer(n, preferred, &mut self.bits);
                    self.used = self.bits.len();
                    i
                });
                if advised {
                    self.hint_depth += 1;
                    if i != preferred {
                        self.blocked = sibling;
                    }
                }
                self.record(n, i);
                return Some(i);
            }
            let mut w = Vec::new();
            if let Some(mut label) = label.filter(|_| !self.weights.is_empty()) {
                for i in 0..n {
                    w.push(*self.weights.get(&label(i, p)).unwrap_or(&1));
                }
            }
            let choice = range.select(n, &w, || {
                if self.used >= self.limit {
                    return None;
                }
                if self.used == self.bits.len() {
                    let (trace, rng) = self.random.as_mut()?;
                    self.bits.push(if trace.bit(rng) { b'1' } else { b'0' });
                }
                let one = self.bits[self.used] == b'1';
                self.used += 1;
                Some(one)
            });
            if let Some(i) = choice {
                #[cfg(all(test, feature = "bench"))]
                if let Some(requests) = &mut self.requests {
                    requests.push((n, w, i));
                }
                return Some(i);
            }
            self.pending = n;
            return None;
        }
        let radix = Word::small(n);
        let mut width = self.scale;
        p.mul(&mut width, radix);
        loop {
            let mut y = self.lo;
            p.mul(&mut y, radix);
            let (child, start) = p.divide(y, self.den)?;
            let mut end = start;
            p.add(&mut end, width);
            if !p.less(self.den, end) {
                let i = child.index_value()?;
                self.lo = start;
                p.mul(&mut self.left, radix);
                p.add(&mut self.left, child);
                self.scale = width;
                return Some(i);
            }
            if self.used == self.bits.len() {
                self.pending = n;
                return None;
            }
            p.mul(&mut self.lo, Word::small(2));
            if self.bits[self.used] == b'1' {
                p.add(&mut self.lo, self.scale);
            }
            p.mul(&mut self.den, Word::small(2));
            self.used += 1;
        }
    }
    fn report(&self, p: &mut Pool, answer: &str) -> String {
        let prefix = if self.used == 0 {
            "-".to_string()
        } else {
            String::from_utf8(self.bits[..self.used].to_vec()).unwrap()
        };
        let detail = if self.pending > 0 {
            format!("need_bit {}", self.pending)
        } else {
            answer.trim().to_string()
        };
        if let Some(range) = &self.range {
            return format!(
                "{} [{}, {}) {}\n",
                prefix,
                range.endpoint(&self.bits, false),
                range.endpoint(&self.bits, true),
                detail
            );
        }
        let mut end = self.left;
        p.add(&mut end, one());
        let n = p.show(self.scale);
        format!(
            "{} [{}/{}, {}/{}) {}\n",
            prefix,
            p.show(self.left),
            n,
            p.show(end),
            n,
            detail
        )
    }
}

// Reluctant doubling, 1 1 2 1 1 2 4 ...
struct Luby {
    u: usize,
    v: usize,
}
impl Luby {
    fn new() -> Self {
        Self { u: 1, v: 1 }
    }
    fn next(&mut self) -> usize {
        let out = self.v;
        if self.u & self.u.wrapping_neg() == self.v {
            self.u += 1;
            self.v = 1;
        } else {
            self.v *= 2;
        }
        out
    }
}

pub enum Export<'a> {
    Answers,
    Witness,
    Text,
    Graph(&'a mut crate::lf_parse::QueryGraph),
}

impl From<bool> for Export<'_> {
    fn from(proof: bool) -> Self {
        if proof {
            Self::Text
        } else {
            Self::Answers
        }
    }
}

/// Only a completed answer census with zero keys yields None. Other
/// modes produce transcripts, including failures at individual paths.
pub fn walk<'a>(
    mode: &Walk,
    source: (&Program, &[crate::lf::Id]),
    q: &Query,
    p: &mut Pool,
    budget: usize,
    output: impl Into<Export<'a>>,
    kernel: &mut crate::lf::Kernel,
) -> Result<Option<String>, String> {
    prepared(mode, source, (q, None), p, budget, output, kernel)
}

pub(crate) fn prepared<'a>(
    mode: &Walk,
    (program, objects): (&Program, &[crate::lf::Id]),
    (q, route): (&Query, Option<crate::relational::Route>),
    p: &mut Pool,
    mut budget: usize,
    output: impl Into<Export<'a>>,
    kernel: &mut crate::lf::Kernel,
) -> Result<Option<String>, String> {
    let mut export = output.into();
    let presentation = match export {
        Export::Witness => crate::cli::Output::Witness,
        Export::Answers => crate::cli::Output::Normal,
        _ => crate::cli::Output::Proof(crate::cli::ProofFormat::Text),
    };
    let proof = matches!(presentation, crate::cli::Output::Proof(_));
    let mut rejected = None;
    if proof && q.all {
        return Err("bit proof expects a single-answer query".to_string());
    }
    let typed = q.typed(kernel);
    // The immutable query and its object prefix are shared by every
    // draw. Classify once; scalar-only calls keep their exact cache.
    let joint = if typed {
        let route = match route {
            Some(route) => route,
            None => crate::relational::paid(kernel, program, q, &mut budget)?,
        };
        route
            .joint(q, matches!(mode.mode, Mode::Answers))?
            .then_some(route)
    } else {
        None
    };
    let mut census = if matches!(mode.mode, Mode::Answers) {
        if !typed {
            return Err("--draw-answers requires a typed scalar query".into());
        }
        let table = answers::Table::new(proof, mode.log);
        if joint.is_none() && !mode.log && !mode.adaptive && !mode.mutate && mode.weights.is_empty()
        {
            let mark = p.mark();
            let direct = Some((&*kernel, budget));
            let plan = solver::census_plan(program, q, p, proof, direct);
            let decoder = match &plan {
                solver::Census::Empty => {
                    p.rewind(mark);
                    return Ok(None);
                }
                solver::Census::Decoder => true,
                solver::Census::Exhaust => false,
                solver::Census::Ranked(r) => r.fallback_decoder,
            };
            let ranked = match plan {
                solver::Census::Ranked(mut r) if q.all => answers::all(
                    kernel,
                    q,
                    program,
                    p,
                    mode.seed,
                    r.size(),
                    |p, rank, expected| {
                        r.row(program, q, p, rank, expected).map(|(claim, _)| claim)
                    },
                ),
                solver::Census::Ranked(r) => r
                    .first(
                        program,
                        q,
                        p,
                        |n| Tape::new().below(n, &mut Draw(mode.seed)),
                        |p, path, expected| answers::projected(kernel, q, p, path, expected, proof),
                    )
                    .and_then(|key| key.map(|k| k.output(q, program)).transpose()),
                _ => Ok(None),
            };
            p.rewind(mark);
            if let Some(output) = ranked? {
                return Ok(Some(output));
            }
            if !decoder {
                return table.exhaust(kernel, q, program, p, budget, mode.seed);
            }
        }
        Some(table)
    } else {
        None
    };
    let mut cache = solver::Cache::new(!mode.cold && !matches!(mode.mode, Mode::Address(_)));
    let mut steps = 0;
    let bounded = !proof && matches!(mode.mode, Mode::Tree(_));
    let answer = scheduled(
        mode,
        p,
        budget,
        q.all || census.is_some() || bounded,
        (proof && census.is_none()).then_some("%check "),
        |d, p, left| {
            let before = *left;
            let result = if let Some(route) = &joint {
                crate::discovery::queries::probe(
                    kernel,
                    (program, objects, q),
                    d,
                    p,
                    left,
                    &presentation,
                    route,
                )
            } else {
                let output = if proof || census.is_some() {
                    solver::Output::Proof(kernel)
                } else if typed {
                    solver::Output::Checked(kernel)
                } else {
                    solver::Output::Search(kernel)
                };
                solver::probe(program, q, p, d, &mut cache, left, output)
            };
            steps += before - *left - d.reserve;
            let path = result?;
            if let Export::Graph(graph) = &mut export {
                if path.starts_with("%check ") {
                    match graph.offer(kernel, q, &path, None)? {
                        crate::lf_parse::QueryCheck::Accepted => (),
                        crate::lf_parse::QueryCheck::Rejected { reason, cost } => {
                            d.reject(reason, left, cost)
                        }
                        crate::lf_parse::QueryCheck::Missing => {
                            return Err("missing graph query".into())
                        }
                    }
                }
            }
            if let Some(reason) = d.rejected.take() {
                d.answered = false;
                // Failed readback leaves this interval undecided. Keep
                // the successes from the rest of a bounded traversal.
                if bounded {
                    return Ok("unresolved\n".into());
                }
                if q.all || census.is_some() || matches!(mode.mode, Mode::Address(_)) {
                    return Err(reason);
                }
                rejected.get_or_insert(reason);
                return Ok("no_answer\n".into());
            }
            if let Some(table) = &mut census {
                table.observe(d, kernel, q, &path)?;
            }
            Ok(path)
        },
    )
    .and_then(|(output, completion)| {
        if completion == Completion::Empty {
            if let Some(reason) = rejected {
                return Err(reason);
            }
        }
        Ok(output)
    });
    if mode.log {
        let (support_hits, support_checked, backdated) = cache.counts();
        eprintln!(
            "checkpoints={} resumed={} solver_steps={} support_hits={support_hits} support_checked={support_checked} backdated={backdated}",
            cache.len(),
            cache.hits,
            steps
        );
    }
    if let Some(table) = census {
        let status = answer?;
        if !status.is_empty() {
            return Err(status.trim().into());
        }
        table.draw(mode.seed, q, program)
    } else {
        answer.map(Some)
    }
}

/// Whether the scheduler produced a report, ran out of paths without a
/// report, or stopped short. Partial output may accompany a cutoff.
#[derive(Debug, PartialEq, Eq)]
pub enum Completion {
    Reported,
    Open,
    Empty,
    Cutoff,
}

// The solver may retain deterministic states between paths. The frontier
// and sampler always describe the current draw, independent of the cache.
pub fn explore(
    mode: &Walk,
    p: &mut Pool,
    budget: usize,
    all: bool,
    certificate: Option<&str>,
    mut probe: impl FnMut(&mut Decoder, &mut Pool, &mut usize) -> Result<String, String>,
) -> Result<(String, Completion), String> {
    // Explicit LF probes start at the root. An ordinary probe borrows
    // the full balance up to its first genuine choice. Exclude its
    // parked reserve only when returning to the scalar scheduler.
    scheduled(mode, p, budget, all, certificate, |d, p, left| {
        if !d.ordinary {
            d.resume(left, 0);
        }
        let result = probe(d, p, left);
        *left = d.available(*left);
        result
    })
}

// The range coder uses 32-bit cuts. Only retain a short interval for
// a one-shot preference. Missing or longer keys fall back to first().
const EDGE: usize = u32::BITS as usize;
const PRECISION: usize = 2 * EDGE;

struct Follow {
    lo: Vec<u8>,
    hi: Option<Vec<u8>>,
    grant: usize,
    debt: usize,
}

impl Follow {
    fn next(
        pending: &mut Option<Self>,
        active: &Frontier,
        quantum: usize,
        parked: bool,
    ) -> Option<(Vec<u8>, usize)> {
        if parked {
            *pending = None;
            return None;
        }
        if pending.as_ref()?.debt != 0 {
            return None;
        }
        let offer = pending.take()?;
        if offer.grant < quantum {
            return None;
        }
        Some((active.nearby(offer.lo, offer.hi)?, offer.grant))
    }
}

// One previously parked ordinary interval can earn a larger probe while
// its siblings are still active. Only work on the active set pays its
// debt. No retry, even one that yields again, can earn its own next turn.
struct Parked {
    prefix: Vec<u8>,
    grant: usize,
    debt: usize,
}

fn scheduled(
    mode: &Walk,
    p: &mut Pool,
    mut budget: usize,
    all: bool,
    certificate: Option<&str>,
    mut probe: impl FnMut(&mut Decoder, &mut Pool, &mut usize) -> Result<String, String>,
) -> Result<(String, Completion), String> {
    let mut checked = |d: &mut Decoder, p: &mut Pool, left: &mut usize| {
        let result = probe(d, p, left)?;
        if d.too_wide {
            return Err("range decoder supports up to 2^30 choices".to_string());
        }
        Ok(result)
    };
    match &mode.mode {
        Mode::Address(s) => {
            let mut d = Decoder::new(if s == "-" { "" } else { s }, mode)?;
            let result = checked(&mut d, p, &mut budget)?;
            if let Some(prefix) = certificate {
                if result.starts_with(prefix) {
                    return Ok((result, Completion::Reported));
                }
                return Err(d.report(p, &result).trim().to_string());
            }
            let mut output = d.report(p, &result);
            if all && d.incomplete && d.pending == 0 && d.answered {
                output.push_str("unresolved\n");
            }
            Ok((output, Completion::Reported))
        }
        _ => {
            // For a finite census the seed belongs to the later permutation.
            // Even a budget failure during enumeration is seed independent.
            let census = matches!(mode.mode, Mode::Answers);
            let mut seeds = Draw(if census { 0 } else { mode.seed });
            let mut schedule = Luby::new();
            let mut remaining = 0usize;
            let mut keep = Vec::new();
            let mut keep_probability = 1.0;
            let mut trace = Tape::new();
            let ordered = matches!(mode.mode, Mode::Ordinary);
            let mut frontier = if ordered {
                Frontier::ordered()
            } else {
                Frontier::new()
            };
            let mut active = frontier.clone();
            let mut quantum = FIRST;
            let mut retry = None;
            // Leave room for a final short application whose checked
            // graph is also produced by a full backward rule.
            let mut height = crate::synth::DEFAULT_DEPTH + 1;
            let mut grow = false;
            let mut parked: Option<Parked> = None;
            let mut follow = None;
            let mut out = String::new();
            let mut log = Vec::new();
            let mut shot = 0;
            let mut incomplete = false;
            let mut open = false;
            loop {
                if frontier.empty() {
                    if incomplete {
                        out.push_str("unresolved\n");
                    }
                    if out.is_empty() {
                        if !census {
                            out.push_str("no_answer\n");
                        }
                        return Ok((out, Completion::Empty));
                    }
                    return Ok((out, Completion::Reported));
                }
                if active.empty() {
                    let Some(next) = retry.take() else {
                        if open {
                            out.push_str("unresolved\n");
                            return Ok((out, Completion::Open));
                        }
                        out.push_str("depth_exhausted\n");
                        return Ok((out, Completion::Cutoff));
                    };
                    quantum = next;
                    if grow {
                        height = (height * 2).min(crate::lf::MAX_CHECK_DEPTH);
                        grow = false;
                    }
                    parked = None;
                    follow = None;
                    active = frontier.clone();
                    keep.clear();
                    keep_probability = 1.0;
                }
                if budget == 0 {
                    out.push_str("budget_exhausted\n");
                    return Ok((out, Completion::Cutoff));
                }
                let mut rng = Draw(seeds.word());
                let root = remaining == 0;
                if root {
                    keep.clear();
                    keep_probability = 1.0;
                    remaining = match mode.mode {
                        Mode::Luby(unit) => unit.saturating_mul(schedule.next()),
                        _ if mode.adaptive || mode.mutate => usize::MAX,
                        _ => 1,
                    };
                }
                let mut input = if mode.mutate && !root {
                    std::mem::replace(&mut trace, Tape::new())
                } else {
                    Tape::new()
                };
                let changed = input.restart(&mut rng);
                let extra = parked.as_ref().is_some_and(|item| item.debt == 0);
                let local = Follow::next(&mut follow, &active, quantum, parked.is_some());
                let funded = local.is_some();
                let (prefix, grant) = if extra {
                    let Parked { prefix, grant, .. } = parked.take().unwrap();
                    (prefix, grant)
                } else if ordered {
                    local.unwrap_or_else(|| (active.first(), quantum))
                } else {
                    (active.draw(&keep, &mut input, &mut rng), quantum)
                };
                let mut d = Decoder::new("", mode)?;
                let supplied = prefix.len();
                d.bits = prefix;
                d.random = Some((input, rng));
                d.quantum = grant;
                // This allowance belongs to the whole probe, including
                // all later scalar bindings. Only restarts grow it.
                if ordered || (all && matches!(mode.mode, Mode::Draw | Mode::Luby(_))) {
                    d.literals = quantum / FIRST;
                }
                // Only the parked retry can go deeper immediately.
                if ordered && !extra {
                    d.height = height;
                }
                if extra || funded {
                    // Cap the watchdog from the first genuine split.
                    // Work before that split uses the shared budget.
                    d.ceiling = grant;
                }
                d.start = budget;
                let mut left = budget;
                d.prefix = log;
                let answer = checked(&mut d, p, &mut left)?;
                if d.revised {
                    follow = None;
                }
                log = std::mem::take(&mut d.prefix);
                log.clear();
                let spent = (budget - left - d.reserve).max(1);
                budget -= spent;
                if let Some(item) = &mut parked {
                    item.debt = item.debt.saturating_sub(spent);
                }
                if let Some(item) = &mut follow {
                    // A live preference cannot pay for itself or a
                    // parked retry. Either takes this entry first.
                    item.debt = item.debt.saturating_sub(spent);
                }
                let exhausted = !d.answered && answer == "budget_exhausted\n";
                let retry_prefix = if ordered && (exhausted || d.deferred) && parked.is_none() {
                    Some(d.bits[..supplied].to_vec())
                } else {
                    None
                };
                // Use the consumed address as the ordered lookup key.
                // Unused randomness lives on the separate draw tape.
                d.bits.truncate(d.used);
                let bits = &d.bits;
                if d.pending != 0 {
                    let (lo, hi) = frontier::cylinder(bits);
                    active.remove(&lo, hi.as_deref());
                    keep.clear();
                    keep_probability = 1.0;
                    continue;
                }
                let range = d.range.as_ref().unwrap();
                let lo = range.bound(bits, false).unwrap();
                let hi = range.bound(bits, true);
                if exhausted || d.deferred {
                    if exhausted && left != 0 {
                        out.push_str("resource_limit\n");
                        return Ok((out, Completion::Cutoff));
                    }
                    // Park this subtree for the current round only.
                    // The frontier retains the whole live interval.
                    if !extra {
                        active.remove(&lo, hi.as_deref());
                    }
                    // Ordinary siblings receive the same starting slice.
                    // A watchdog yield doubles the next round's slice.
                    // A height yield doubles its depth allowance instead.
                    // Draws retain their immediate boost.
                    if d.literal_pause {
                        keep.clear();
                        keep_probability = 1.0;
                        // This is a live scalar continuation, never a
                        // verdict or an LF depth yield.
                        if quantum / FIRST >= d.literal_cap {
                            open = true;
                        } else {
                            retry = Some(retry.unwrap_or_default().max(quantum.saturating_mul(2)));
                        }
                        continue;
                    }
                    let next = d.quantum.saturating_mul(2);
                    if ordered {
                        let (next, grant, debt) = if exhausted {
                            (next, next, spent.saturating_add(d.quantum))
                        } else {
                            // The slice was not exhausted. Retain it in
                            // the next round. Price an early retry at
                            // twice the actual cost of reaching the yield.
                            grow = true;
                            let earned = spent.saturating_mul(2);
                            // Include the previous attempt's cost in the
                            // debt. Replay still pays for its own prefix.
                            (quantum, earned, spent.saturating_add(earned))
                        };
                        retry = Some(retry.unwrap_or_default().max(next));
                        if let Some(live) = retry_prefix {
                            // The path intersects its supplied live cylinder.
                            // At the common dyadic precision, one unit from
                            // the larger lower endpoint fits inside both.
                            // No active sibling can consume it while parked.
                            let width = range.mass().1.max(live.len());
                            let mut prefix = lo.max(live);
                            prefix.resize(width, b'0');
                            parked = Some(Parked {
                                prefix,
                                grant,
                                debt,
                            });
                        }
                    } else {
                        quantum = quantum.max(next.min(CEILING));
                        retry = Some(next);
                    }
                    keep.clear();
                    keep_probability = 1.0;
                    continue;
                }
                shot += 1;

                trace = d.random.take().unwrap().0;
                if trace.used != 0 {
                    remaining -= 1;
                }
                let proved = certificate.is_some_and(|h| answer.starts_with(h));
                let report = !census && (d.answered || answer != "no_answer\n");
                let done = proved || (report && !all && (d.answered || answer != "unresolved\n"));

                // A locality decision uses proper, nonempty prefixes.
                // Account for the current tape first: a zero-flip draw
                // leaves the restart allowance intact.
                let longer = keep.len() > bits.len();
                let path = if longer { &keep } else { bits };
                let retain = !done && remaining != 0 && path.len() > 1;
                let old = if mode.log
                    || (retain && mode.adaptive && active.survives(&lo, hi.as_deref()))
                {
                    active.profile(path)
                } else {
                    Vec::new()
                };
                active.remove(&lo, hi.as_deref());
                frontier.remove(&lo, hi.as_deref());
                // Retiring even a part of the proposed child cancels
                // the donation. A new request starts with fresh debt.
                if follow.as_ref().is_some_and(|f| {
                    f.hi.as_ref().is_none_or(|end| lo < *end)
                        && hi.as_ref().is_none_or(|end| f.lo < *end)
                }) {
                    follow = None;
                }
                // A deeper blocked choice can buy a preference.
                // Its service still uses the ordinary height, debits
                // the active frontier and cannot preempt a parked path.
                if !done && ordered && parked.is_none() && !extra {
                    if let (Some(anchor), Some(prior_grant)) = (&d.blocked, d.follow) {
                        let grant = d.quantum.max(prior_grant).saturating_mul(2).min(CEILING);
                        follow = Some(Follow {
                            lo: anchor.bound(bits, false).unwrap(),
                            hi: anchor.bound(bits, true),
                            grant,
                            debt: spent.saturating_add(grant),
                        });
                    }
                }
                #[cfg(all(test, feature = "bench"))]
                if let Some(requests) = d.requests.take() {
                    range_law::commit(requests, bits, &lo, hi.as_deref(), range.mass(), &answer);
                }
                let retain = retain && !active.empty();
                let new = if mode.log || (retain && mode.adaptive) {
                    active.profile(path)
                } else {
                    Vec::new()
                };
                if mode.log {
                    let at = keep.len();
                    let lost = (old[at] - new[at]).max(0.0);
                    let conditional = if old[at] > 0.0 { lost / old[at] } else { 0.0 };
                    eprintln!("draw={} keep={} p_keep={} removed={} share={} live={} blocks={} flips={} mutate={:?} {}",
                        shot,at,keep_probability,old[0]-new[0],conditional,new[0],frontier.len(),trace.used,changed,d.report(p,&answer).trim());
                }
                if proved {
                    return Ok((answer, Completion::Reported));
                }
                // An unavailable sibling can share an unsplit prefix with
                // a checked answer. Finish the walk before reporting it.
                incomplete |= all && (d.uncovered || d.incomplete && d.answered);
                if report {
                    if ordered && d.incomplete && !d.answered {
                        incomplete = true;
                    } else if ordered {
                        out.push_str(&answer);
                    } else {
                        out.push_str(&d.report(p, &answer));
                    }
                    if done {
                        return Ok((out, Completion::Reported));
                    }
                }
                let mut retained = 0;
                keep_probability = 1.0;
                if retain && !mode.log && !mode.adaptive {
                    retained = active.local_prefix(path);
                } else if retain {
                    for i in (1..path.len()).rev() {
                        if new[i] <= 0.0 {
                            continue;
                        }
                        let stay = if mode.adaptive {
                            (new[i] / old[i]).min(1.0)
                        } else {
                            1.0
                        };
                        if stay == 1.0 || seeds.fraction() < stay {
                            retained = i;
                            keep_probability *= stay;
                            break;
                        }
                        keep_probability *= 1.0 - stay;
                    }
                }
                if longer {
                    keep.truncate(retained);
                } else {
                    keep.clear();
                    keep.extend_from_slice(&bits[..retained]);
                }
            }
        }
    }
}

#[test]
fn preferred_choices_preserve_all_address_intervals() -> Result<(), String> {
    // A middle third has no common leading bit. Selecting a grandchild
    // inside it tests deferred bits as well as the supplied live prefix.
    let choices = [(3, 1), (5, 4), (2, 1), (3, 1)];
    let mut visited = std::collections::HashSet::new();
    let mut pool = Pool::new();
    let walk = Walk::ordinary();
    let (_, completion) = explore(&walk, &mut pool, 200, true, None, |d, p, _| {
        let mut path = Vec::new();
        for (arity, preferred) in choices {
            d.prefer(preferred);
            path.push(d.uniform(arity, p).unwrap());
        }
        if visited.is_empty() {
            assert_eq!(path, choices.map(|(_, i)| i));
        }
        assert!(visited.insert(path.clone()));
        let range = d.range.as_ref().unwrap();
        let lo = range.bound(&d.bits, false).unwrap();
        let hi = range.bound(&d.bits, true);
        let mut prefix = String::from_utf8(lo.clone()).unwrap();
        prefix.extend(std::iter::repeat_n('0', range.mass().1 - prefix.len()));
        let mut address = Walk::ordinary();
        address.mode = Mode::Address(prefix.clone());
        let mut replay = Decoder::new(&prefix, &address)?;
        for ((n, _), i) in choices.into_iter().zip(path) {
            replay.prefer((i + 1) % n);
            assert_eq!(replay.uniform(n, p), Some(i));
        }
        let check = replay.range.as_ref().unwrap();
        assert_eq!(check.bound(&replay.bits, false), Some(lo));
        assert_eq!(check.bound(&replay.bits, true), hi);
        Ok("no_answer\n".into())
    })?;
    assert_eq!(completion, Completion::Empty);
    assert_eq!(
        visited.len(),
        choices.into_iter().map(|(n, _)| n).product::<usize>()
    );
    Ok(())
}

#[test]
fn progressive_retries_keep_the_live_interval() -> Result<(), String> {
    use crate::lf::MAX_CHECK_DEPTH;
    let budget = 1000;
    let mut attempts = 0;
    let mut deferred = 0;
    let mut prepaid = 0;
    let mut visited = std::collections::HashSet::new();
    let (_, completion) = explore(
        &Walk::ordinary(),
        &mut Pool::new(),
        budget,
        true,
        None,
        |d, p, left| {
            d.progressive = true;
            prepaid += usize::from(d.ceiling < FIRST);
            // Before the first fork there is nothing else to try.
            assert!(!d.defer(0));
            assert_eq!(*left, budget - attempts);
            *left -= 1;
            attempts += 1;
            let mut path = Vec::new();
            for (n, preferred) in [(3, 1), (5, 2), (3, 1)] {
                let mut net = d.available(*left);
                d.checkpoint(&mut net);
                *left = d.total(net);
                d.prefer(preferred);
                path.push(d.uniform(n, p).unwrap());
                // Each middle interval straddles a dyadic boundary. A
                // paid retry can complete part of a deferred subtree
                // before a later round reopens the rest.
                if (path == [1] && d.defer(MAX_CHECK_DEPTH - 6))
                    || (path == [1, 2] && d.defer(MAX_CHECK_DEPTH - 11))
                {
                    deferred += 1;
                    return Ok("no_answer\n".into());
                }
            }
            assert!(visited.insert(path));
            Ok("no_answer\n".into())
        },
    )?;
    assert_eq!(completion, Completion::Empty);
    assert!(deferred > 0);
    assert!(prepaid > 0);
    assert_eq!(visited.len(), 45);
    assert_eq!(attempts, deferred + visited.len());
    Ok(())
}

#[test]
fn seek_replays_the_current_cylinder_and_grant() -> Result<(), String> {
    use crate::lf::Kernel;
    let mut pool = Pool::new();
    let start = |bits: &str, grant, height| -> Result<_, String> {
        let mut d = Decoder::new(bits, &Walk::ordinary())?;
        d.progressive = true;
        d.start = CEILING;
        d.quantum = grant;
        d.height = height;
        Ok((d, Kernel::new(CEILING)))
    };
    let mut follow = |d: &mut Decoder, k: &mut Kernel, hints: [usize; 2]| {
        k.charge(13);
        [(3, hints[0]), (1, 0), (5, hints[1])].map(|(n, hint)| {
            d.prefer(hint);
            let i = d.lf_uniform(k, n, &mut pool).unwrap();
            k.charge(3);
            i
        })
    };
    let (mut first, mut k) = start("", FIRST, 5)?;
    first.begin_prefix();
    let target = follow(&mut first, &mut k, [1, 3]);
    let mut prior = None;
    assert!(first.path_prefix(&k, &mut prior).is_none());
    let (mut again, mut k) = start("", FIRST, 5)?;
    again.begin_prefix();
    assert_eq!(target, follow(&mut again, &mut k, [1, 3]));
    // An unrepresented scalar sibling survives a yield. A failed
    // seek must neither import nor consume this coverage fact.
    again.mark_uncovered();
    let saved = again.path_prefix(&k, &mut prior).unwrap();
    // A compatible but undecided address must still use the fresh hint.
    let (mut partial, mut k) = start("1", FIRST, 5)?;
    assert!(!partial.seek(&saved, &mut k, 1));
    assert_eq!(k.remaining_steps(), CEILING - 1);
    assert_eq!(partial.used, 0);
    assert!(!partial.uncovered);

    // A sibling disagrees only at the second split. Both inspections
    // cost work, while the original cylinder remains available.
    let (mut sibling, mut k) = start("0110000", FIRST, 5)?;
    assert!(!sibling.seek(&saved, &mut k, 2));
    assert_eq!(k.remaining_steps(), CEILING - 2);
    assert_eq!(sibling.used, 0);
    assert!(!sibling.uncovered);
    assert_ne!(follow(&mut sibling, &mut k, [1, 3]), target);
    let (mut scarce, _) = start("0110000", FIRST, 5)?;
    let mut left = Kernel::new(2);
    assert!(!scarce.seek(&saved, &mut left, 2));
    assert_eq!(left.remaining_steps(), 2);
    assert!(!scarce.uncovered);

    // This cylinder forces both splits and leaves one bit for a later choice.
    let key = "100100";
    let grant = 4 * FIRST;
    let (mut warm, mut k) = start(key, grant, 4)?;
    assert!(!warm.seek(&saved, &mut k, 2));
    assert!(!warm.uncovered);
    warm.height = 6;
    assert!(warm.seek(&saved, &mut k, 2));
    assert!(warm.uncovered && !warm.incomplete);
    let (mut cold, mut other) = start(key, grant, 6)?;
    assert_eq!(follow(&mut cold, &mut other, [0, 0]), target);
    assert_eq!(warm.quantum, cold.quantum);
    assert_eq!(k.available_steps(), other.available_steps());
    let receipt = |d: &Decoder| {
        let r = d.range.as_ref().unwrap();
        (d.used, [false, true].map(|upper| r.bound(&d.bits, upper)))
    };
    assert_eq!(receipt(&warm), receipt(&cold));
    assert_eq!(warm.uniform(7, &mut pool), cold.uniform(7, &mut pool));
    assert_eq!(receipt(&warm), receipt(&cold));
    Ok(())
}

#[test]
fn paid_follow_keeps_the_actual_witness_intervals() -> Result<(), String> {
    // The same visible result at every leaf. Only the actual two
    // decisions and their interval identify the witness.
    let mut seen = std::collections::BTreeSet::new();
    let (_, end) = explore(
        &Walk::ordinary(),
        &mut Pool::new(),
        4096,
        true,
        None,
        |d, p, left| {
            let ordinal = seen.len();
            if ordinal == 1 {
                d.prefer_root(0);
            }
            let a = d.uniform(4, p).unwrap();
            let b = d.uniform(4, p).unwrap();
            if ordinal == 1 {
                assert_eq!(a, 2);
                assert_eq!(d.follow_hint(FIRST, 0, |_| true), 1);
            }
            if ordinal == 2 {
                assert_eq!(a, 1);
                *left -= 3 * FIRST;
            }
            if ordinal == 3 {
                assert_eq!((a, b), (0, 2));
                assert_eq!(d.quantum, 2 * FIRST);
            }
            assert!(seen.insert((a, b)));
            let bits = format!("{a:02b}{b:02b}");
            let mut address = Walk::ordinary();
            address.mode = Mode::Address(bits.clone());
            let mut replay = Decoder::new(&bits, &address)?;
            assert_eq!(replay.uniform(4, p), Some(a));
            assert_eq!(replay.uniform(4, p), Some(b));
            for high in [false, true] {
                assert_eq!(
                    d.range.as_ref().unwrap().bound(&d.bits, high),
                    replay.range.as_ref().unwrap().bound(&replay.bits, high)
                );
            }
            Ok("same\n".into())
        },
    )?;
    assert_eq!(end, Completion::Reported);
    assert_eq!(seen.len(), 16);
    Ok(())
}

#[test]
fn follow_expires_on_miss_or_park() {
    let request = || {
        Some(Follow {
            lo: b"11".to_vec(),
            hi: None,
            grant: 2 * FIRST,
            debt: 0,
        })
    };
    let mut active = Frontier::ordered();
    active.remove(b"10", Some(b"11"));
    let first = active.first();
    let mut pending = request();
    assert_eq!(
        Follow::next(&mut pending, &active, FIRST, false),
        Some((b"11".to_vec(), 2 * FIRST))
    );
    assert!(pending.is_none());
    for (parked, quantum) in [(true, FIRST), (false, 4 * FIRST)] {
        let mut pending = request();
        assert_eq!(Follow::next(&mut pending, &active, quantum, parked), None);
        assert!(pending.is_none());
    }
    active.remove(b"11", None);
    let mut pending = request();
    assert_eq!(Follow::next(&mut pending, &active, FIRST, false), None);
    assert!(pending.is_none());
    assert_eq!(first, active.first());
}

#[test]
fn a_paid_retry_preempts_new_advice() -> Result<(), String> {
    let mut trial = 0;
    let mut f = None;
    let (_, end) = explore(
        &Walk::ordinary(),
        &mut Pool::new(),
        4096,
        false,
        None,
        |d, p, left| {
            trial += 1;
            if trial == 2 {
                d.prefer_root(0);
            }
            let a = d.uniform(4, p).unwrap();
            let b = d.uniform(4, p).unwrap();
            match trial {
                1 => (),
                2 => assert_eq!(d.follow_hint(FIRST, 0, |_| true), 1),
                3 => {
                    f = Some((a, b));
                    d.resume(left, 0);
                    *left = d.total(0);
                    return Ok("budget_exhausted\n".into());
                }
                4 => {
                    *left -= 3 * FIRST;
                }
                5 => {
                    assert_eq!(Some((a, b)), f);
                    assert_eq!(d.height, crate::lf::MAX_CHECK_DEPTH);
                    return Ok("same\n".into());
                }
                _ => unreachable!(),
            }
            Ok("no_answer\n".into())
        },
    )?;
    assert_eq!(end, Completion::Reported);
    assert_eq!(trial, 5);
    Ok(())
}

#[test]
fn blocked_root_uses_the_paid_boundaries() -> Result<(), String> {
    // The middle third defers renormalization. The hint must name
    // the missing fifth of that third even after a later split.
    let mut pool = Pool::new();
    for target in 0..5 {
        let mut wanted = Decoder::new("", &Walk::ordinary())?;
        wanted.prefer(1);
        assert_eq!(wanted.uniform(3, &mut pool), Some(1));
        wanted.prefer(target);
        assert_eq!(wanted.uniform(5, &mut pool), Some(target));
        let mut other = Decoder::new("", &Walk::ordinary())?;
        other.prefer(1);
        assert_eq!(other.uniform(3, &mut pool), Some(1));
        other.prefer((target + 1) % 5);
        other.uniform(5, &mut pool).unwrap();
        let region = other.range.as_ref().unwrap();
        let mut prefix = String::from_utf8(region.bound(&other.bits, false).unwrap()).unwrap();
        prefix.extend(std::iter::repeat_n('0', region.mass().1 - prefix.len()));
        let mut forced = Decoder::new(&prefix, &Walk::ordinary())?;
        forced.prefer_root(1);
        assert_eq!(forced.uniform(3, &mut pool), Some(1));
        forced.prefer_root(target);
        assert_eq!(forced.uniform(5, &mut pool), Some((target + 1) % 5));
        forced.prefer_root(2);
        forced.uniform(7, &mut pool).unwrap();
        assert_eq!(forced.follow_hint(FIRST, 1, |_| false), 1);
        assert!(forced.follow.is_none());
        assert_eq!(forced.follow_hint(FIRST, 1, |_| true), 2);
        for upper in [false, true] {
            assert_eq!(
                forced.blocked.as_ref().unwrap().bound(&forced.bits, upper),
                wanted.range.as_ref().unwrap().bound(&wanted.bits, upper)
            );
        }
    }
    Ok(())
}

#[test]
fn intervening_work_can_cancel_a_funded_hint() -> Result<(), String> {
    for revised in [false, true] {
        let mut turn = 0;
        explore(
            &Walk::ordinary(),
            &mut Pool::new(),
            4096,
            false,
            None,
            |d, p, left| {
                turn += 1;
                // Turn three either advances the hints or retires a
                // strict subinterval of the proposed child.
                if turn == 2 {
                    d.prefer_root(if revised { 0 } else { 1 });
                }
                let a = d.uniform(4, p).unwrap();
                d.uniform(4, p).unwrap();
                match turn {
                    2 => assert_eq!(d.follow_hint(FIRST, 0, |_| true), 1),
                    3 => {
                        assert_eq!(a, 1);
                        if revised {
                            d.revise_hints();
                        }
                        *left -= 3 * FIRST;
                    }
                    4 => {
                        assert_eq!((a, d.quantum), (3, FIRST));
                        return Ok("same\n".into());
                    }
                    _ => (),
                }
                Ok("no_answer\n".into())
            },
        )?;
        assert_eq!(turn, 4);
    }
    Ok(())
}

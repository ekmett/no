//! Resume an ordinary path before its first shared LF application.
use super::{Consumer, Frame, Id, Plan, Qty, Request, Search, Step};
use crate::synth::Limits;

// Owned by a single ordinary discovery. The first binding starts at
// one immutable declaration boundary. A later fill can depend on all
// earlier choices and must never reuse this state.
#[derive(Default)]
pub(crate) struct Cache {
    previous: Option<Vec<(usize, usize)>>,
    pub(super) attempted: bool,
    entry: Option<Box<(crate::lf::Proposal, Saved)>>,
}
pub(in crate::synth) enum Start<'a> {
    Cold(Option<crate::synth::Root<'a>>, Option<&'a mut Cache>),
    Resume(&'a Saved),
}

impl Cache {
    // Capture at most once, after two visits to the same decision
    // prefix. Misses stay on the ordinary path. A different prefix can
    // neither replace this snapshot nor incur another construction.
    pub(super) fn record(
        &mut self,
        s: &mut Search<'_>,
        mark: crate::lf::ProposalMark,
        stack: &[Frame],
        plan: &Plan,
        goal: Id,
    ) {
        if self.attempted {
            return;
        }
        let Some(prefix) = s
            .address
            .as_mut()
            .unwrap()
            .0
            .path_prefix(s.k, &mut self.previous)
        else {
            return;
        };
        self.attempted = true;
        self.entry = Saved::capture(s, mark, stack, plan, goal, prefix).map(Box::new);
    }

    pub(in crate::synth) fn resume(
        &mut self,
        k: &mut crate::lf::Kernel,
        d: &mut crate::decoder::Decoder,
    ) -> Option<(&mut crate::lf::Proposal, &Saved)> {
        let (terms, saved) = self.entry.as_deref_mut()?;
        // A live cylinder may still straddle one of the saved choices.
        // Charge the lookup but keep the entry for a later, finer address.
        if !terms.matches(k) || !d.seek(&saved.prefix, k, saved.charge + saved.setup) {
            return None;
        }
        saved.setup = 0;
        Some((terms, saved))
    }
}

pub(in crate::synth) struct Saved {
    prefix: crate::decoder::PathPrefix,
    stack: Vec<Frame>,
    plan: Plan,
    goal: Id,
    written: std::collections::HashSet<Id>,
    limits: Limits,
    request: Request,
    domains: Vec<Id>,
    grades: Vec<Qty>,
    givens: Vec<usize>,
    names: Vec<String>,
    blocked: bool,
    original: usize,
    charge: usize,
    setup: usize,
}

impl Saved {
    fn capture(
        s: &mut Search<'_>,
        mark: crate::lf::ProposalMark,
        stack: &[Frame],
        plan: &Plan,
        goal: Id,
        prefix: crate::decoder::PathPrefix,
    ) -> Option<(crate::lf::Proposal, Self)> {
        let l = &s.limits;
        if l.support.is_some()
            || !l.globals.empty()
            || !l.boundary.is_empty()
            || s.request.exact.is_some()
        {
            return None;
        }
        let plan_bytes = |p: &Plan| {
            if p.overlap.is_some() {
                return None;
            }
            Some(p.available.len() + p.needs.len() * std::mem::size_of::<crate::elab::Premise>())
        };
        // One bounded allocation attempt per walk, even when unused.
        // Allow 64 bytes per scalar slot for hash metadata, spare buckets
        // and vector storage. Count nested allocations and the arena
        // separately. Unknown frame shapes stay on the cold path.
        let mut room = (1usize << 20) - size_of::<Self>();
        let mut n = 1
            + stack.len()
            + plan.available.len()
            + s.domains.len()
            + s.givens.len()
            + s.grades.len()
            + s.written.capacity()
            + s.names.len()
            + l.indices.capacity()
            + l.object_braces.capacity()
            + l.families.capacity();
        room = room
            .checked_sub(n.checked_mul(64)?)?
            .checked_sub(stack.len().checked_mul(size_of::<Frame>())?)?
            .checked_sub(plan_bytes(plan)?)?;
        for f in stack {
            match f {
                Frame::Close(name) => {
                    room = room.checked_sub(name.hint().len())?;
                    n += name.hint().len().div_ceil(size_of::<usize>());
                }
                Frame::Argument(arg) if arg.outer.exact.is_none() => {
                    let Consumer::Apply(parent, _) = &arg.consumer else {
                        return None;
                    };
                    room = room.checked_sub(arg.saved.len() + plan_bytes(parent)?)?;
                    n += arg.saved.len() + parent.available.len();
                }
                _ => return None,
            }
        }
        for name in &s.names {
            room = room.checked_sub(name.len())?;
            n += name.len().div_ceil(size_of::<usize>());
        }
        for ids in [&l.naturals, &l.eliminators].into_iter().flatten() {
            room = room.checked_sub(ids.len().checked_mul(size_of::<Id>())?)?;
        }
        room = room.checked_sub(prefix.len() * 2 * size_of::<usize>())?;
        // Only already spent prefix work can justify a copy. Bound the
        // arena scan before cloning any terms. Every hit pays for its
        // decisions and frame slots. The first hit also pays construction.
        let charge = n + prefix.len();
        let credit = l
            .credit
            .spent_since_start(s.k.remaining_steps())
            .checked_sub(2 * charge)?;
        let size = size_of::<crate::lf::Node>();
        room = room.min(credit.saturating_mul(size));
        let bound = room;
        let terms = s.k.proposal(mark, &mut room)?;
        let capture = charge + (bound - room).div_ceil(size);
        Some((
            terms,
            Self {
                prefix,
                stack: stack.to_vec(),
                plan: plan.clone(),
                goal,
                written: s.written.clone(),
                limits: s.limits.clone(),
                request: s.request.clone(),
                domains: s.domains.clone(),
                grades: s.grades.clone(),
                givens: s.givens.clone(),
                names: s.names.clone(),
                blocked: s.blocked,
                original: s.k.remaining_steps(),
                charge,
                setup: capture,
            },
        ))
    }
    pub(super) fn restore(&self, s: &mut Search<'_>) -> Result<(Step, Vec<Frame>), String> {
        s.k.check_budget()?;

        *s.written = self.written.clone();
        s.limits = self.limits.clone();
        s.limits.credit.rebase(self.original, s.k.remaining_steps());
        s.request = self.request.clone();
        s.domains = self.domains.clone();
        s.grades = self.grades.clone();
        s.givens = self.givens.clone();
        s.names = self.names.clone();
        s.blocked = self.blocked;
        Ok((
            Step::Apply(self.plan.clone(), self.goal),
            self.stack.clone(),
        ))
    }
}

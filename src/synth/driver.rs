//! Interpret one decoder path on a heap stack. Each frame suspends
//! only the continuation of its chosen child. A failed child returns
//! to the shared decoder, which owns every unvisited sibling.
use super::{argument_grades, Choice, Evidence, Id, Intro, Plan, Qty, Request, Search, Target};
use crate::lf::{BinderName, Node::*};

enum Step {
    Solve(Id, bool, bool, usize),
    Apply(Plan, Id),
    Return(Option<Id>),
}

#[derive(Clone)]
struct PairGoal {
    left: Id,
    right: Id,
    original: Request,
    elim: bool,
    depth: usize,
}

// A continuation consumes the actual checked proof, not just the
// resources it left behind. Substitution can change the next goal.
#[derive(Clone)]
enum Consumer {
    Apply(Plan, Id),
    Counter {
        goal: Id,
        body: Id,
        depth: usize,
        grade: Qty,
    },
}

#[derive(Clone)]
struct ArgumentGoal {
    consumer: Consumer,
    domain: Id,
    outer: Request,
    saved: Vec<Qty>,
}

#[derive(Clone)]
enum Frame {
    Close(BinderName),
    Right(Box<PairGoal>),
    Join(Box<PairGoal>, Id),
    Argument(ArgumentGoal),
    Inject(Id, bool),
    Unpack(Id, usize, Id),
    Cases(Id, usize, Id),
    Counter(Id, Id, Vec<Qty>),
}

mod continuation;
pub(crate) use continuation::Cache;
pub(super) use continuation::Start;

impl Frame {
    // Elaboration can fix an application operand before its proof
    // is searched. A marker occurring only in a later premise is still
    // a choice here. Resource constraints alone never select a number.
    fn fixed_argument(&self) -> bool {
        use super::Argument;
        match self {
            Self::Argument(arg) => match &arg.consumer {
                Consumer::Apply(plan, _) => plan.current().is_some_and(|p| match p.argument {
                    Argument::Fixed(_) | Argument::Prefix(_) | Argument::Supplied(_) => true,
                    Argument::Search
                    | Argument::Braced
                    | Argument::Choose(_)
                    | Argument::Pending(_) => false,
                }),
                Consumer::Counter { .. } => false,
            },
            Self::Close(_)
            | Self::Right(_)
            | Self::Join(..)
            | Self::Inject(..)
            | Self::Unpack(..)
            | Self::Cases(..)
            | Self::Counter(..) => false,
        }
    }

    fn type_budget(&mut self) -> Option<&mut usize> {
        let Self::Argument(ArgumentGoal {
            consumer: Consumer::Apply(plan, _),
            ..
        }) = self
        else {
            return None;
        };
        let field = plan.current()?;
        if field.grade != Qty::Zero || matches!(field.argument, super::Argument::Fixed(_)) {
            return None;
        }
        plan.depth.as_mut()
    }
}

impl Search<'_> {
    pub(super) fn solve(
        &mut self,
        ty: Id,
        intro: bool,
        elim: bool,
        depth: usize,
        start: Start<'_>,
    ) -> Result<Option<Id>, String> {
        let mut step = Step::Solve(ty, intro, elim, depth);
        let mut stack = Vec::new();
        let mark = self.k.proposal_mark();
        let mut cache = match start {
            Start::Cold(_, cache) => {
                if cache.as_ref().is_some_and(|c| !c.attempted) {
                    self.address.as_mut().unwrap().0.begin_prefix();
                }
                cache
            }
            Start::Resume(saved) => {
                (step, stack) = saved.restore(self)?;
                None
            }
        };
        loop {
            if self.limits.deeper && stack.len() > 3 * crate::lf::MAX_CHECK_DEPTH {
                self.blocked = true;
                step = Step::Return(None);
            }
            step = match step {
                Step::Solve(ty, intro, elim, depth) => {
                    self.goal(&mut stack, ty, intro, elim, depth)?
                }
                Step::Apply(plan, goal) => {
                    if plan.resolve.is_some() {
                        if let Some(cache) = cache.take() {
                            cache.record(self, mark, &stack, &plan, goal);
                        }
                    }
                    self.premise(&mut stack, plan, goal)?
                }
                Step::Return(result) => {
                    let Some(frame) = stack.pop() else {
                        return Ok(result);
                    };
                    self.resume(&mut stack, frame, result)?
                }
            };
        }
    }

    fn naturals_in(
        k: &mut super::Kernel,
        grades: &[Qty],
        domains: &[Id],
    ) -> Result<(usize, bool), String> {
        let mut linear = 0;
        let mut reusable = false;
        for (&grade, &domain) in grades.iter().zip(domains) {
            k.tick()?;
            if grade != Qty::Zero && k.whnf(domain)? == super::NAT {
                reusable |= grade == Qty::Many;
                linear += usize::from(grade == Qty::One);
            }
        }
        Ok((linear, reusable))
    }

    // A natural local needs a possible partner. A visible name or
    // a literal from the operand inventory can supply one. On each
    // branch reserve one live natural per enclosing operation. This
    // bounds proposals only. The checker still sees both operands.
    fn arithmetic(
        &mut self,
        stack: &[Frame],
        depth: usize,
        choices: &mut Vec<Choice>,
    ) -> Result<(), String> {
        let (linear, reusable) = Self::naturals_in(self.k, &self.grades, &self.domains)?;
        if linear == 0 && !reusable {
            return Ok(());
        }
        let ops = [self.k.lookup("add")?, self.k.lookup("mul")?];
        let mut height = 1;
        for frame in stack.iter().rev() {
            self.k.tick()?;
            let Frame::Argument(arg) = frame else {
                continue;
            };
            let Consumer::Apply(parent, _) = &arg.consumer else {
                continue;
            };
            // The second operand sees the already applied first one.
            let head = match self.k.node(parent.head) {
                App(f, _) => f,
                _ => parent.head,
            };
            if ops.contains(&head) {
                height += 1;
                let (available, _) = Self::naturals_in(self.k, &arg.saved, &self.domains)?;
                if height > available {
                    return Ok(());
                }
            }
        }
        if !reusable && linear < 2 && self.naturals()?.is_empty() {
            let mut named = false;
            for &head in self.source.objects {
                self.k.tick()?;
                if self.source.visible_name(self.k, head)
                    && self.k.whnf(self.k.constant_type(head))? == super::NAT
                {
                    named = true;
                    break;
                }
            }
            if !named {
                return Ok(());
            }
        }
        for op in ops {
            self.k.tick()?;
            if !self.source.visible_name(self.k, op) {
                continue;
            }
            // Both premises are natural. The final check against the
            // original goal can insert the ordinary widening to int.
            if let Some(super::Candidate::Rule(plan)) = self.plan(Target(super::NAT), op, depth)? {
                choices.push(Choice::Rule(plan));
            }
        }
        Ok(())
    }

    fn goal(
        &mut self,
        stack: &mut Vec<Frame>,
        ty: Id,
        intro: bool,
        elim: bool,
        depth: usize,
    ) -> Result<Step, String> {
        let goal = if ty == self.k.void() {
            ty
        } else {
            self.k.whnf(ty)?
        };
        let mut atoms = Self::values(self.k, &self.grades, self.source.objects);
        let mut open_scalar = matches!(goal, super::NAT | super::INT)
            && !stack.last().is_some_and(Frame::fixed_argument);
        if open_scalar {
            if let Some(Frame::Argument(ArgumentGoal {
                consumer: Consumer::Apply(plan, _),
                ..
            })) = stack.last()
            {
                if let Some(super::Argument::Choose(marker)) = plan.current().map(|p| p.argument) {
                    for field in &plan.needs[plan.next + 1..] {
                        self.k.tick()?;
                        if let App(f, x) = self.k.node(field.domain) {
                            if x == marker
                                && self.k.rigid_head(f) == Some(f)
                                && !self.k.comparison_head(f)
                                && self.fact_family(f, &atoms)?
                            {
                                open_scalar = false;
                                break;
                            }
                        }
                    }
                }
            }
        }
        let introduction = self.introduction(goal);
        // A product admits a neutral or an introduction. Introducing a
        // lambda strictly descends its telescope. No eta expansion follows
        // a chosen neutral, and no choice above it is consumed twice.
        let short = !intro || matches!(introduction, Some(Intro::Lambda(..)));
        if self.address.is_some() {
            self.projections(&mut atoms)?;
            if !matches!(introduction, Some(Intro::Lambda(..))) && depth == 0 {
                self.boundary(Target(goal));
            }
            let mut evidence = if short {
                Vec::new()
            } else {
                self.evidence(goal, &atoms, depth)?
            };
            let (mut choices, preferred) = self.plans(
                Target(goal),
                &atoms,
                if short { 0 } else { depth },
                stack.is_empty(),
                matches!(
                    stack.last(),
                    Some(Frame::Argument(ArgumentGoal {
                        consumer: Consumer::Apply(..),
                        ..
                    }))
                ),
            )?;
            if !short && depth > 0 && matches!(goal, super::NAT | super::INT) {
                self.arithmetic(stack, depth, &mut choices)?;
            }
            let regular = choices.len();
            if !matches!(introduction, Some(Intro::Lambda(..))) {
                // The original top-level tactic can finish with short
                // premises at zero. Every nested call spends one step.
                self.eliminate(goal, depth.checked_sub(1), &mut choices)?;
                if !elim && depth == 0 {
                    self.blocked |= choices.len() != regular;
                    choices.truncate(regular);
                }
            }
            let mut extra = self.offers.take();
            // Prefer a feasible arithmetic rank to reusing earlier
            // names. More specific hints below can still override it.
            if self.ordinary() {
                if let Some(rank) = extra.as_ref().and_then(|m| m.preferred) {
                    let prior =
                        choices.len() + evidence.len() + usize::from(introduction.is_some());
                    self.address.as_mut().unwrap().0.prefer(prior + rank);
                }
            }
            let literal = stack.is_empty()
                && self.limits.site.is_some()
                && matches!(goal, super::NAT | super::INT);
            if literal && self.address.as_ref().unwrap().0.census {
                self.address.as_mut().unwrap().0.unresolved();
                return Ok(Step::Return(None));
            }
            if open_scalar && !literal {
                let (d, _) = self.address.as_mut().unwrap();
                if choices.is_empty()
                    && evidence.is_empty()
                    && introduction.is_none()
                    && extra.is_none()
                {
                    // There is no represented choice at this address.
                    d.unresolved();
                } else {
                    // A complete traversal still omits other numbers.
                    // The selected path can have a definite outcome.
                    d.mark_uncovered();
                }
            }
            if goal == super::TYPE {
                if let Some(left) = stack.last_mut().and_then(Frame::type_budget) {
                    let local = !choices.is_empty() || !evidence.is_empty();
                    let Some((d, pool)) = self.address.as_mut() else {
                        return Ok(Step::Return(None));
                    };
                    // Keep the old local producers together. A type drawn
                    // here returns through the same checked supply step.
                    match d.lf_uniform(self.k, 1 + usize::from(local), pool) {
                        Some(0) if local => (),
                        Some(_) => return Ok(Step::Return(self.type_choice(left, !local)?)),
                        None => return Ok(Step::Return(None)),
                    }
                }
            }
            if self.ordinary()
                && intro
                && matches!(introduction, Some(Intro::Lambda(..)))
                && stack.iter().all(|frame| matches!(frame, Frame::Close(_)))
            {
                // A declaration's telescope is normally introduced in
                // full. A neutral at any prefix has its own address too.
                self.address.as_mut().unwrap().0.prefer(choices.len());
            }
            // Only the ordinary walk may discard the whole unsplit goal.
            // A paid address keeps all its original alternatives.
            if self.ordinary()
                && introduction.is_none()
                && depth != 0
                && evidence.is_empty()
                && regular == choices.len()
                && stack.len() == self.domains.len()
                && stack.iter().all(|f| matches!(f, Frame::Close(_)))
                && super::ports::unproductive(self, goal, &choices)?
            {
                return Ok(Step::Return(None));
            }
            if self.ordinary() && introduction.is_none() && choices.len() > 1 {
                if let (
                    Some(support),
                    Some(Frame::Argument(ArgumentGoal {
                        consumer: Consumer::Apply(plan, _),
                        ..
                    })),
                ) = (&self.limits.support, stack.last())
                {
                    let i = support.preferred(self.k, &mut self.limits.credit, plan, &choices)?;
                    self.address.as_mut().unwrap().0.prefer(i);
                } else {
                    self.prefer_rigid(goal, &choices)?;
                }
            }
            let preferred = preferred
                .filter(|_| introduction.is_none() && evidence.is_empty() && choices.len() > 1);
            if let Some(i) = preferred {
                self.address.as_mut().unwrap().0.prefer_root(i);
            }
            // Try a head with a plausible shallow cover before
            // relying on arithmetic. Keep every paid interval.
            if self.ordinary()
                && choices.len() > 1
                && introduction.is_none()
                && depth > 1
                && !self.k.has_classes()
                && matches!(choices.first(), Some(Choice::Rule(c))
                    if c.current().is_some_and(|p| matches!(p.domain, super::NAT | super::INT)))
                && stack.iter().all(|frame| matches!(frame, Frame::Close(_)))
            {
                for (i, choice) in choices.iter().enumerate() {
                    self.k.tick()?;
                    let Choice::Rule(plan) = choice else {
                        break;
                    };
                    let support = super::ports::Support::new(self, plan)?;
                    if !support.unlikely(self.k, &mut self.limits.credit, plan)? {
                        if i != 0 {
                            self.address.as_mut().unwrap().0.prefer(i);
                        }
                        break;
                    }
                }
            }
            if let Some(m) = &extra {
                let (d, _) = self.address.as_mut().unwrap();
                if d.weighted() {
                    m.charge_labels(self.k)?
                }
            }
            let Some(i) = self.select(
                &choices,
                &evidence,
                introduction.as_ref(),
                extra.as_deref_mut(),
                literal,
            ) else {
                return Ok(Step::Return(None));
            };

            if literal
                && i == choices.len()
                    + evidence.len()
                    + usize::from(introduction.is_some())
                    + extra.as_ref().map_or(0, |m| m.len())
            {
                let (d, p) = self.address.as_mut().unwrap();
                let Some(term) =
                    super::literals::select(d, self.k, p, goal == super::INT, &choices, extra)?
                else {
                    return Ok(Step::Return(None));
                };
                return self.finish(goal, term);
            }
            if let Some(m) = extra {
                let prior = choices.len() + evidence.len() + usize::from(introduction.is_some());
                if i >= prior {
                    return Ok(Step::Return(Some(m.select(self.k, i - prior)?)));
                }
            }
            if i < choices.len() {
                // An explicitly specialized head can reconstruct the
                // very same motive. Compare only completed applications
                // of this head, with their actual remaining arguments.
                let mut indexed = Vec::new();
                if i < regular {
                    let head = choices[i].head();
                    for other in &choices[regular..] {
                        self.k.tick()?;
                        let super::Choice::Rule(plan) = other else {
                            unreachable!()
                        };
                        if matches!(self.k.node(plan.head),App(fx,_) if matches!(self.k.node(fx),App(f,_) if f==head))
                        {
                            indexed.push((plan.head, plan.needs.len()));
                        }
                    }
                }
                let Some(mut plan) = self.dispatch(choices.swap_remove(i), goal, &atoms)? else {
                    return Ok(Step::Return(None));
                };
                if !indexed.is_empty() {
                    plan.overlap.get_or_insert_with(Default::default).indexed = indexed;
                }
                if plan.resolve.is_some() && !stack.is_empty() {
                    plan.depth = Some(depth - 1);
                }
                return Ok(Step::Apply(plan, goal));
            }
            if i < choices.len() + evidence.len() {
                return self.construct(stack, evidence.swap_remove(i - choices.len()), goal, depth);
            }
        }
        if let Some(Intro::Lambda(local, body)) = introduction {
            self.enter(&local);
            stack.push(Frame::Close(local.name));
            return Ok(Step::Solve(body, intro, elim, depth));
        }
        if let Some(Intro::Pair(left, right)) = introduction {
            stack.push(Frame::Right(Box::new(PairGoal {
                left,
                right,
                original: self.request.clone(),
                elim,
                depth,
            })));
            return Ok(Step::Solve(left, true, elim, depth));
        }
        Ok(Step::Return(if self.trace.is_some() {
            self.short(goal, &atoms)?
        } else {
            None
        }))
    }

    fn construct(
        &mut self,
        stack: &mut Vec<Frame>,
        rule: Evidence,
        goal: Id,
        depth: usize,
    ) -> Result<Step, String> {
        if !matches!(rule, Evidence::Ready(..)) && self.defer(Some(depth - 1)) {
            return Ok(Step::Return(None));
        }
        Ok(match rule {
            Evidence::Ready(_, t) => Step::Return(Some(t)),
            Evidence::Inject(left, side) => {
                stack.push(Frame::Inject(goal, left));
                Step::Solve(side, true, false, depth - 1)
            }
            Evidence::Counter(grade, domain, body) => {
                let grade = self.request.grade(grade);
                let local = argument_grades(grade, &self.grades);
                let request = Request {
                    erased: grade == Qty::Zero,
                    limit: self.grades.len(),
                    exact: None,
                };
                let consumer = Consumer::Counter {
                    goal,
                    body,
                    depth: depth - 1,
                    grade,
                };
                self.argument(stack, domain, Some(depth - 1), consumer, request, local)
            }
            Evidence::Unpack(level, ty) => {
                let x = self.k.push(Var(self.grades.len() - 1 - level));
                self.grades[level] = Qty::Zero;
                stack.push(Frame::Unpack(goal, level, x));
                Step::Solve(ty, true, false, depth - 1)
            }
            Evidence::Cases(level, l, r) => {
                let x = self.k.push(Var(self.grades.len() - 1 - level));
                let left = self.k.arrow(l, goal)?;
                let right = self.k.arrow(r, goal)?;
                let ty = self.k.push(With(left, right));
                self.grades[level] = Qty::Zero;
                stack.push(Frame::Cases(goal, level, x));
                Step::Solve(ty, true, false, depth - 1)
            }
        })
    }

    fn premise(
        &mut self,
        stack: &mut Vec<Frame>,
        mut plan: Plan,
        goal: Id,
    ) -> Result<Step, String> {
        self.k.tick()?;
        if self.defer(plan.depth) {
            return Ok(Step::Return(None));
        }
        if let Some(ty) = plan.resolve {
            let (decoder, pool) = self.address.as_mut().unwrap();
            let Some(raw) = crate::relational::application(
                self.k,
                self.source,
                goal,
                plan.head,
                (ty, plan.depth),
                &self.domains,
                crate::relational::ApplicationPath::Draw(decoder, pool),
            )?
            else {
                return Ok(Step::Return(None));
            };
            return self.finish(goal, raw);
        }
        if !self.fixed(&mut plan, !self.request.erased)? {
            return Ok(Step::Return(None));
        }
        let Some(need) = plan.current() else {
            if self.duplicate(Target(goal), &plan)? {
                return Ok(Step::Return(None));
            }
            if plan.needs.is_empty() && matches!(self.k.node(plan.head), App(..)) {
                let mut open = false;
                let accepted = Target(goal).observed(
                    self,
                    plan.head,
                    Some(crate::lf::Observation::Scalar(&mut open)),
                )?;
                if open && accepted.is_some() {
                    if let Some((d, _)) = &mut self.address {
                        d.mark_uncovered();
                    }
                }
                return Ok(Step::Return(accepted.map(|_| plan.head)));
            }
            return self.finish(goal, plan.head);
        };
        if matches!(need.argument, super::Argument::Pending(_)) {
            let (Some(depth), Some((d, pool))) = (plan.depth, self.address.as_mut()) else {
                self.blocked = true;
                return Ok(Step::Return(None));
            };
            let result = crate::relational::pending(
                self.k,
                self.source,
                &plan.needs[plan.next..],
                &self.domains,
                depth,
                (d, pool),
            );
            self.k.check_budget()?;
            let Ok(Some(tail)) = result else {
                self.blocked = true;
                return Ok(Step::Return(None));
            };
            self.blocked |= tail.incomplete;
            self.written.extend(tail.written);
            self.limits.object_braces.extend(tail.objects);
            plan.needs = tail.fields.into();
            plan.next = 0;
            return Ok(Step::Apply(plan, goal));
        }
        // A closed linear spine must cover every remaining resource. This
        // necessary condition prunes the selected prefix without changing
        // the order or weights of any alternative at its parent.
        if self.ordinary()
            && plan.depth.is_some()
            && self.request.limit == 0
            && self.request.exact.is_none()
            && stack.iter().all(|frame| matches!(frame, Frame::Close(_)))
            && plan.available.contains(&Qty::One)
            && !self
                .limits
                .support
                .as_ref()
                .is_some_and(|b| b.applies(&plan))
        {
            // Check a new spine once. The decoder uses its remaining
            // support to choose promising inputs for each next slot.
            let support = super::ports::Support::new(self, &plan)?;
            if support.impossible(self.k, &mut self.limits.credit, &plan)? {
                return Ok(Step::Return(None));
            }
            self.limits.support = Some(support);
        }
        let grade = self.request.grade(need.grade);
        let request = plan.request(grade, &self.request);
        let local = argument_grades(grade, &plan.available);
        Ok(self.argument(
            stack,
            need.domain,
            plan.depth,
            Consumer::Apply(plan, goal),
            request,
            local,
        ))
    }

    fn argument(
        &mut self,
        stack: &mut Vec<Frame>,
        domain: Id,
        depth: Option<usize>,
        consumer: Consumer,
        request: Request,
        local: Vec<Qty>,
    ) -> Step {
        stack.push(Frame::Argument(ArgumentGoal {
            consumer,
            domain,
            outer: std::mem::replace(&mut self.request, request),
            saved: std::mem::replace(&mut self.grades, local),
        }));
        Step::Solve(domain, depth.is_some(), false, depth.unwrap_or(0))
    }

    fn finish(&mut self, goal: Id, term: Id) -> Result<Step, String> {
        Ok(Step::Return(Target(goal).probe(self, term)?.map(|_| term)))
    }

    fn resume(
        &mut self,
        stack: &mut Vec<Frame>,
        frame: Frame,
        result: Option<Id>,
    ) -> Result<Step, String> {
        let failed = Step::Return(None);
        Ok(match frame {
            Frame::Close(name) => {
                self.leave(self.domains.len() - 1);
                Step::Return(result.map(|term| self.k.bind(name, term)))
            }
            Frame::Right(pair) => {
                if let Some(left) = result {
                    if let Some((_, rest)) =
                        self.probe(left, Some(pair.left), None, !self.request.erased)?
                    {
                        self.request.exact = Some(rest);
                        let right = Step::Solve(pair.right, true, pair.elim, pair.depth);
                        stack.push(Frame::Join(pair, left));
                        return Ok(right);
                    }
                }
                self.request = pair.original;
                failed
            }
            Frame::Join(pair, left) => {
                self.request = pair.original;
                Step::Return(result.map(|right| self.k.push(Pair(left, right))))
            }
            Frame::Argument(arg) => {
                let checked = match result {
                    Some(term) => Target(arg.domain)
                        .probe(self, term)?
                        .map(|rest| (term, rest)),
                    None => None,
                };
                self.grades = arg.saved;
                self.request = arg.outer;
                let Some((term, rest)) = checked else {
                    return Ok(failed);
                };
                match arg.consumer {
                    Consumer::Apply(mut plan, goal) => {
                        self.supply(&mut plan, term, &rest)?;
                        Step::Apply(plan, goal)
                    }
                    Consumer::Counter {
                        goal,
                        body,
                        depth,
                        grade,
                    } => {
                        let v = self.elaborate(term, arg.domain)?;
                        let instance = self.k.subst(body, v)?;
                        let target = self.k.push(Not(instance));
                        stack.push(Frame::Counter(goal, term, self.grades.clone()));
                        if grade == Qty::One {
                            rest.restrict(&mut self.grades);
                        }
                        Step::Solve(target, true, false, depth)
                    }
                }
            }
            Frame::Inject(goal, left) => {
                let Some(arg) = result else { return Ok(failed) };
                let term = self.k.push(Inj(left, arg));
                self.finish(goal, term)?
            }
            Frame::Counter(goal, arg, original) => {
                self.grades = original;
                let Some(neg) = result else { return Ok(failed) };
                let term = self.k.push(Counter(arg, neg));
                self.finish(goal, term)?
            }
            Frame::Unpack(goal, level, x) => {
                self.grades[level] = if self.request.erased {
                    Qty::Many
                } else {
                    Qty::One
                };
                let Some(h) = result else { return Ok(failed) };
                let term = self.k.push(Unpack(x, h));
                self.finish(goal, term)?
            }
            Frame::Cases(goal, level, x) => {
                self.grades[level] = if self.request.erased {
                    Qty::Many
                } else {
                    Qty::One
                };
                let Some(h) = result else { return Ok(failed) };
                let (l, r) = match self.k.node(h) {
                    Pair(a, b) => (a, b),
                    _ => (self.k.push(Proj(true, h)), self.k.push(Proj(false, h))),
                };
                let term = self.k.push(Cases(x, l, r));
                self.finish(goal, term)?
            }
        })
    }
}

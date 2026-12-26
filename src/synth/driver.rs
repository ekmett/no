//! Explicit control stack for proof search. A failed continuation can
//! request another residual or a distinct witness from its saved cursor.
use super::witness::Witnesses;
use super::{
    Argument, Candidate, Evidence, Id, Intro, Plan, Qty, Request, Search, Target, WitnessGoal,
};
use crate::lf::{BinderName, Node::*, Residual};

enum Step {
    Solve(Id, bool, bool, usize),
    Next(Alternatives),
    Apply(Plan, Id),
    Witness(Box<Witnesses>, Consumer),
    Return(Option<Id>),
}

// Only ordinary search retains alternatives. A paid choice commits
// before its arguments are checked.
struct Alternatives {
    goal: Id,
    intro: bool,
    elim: bool,
    depth: usize,
    atoms: std::vec::IntoIter<Id>,
    evidence: std::vec::IntoIter<Evidence>,
}

struct PairGoal {
    left: Id,
    right: Id,
    original: Request,
    rest: Alternatives,
}

struct ArgumentGoal {
    plan: Plan,
    goal: Id,
    local: Vec<Qty>,
    retry: bool,
}

enum Consumer {
    Apply(Plan, Id),
    Counter {
        goal: Id,
        grade: Qty,
        domain: Id,
        body: Id,
        depth: usize,
    },
}

enum Frame {
    RestoreWatch,
    Close(BinderName),
    Right(Box<PairGoal>),
    Join(Box<PairGoal>, Id, Residual),
    Next(Alternatives),
    Argument(ArgumentGoal, Request, Vec<Qty>),
    Retry(ArgumentGoal, Request),
    Witness(Box<Witnesses>, Consumer),
    Inject(Id, bool),
    Unpack(Id, usize, Id),
    Cases(Id, usize, Id),
    Counter(Id, Id, Vec<Qty>),
}

impl Search<'_> {
    pub(super) fn solve(
        &mut self,
        ty: Id,
        intro: bool,
        elim: bool,
        depth: usize,
    ) -> Result<Option<Id>, String> {
        self.drive(Step::Solve(ty, intro, elim, depth))
    }

    // The indexed eliminator is tried once. Its short premises run
    // with elimination disabled, so this entry cannot nest further.
    pub(super) fn apply(&mut self, plan: Plan, goal: Id) -> Result<Option<Id>, String> {
        self.drive(Step::Apply(plan, goal))
    }

    fn drive(&mut self, mut step: Step) -> Result<Option<Id>, String> {
        let mut stack = Vec::new();
        loop {
            // The deepest proof transition can save a rule alternative,
            // a witness and its consumer. Also cap non-backward descent.
            if self.limits.deeper && stack.len() > 3 * crate::lf::MAX_CHECK_DEPTH {
                self.blocked = true;
                step = Step::Return(None);
            }
            step = match step {
                Step::Solve(ty, intro, elim, depth) => {
                    self.goal(&mut stack, ty, intro, elim, depth)?
                }
                Step::Next(rest) => self.next(&mut stack, rest)?,
                Step::Apply(plan, goal) => {
                    // Indexed elimination runs short premises at a fixed
                    // depth, including pair components inside a premise.
                    if self.limits.watch && plan.depth.is_none() && plan.current().is_some() {
                        self.limits.watch = false;
                        stack.push(Frame::RestoreWatch);
                    }
                    self.premise(&mut stack, plan, goal)?
                }
                Step::Witness(mut choices, accept) => {
                    if let Some((term, rest)) = self.next_witness(&mut choices)? {
                        self.accept(&mut stack, choices, accept, term, &rest)?
                    } else {
                        Step::Return(None)
                    }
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
        if self.trace.is_none() && (!intro || !matches!(self.k.node(goal), Pi(..))) {
            self.projections(&mut atoms)?;
        }
        if !intro {
            if let Some(t) = self.short(goal, &atoms)? {
                return Ok(Step::Return(Some(t)));
            }
            if self.address.as_ref().is_some_and(|(d, _)| d.pending != 0) {
                return Ok(Step::Return(None));
            }
        }
        let introduction = self.introduction(goal);
        if let Some(Intro::Lambda(local, body)) = introduction {
            self.enter(&local);
            stack.push(Frame::Close(local.name));
            return Ok(Step::Solve(body, intro, elim, depth));
        }
        if intro && depth == 0 {
            self.boundary(Target::Proof(goal));
        }
        let mut evidence = if intro && self.trace.is_none() {
            self.evidence(goal, &atoms, depth)?
        } else {
            Vec::new()
        };
        if self.address.is_some() && intro {
            let mut choices = self.plans(Target::Proof(goal), &atoms, depth)?;
            if elim {
                self.eliminate(goal, &mut choices)?;
            }
            let Some(i) = self.select(&choices, &evidence, introduction.as_ref()) else {
                return Ok(Step::Return(None));
            };
            if i < choices.len() {
                let Some(plan) = self.pick(choices.swap_remove(i)) else {
                    return Ok(Step::Return(None));
                };
                return Ok(Step::Apply(plan, goal));
            }
            if i < choices.len() + evidence.len() {
                return self.construct(stack, evidence.swap_remove(i - choices.len()), goal, depth);
            }
        }
        let rest = Alternatives {
            goal,
            intro,
            elim,
            depth,
            atoms: atoms.into_iter(),
            evidence: evidence.into_iter(),
        };
        if let Some(Intro::Pair(left, right)) = introduction {
            stack.push(Frame::Right(Box::new(PairGoal {
                left,
                right,
                original: self.request.clone(),
                rest,
            })));
            return Ok(Step::Solve(left, true, elim, depth));
        }
        self.after_intro(rest)
    }

    fn after_intro(&mut self, rest: Alternatives) -> Result<Step, String> {
        if rest.intro {
            if let Some(term) = self.short(rest.goal, rest.atoms.as_slice())? {
                return Ok(Step::Return(Some(term)));
            }
        }
        Ok(if self.trace.is_some() {
            Step::Return(None)
        } else {
            Step::Next(rest)
        })
    }

    fn next(&mut self, stack: &mut Vec<Frame>, mut rest: Alternatives) -> Result<Step, String> {
        let goal = rest.goal;
        let depth = rest.depth;
        if let Some(rule) = rest.evidence.next() {
            stack.push(Frame::Next(rest));
            return self.construct(stack, rule, goal, depth);
        }
        if rest.elim {
            rest.elim = false;
            if let Some(term) = self.eliminate(goal, &mut Vec::new())? {
                return Ok(Step::Return(Some(term)));
            }
        }
        for head in rest.atoms.by_ref() {
            if let Some(Candidate::Rule(plan)) = self.plan(Target::Proof(goal), head, depth)? {
                stack.push(Frame::Next(rest));
                return Ok(Step::Apply(plan, goal));
            }
        }
        Ok(Step::Return(None))
    }

    fn construct(
        &mut self,
        stack: &mut Vec<Frame>,
        rule: Evidence,
        goal: Id,
        depth: usize,
    ) -> Result<Step, String> {
        Ok(match rule {
            Evidence::Ready(_, t) => Step::Return(Some(t)),
            Evidence::Inject(left, side) => {
                stack.push(Frame::Inject(goal, left));
                Step::Solve(side, true, false, depth - 1)
            }
            Evidence::Counter(grade, domain, body) => {
                let w = WitnessGoal::new(grade, domain, &self.grades, depth - 1);
                Step::Witness(
                    Box::new(self.witnesses(w)),
                    Consumer::Counter {
                        goal,
                        grade,
                        domain,
                        body,
                        depth,
                    },
                )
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

    fn accept(
        &mut self,
        stack: &mut Vec<Frame>,
        choices: Box<Witnesses>,
        accept: Consumer,
        term: Id,
        rest: &Residual,
    ) -> Result<Step, String> {
        match &accept {
            Consumer::Apply(plan, goal) => {
                let mut next = plan.clone();
                self.supply(&mut next, term, rest)?;
                let step = Step::Apply(next, *goal);
                stack.push(Frame::Witness(choices, accept));
                Ok(step)
            }
            Consumer::Counter {
                goal,
                grade,
                domain,
                body,
                depth,
            } => {
                let v = self.elaborate(term, *domain)?;
                let instance = self.k.subst(*body, v)?;
                let target = self.k.push(Not(instance));
                let frame = Frame::Counter(*goal, term, self.grades.clone());
                if *grade == Qty::One {
                    rest.restrict(&mut self.grades);
                }
                let step = Step::Solve(target, true, false, *depth - 1);
                stack.push(Frame::Witness(choices, accept));
                stack.push(frame);
                Ok(step)
            }
        }
    }

    fn premise(
        &mut self,
        stack: &mut Vec<Frame>,
        mut plan: Plan,
        goal: Id,
    ) -> Result<Step, String> {
        self.k.tick()?;
        if !self.fixed(&mut plan, true)? {
            return Ok(Step::Return(None));
        }
        let Some(need) = plan.current() else {
            return self.finish(goal, plan.head);
        };
        if matches!(need.argument, Argument::Choose(_) | Argument::Fixed(_)) {
            let w = WitnessGoal::new(
                need.grade,
                need.domain,
                &plan.available,
                plan.depth.unwrap_or(0),
            );
            return Ok(Step::Witness(
                Box::new(self.witnesses(w)),
                Consumer::Apply(plan, goal),
            ));
        }
        let (request, later) = plan.request(need.grade, &self.request);
        let mut local = plan.available.clone();
        if need.grade != Qty::One {
            for grade in &mut local {
                if *grade == Qty::One {
                    *grade = Qty::Zero;
                }
            }
        }
        let retry = self.address.is_none() && later && local.contains(&Qty::One);
        Ok(self.argument(
            stack,
            ArgumentGoal {
                plan,
                goal,
                local,
                retry,
            },
            request,
        ))
    }

    fn argument(&mut self, stack: &mut Vec<Frame>, arg: ArgumentGoal, request: Request) -> Step {
        let outer = std::mem::replace(&mut self.request, request);
        let saved = std::mem::replace(&mut self.grades, arg.local.clone());
        let ty = arg.plan.current().unwrap().domain;
        let depth = arg.plan.depth;
        stack.push(Frame::Argument(arg, outer, saved));
        Step::Solve(ty, depth.is_some(), false, depth.unwrap_or(0))
    }

    // Only an ordinary outer rule, after a failed linear continuation.
    // The stack must contain just introductions and the same rule's
    // retries. A witness, a nested goal or a pair retains its own cursor.
    fn impossible(&mut self, stack: &mut Vec<Frame>, arg: &ArgumentGoal) -> Result<bool, String> {
        if self.address.is_some()
            || self.trace.is_some()
            || arg.plan.depth.is_none()
            || self.request.limit != 0
            || self.request.exact.is_some()
            || !self.request.skip.is_empty()
        {
            return Ok(false);
        }
        if let Some(bound) = &self.limits.support {
            if bound.applies(&arg.plan) {
                return bound.impossible(self.k, &mut self.limits.credit, &arg.plan);
            }
        }
        let mut frames = stack
            .iter()
            .enumerate()
            .skip_while(|(_, f)| matches!(f, Frame::Close(_)));
        let Some((outer, Frame::Next(_))) = frames.next() else {
            return Ok(false);
        };
        let mut first = None;
        for (_, frame) in frames {
            let Frame::Retry(previous, _) = frame else {
                return Ok(false);
            };
            first.get_or_insert(previous);
        }
        let first = &first.unwrap_or(arg).plan;
        let bound = super::ports::Support::new(self, first)?;
        let impossible = bound.impossible(self.k, &mut self.limits.credit, first)?;
        self.limits.support = Some(bound);
        if impossible {
            stack.truncate(outer + 1);
        }
        Ok(impossible)
    }

    fn finish(&mut self, goal: Id, term: Id) -> Result<Step, String> {
        Ok(Step::Return(
            Target::Proof(goal).probe(self, term)?.map(|_| term),
        ))
    }

    fn resume(
        &mut self,
        stack: &mut Vec<Frame>,
        frame: Frame,
        result: Option<Id>,
    ) -> Result<Step, String> {
        let failed = Step::Return(None);
        Ok(match frame {
            Frame::RestoreWatch => {
                self.limits.watch = true;
                Step::Return(result)
            }
            Frame::Close(name) => {
                self.leave(self.domains.len() - 1);
                Step::Return(result.map(|term| self.k.bind(name, term)))
            }
            Frame::Right(pair) => {
                if let Some(left) = result {
                    if let Some((_, rest)) = self.probe(left, Some(pair.left), None, true)? {
                        self.request.exact = Some(rest.clone());
                        let right = Step::Solve(pair.right, true, pair.rest.elim, pair.rest.depth);
                        stack.push(Frame::Join(pair, left, rest));
                        return Ok(right);
                    }
                }
                self.request = pair.original;
                if self.address.is_some() {
                    failed
                } else {
                    self.after_intro(pair.rest)?
                }
            }
            Frame::Join(pair, left, rest) => {
                self.request.exact = pair.original.exact.clone();
                if let Some(right) = result {
                    self.request = pair.original;
                    Step::Return(Some(self.k.push(Pair(left, right))))
                } else if self.address.is_none()
                    && pair.original.limit != 0
                    && pair.original.exact.is_none()
                {
                    self.request.skip.push(rest);
                    let next = Step::Solve(pair.left, true, pair.rest.elim, pair.rest.depth);
                    stack.push(Frame::Right(pair));
                    next
                } else {
                    self.request = pair.original;
                    if self.address.is_some() {
                        failed
                    } else {
                        self.after_intro(pair.rest)?
                    }
                }
            }
            Frame::Next(rest) => {
                if result.is_some() {
                    Step::Return(result)
                } else {
                    Step::Next(rest)
                }
            }
            Frame::Witness(choices, consumer) => {
                if result.is_some() {
                    Step::Return(result)
                } else {
                    Step::Witness(choices, consumer)
                }
            }
            Frame::Retry(arg, request) => {
                if result.is_some() {
                    Step::Return(result)
                } else {
                    self.argument(stack, arg, request)
                }
            }
            Frame::Argument(mut arg, outer, saved) => {
                self.grades = saved;
                let mut request = std::mem::replace(&mut self.request, outer);
                let Some(term) = result else {
                    return Ok(failed);
                };
                let ty = arg.plan.current().unwrap().domain;
                let Some((_, rest)) = self.probe(term, Some(ty), Some(&arg.local), true)? else {
                    return Ok(failed);
                };
                if arg.retry {
                    // A first competing residual establishes actual
                    // contention. With no second choice, spend nothing.
                    if request.skip.len() == 1 && self.impossible(stack, &arg)? {
                        return Ok(failed);
                    }
                    let mut next = arg.plan.clone();
                    self.supply(&mut next, term, &rest)?;
                    if !request.skip.is_empty() {
                        if let Some(bound) = &self.limits.support {
                            if bound.applies(&next)
                                && bound.impossible(self.k, &mut self.limits.credit, &next)?
                            {
                                request.skip.push(rest);
                                return Ok(self.argument(stack, arg, request));
                            }
                        }
                    }
                    request.skip.push(rest);
                    let step = Step::Apply(next, arg.goal);
                    stack.push(Frame::Retry(arg, request));
                    step
                } else {
                    self.supply(&mut arg.plan, term, &rest)?;
                    Step::Apply(arg.plan, arg.goal)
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
                self.grades[level] = Qty::One;
                let Some(h) = result else { return Ok(failed) };
                let term = self.k.push(Unpack(x, h));
                self.finish(goal, term)?
            }
            Frame::Cases(goal, level, x) => {
                self.grades[level] = Qty::One;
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

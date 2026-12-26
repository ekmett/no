//! Enumerate checked arguments when their values affect a continuation.
//! The grade, matching, application and substitution rules are shared
//! with proof search. Here equal residuals cannot identify two witnesses.
use super::{Intro, Local, Plan, Search, Target, WitnessGoal};
use crate::lf::{Id, Node::Pair, Residual};
use crate::usage::Qty;

enum Rule {
    Apply(Plan),
    Introduce(Intro),
}

#[derive(Clone)]
enum Resume {
    Apply(Plan),
    Close(Local),
    Right(Id),
    Join(Id),
}

#[derive(Clone)]
struct Frame {
    goal: WitnessGoal,
    resume: Resume,
}

enum Step {
    Choose(WitnessGoal, Vec<Rule>),
    Apply(WitnessGoal, Plan),
    Check(WitnessGoal, Id),
}

impl Search<'_> {
    // A branch retains only unfinished ancestors. Completing an argument
    // pops its frame before entering its sibling. A saved alternative also
    // owns its lexical prefix through the pending Close frames.
    pub(super) fn witnesses(
        &mut self,
        mut goal: WitnessGoal,
        mut accept: impl FnMut(&mut Self, Id, Residual) -> Result<Option<Id>, String>,
    ) -> Result<Option<Id>, String> {
        let level = self.domains.len();
        // Try shallow terms before recursive detours. A decoded address
        // instead commits to one path through the full tree.
        let bound = goal.depth;
        let start = if self.address.is_some() { bound } else { 0 };
        for height in start..=bound {
            goal.depth = height;
            let result = self.drive(goal.clone(), &mut accept);
            self.leave(level);
            if let Some(answer) = result? {
                return Ok(Some(answer));
            }
        }
        Ok(None)
    }

    fn drive(
        &mut self,
        goal: WitnessGoal,
        mut accept: impl FnMut(&mut Self, Id, Residual) -> Result<Option<Id>, String>,
    ) -> Result<Option<Id>, String> {
        let level = self.domains.len();
        let mut branch: Vec<Frame> = Vec::new();
        let mut pending = Vec::new();
        // An earlier pass already tested every shallower term. Crossing
        // the last permitted backward edge in any child fixes the height.
        let mut reached = goal.depth == 0 || self.address.is_some();
        let mut step = self.expand(goal)?;
        loop {
            loop {
                self.k.tick()?;
                step = match step {
                    Step::Choose(goal, mut choices) => {
                        let Some(rule) = choices.pop() else { break };
                        if !choices.is_empty() {
                            pending.push((
                                branch.clone(),
                                Step::Choose(goal.clone(), choices),
                                reached,
                            ));
                        }
                        match rule {
                            Rule::Apply(plan) => {
                                reached |= plan.depth == Some(0);
                                Step::Apply(goal, plan)
                            }
                            Rule::Introduce(Intro::Lambda(local, body)) => {
                                self.enter(&local);
                                let mut child = goal.clone();
                                child.ty = body;
                                child
                                    .grades
                                    .push(if goal.live { local.grade } else { Qty::Many });
                                branch.push(Frame {
                                    goal,
                                    resume: Resume::Close(local),
                                });
                                self.expand(child)?
                            }
                            Rule::Introduce(Intro::Pair(left, right)) => {
                                let mut child = goal.clone();
                                child.ty = left;
                                branch.push(Frame {
                                    goal,
                                    resume: Resume::Right(right),
                                });
                                self.expand(child)?
                            }
                        }
                    }
                    Step::Apply(goal, mut plan) => {
                        if !self.fixed(&mut plan, goal.live)? {
                            break;
                        }
                        if let Some(need) = plan.current() {
                            let child = goal.argument(&plan, need);
                            branch.push(Frame {
                                goal,
                                resume: Resume::Apply(plan),
                            });
                            self.expand(child)?
                        } else {
                            Step::Check(goal, plan.head)
                        }
                    }
                    Step::Check(goal, term) => {
                        let Some(rest) = Target::Witness(&goal).probe(self, term)? else {
                            break;
                        };
                        let Some(Frame {
                            goal: parent,
                            resume,
                        }) = branch.pop()
                        else {
                            if !reached {
                                break;
                            }
                            if let Some(answer) = accept(self, term, rest)? {
                                return Ok(Some(answer));
                            }
                            break;
                        };
                        match resume {
                            Resume::Apply(mut plan) => {
                                self.supply(&mut plan, term, &rest)?;
                                Step::Apply(parent, plan)
                            }
                            Resume::Close(local) => {
                                self.leave(parent.grades.len());
                                Step::Check(parent, self.k.lambda(local.name, term))
                            }
                            Resume::Right(right) => {
                                let mut child = parent.clone();
                                child.ty = right;
                                child.request.exact = Some(rest);
                                branch.push(Frame {
                                    goal: parent,
                                    resume: Resume::Join(term),
                                });
                                self.expand(child)?
                            }
                            Resume::Join(left) => {
                                Step::Check(parent, self.k.push(Pair(left, term)))
                            }
                        }
                    }
                };
            }
            let Some((saved, next, height)) = pending.pop() else {
                return Ok(None);
            };
            self.leave(level);
            for frame in &saved {
                if let Resume::Close(local) = &frame.resume {
                    self.enter(local);
                }
            }
            branch = saved;
            step = next;
            reached = height;
        }
    }

    fn expand(&mut self, goal: WitnessGoal) -> Result<Step, String> {
        let mut atoms = Self::values(self.k, &goal.grades, self.source.objects);
        self.projections(&mut atoms)?;
        let mut plans = self.plans(Target::Witness(&goal), &atoms, goal.depth)?;
        let shape = self.k.whnf(goal.ty)?;
        let intro = self.introduction(shape);
        let rules = if self.address.is_some() {
            match self.select(&plans, &[], intro.as_ref()) {
                None => Vec::new(),
                Some(i) if i < plans.len() => vec![Rule::Apply(plans.swap_remove(i))],
                Some(_) => vec![Rule::Introduce(intro.unwrap())],
            }
        } else {
            plans
                .into_iter()
                .map(Rule::Apply)
                .chain(intro.map(Rule::Introduce))
                .rev()
                .collect()
        };
        Ok(Step::Choose(goal, rules))
    }
}

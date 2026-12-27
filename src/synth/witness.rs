//! A dependent witness carries its actual term into the consumer. Its
//! resource residual alone cannot distinguish two different substitutions.
use super::{Intro, Local, Plan, Search, Target, WitnessGoal};
use crate::lf::{Id, Node::Pair, Residual};
use crate::usage::Qty;

enum Resume {
    Apply(Plan),
    Close(Local),
    Right(Id),
    Join(Id),
}

enum Step {
    Choose(WitnessGoal),
    Apply(WitnessGoal, Plan),
    Check(WitnessGoal, Id),
}

impl Search<'_> {
    pub(super) fn witness(&mut self, goal: WitnessGoal) -> Result<Option<(Id, Residual)>, String> {
        let level = self.domains.len();
        let mut branch: Vec<(WitnessGoal, Resume)> = Vec::new();
        let mut step = Step::Choose(goal);
        loop {
            self.k.tick()?;
            if self.limits.deeper && branch.len() > crate::lf::MAX_CHECK_DEPTH {
                self.blocked = true;
                break;
            }
            step = match step {
                Step::Choose(goal) => {
                    if goal.depth == 0 {
                        self.boundary(Target::Witness(&goal));
                    }
                    let mut atoms = Self::values(self.k, &goal.grades, self.source.objects);
                    self.projections(&mut atoms)?;
                    let mut plans =
                        self.plans(Target::Witness(&goal), &atoms, goal.depth, false)?;
                    let shape = self.k.whnf(goal.ty)?;
                    let intro = self.introduction(shape);
                    let Some(i) = self.select(&plans, &[], intro.as_ref()) else {
                        break;
                    };
                    if i < plans.len() {
                        let Some(plan) = self.pick(plans.swap_remove(i), Target::Witness(&goal))?
                        else {
                            break;
                        };
                        Step::Apply(goal, plan)
                    } else {
                        let mut child = goal.clone();
                        let resume = match intro.unwrap() {
                            Intro::Lambda(local, body) => {
                                self.enter(&local);
                                child.ty = body;
                                child
                                    .grades
                                    .push(if goal.live { local.grade } else { Qty::Many });
                                Resume::Close(local)
                            }
                            Intro::Pair(left, right) => {
                                child.ty = left;
                                Resume::Right(right)
                            }
                        };
                        branch.push((goal, resume));
                        Step::Choose(child)
                    }
                }
                Step::Apply(goal, mut plan) => {
                    if !self.fixed(&mut plan, goal.live)? {
                        break;
                    }
                    if let Some(need) = plan.current() {
                        let child = goal.argument(&plan, need);
                        branch.push((goal, Resume::Apply(plan)));
                        Step::Choose(child)
                    } else {
                        if self.duplicate(Target::Witness(&goal), &plan)? {
                            break;
                        }
                        Step::Check(goal, plan.head)
                    }
                }
                Step::Check(goal, term) => {
                    let Some(rest) = Target::Witness(&goal).probe(self, term)? else {
                        break;
                    };
                    let Some((parent, resume)) = branch.pop() else {
                        return Ok(Some((term, rest)));
                    };
                    match resume {
                        Resume::Apply(mut plan) => {
                            self.supply(&mut plan, term, &rest)?;
                            Step::Apply(parent, plan)
                        }
                        Resume::Close(local) => {
                            self.leave(parent.grades.len());
                            Step::Check(parent, self.k.bind(local.name, term))
                        }
                        Resume::Right(right) => {
                            let mut child = parent.clone();
                            child.ty = right;
                            child.request.exact = Some(rest);
                            branch.push((parent, Resume::Join(term)));
                            Step::Choose(child)
                        }
                        Resume::Join(left) => Step::Check(parent, self.k.push(Pair(left, term))),
                    }
                }
            };
        }
        self.leave(level);
        Ok(None)
    }
}

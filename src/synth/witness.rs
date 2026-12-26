//! Enumerate checked arguments when their values affect a continuation.
//! The grade, matching, application and substitution rules are shared
//! with proof search. Here equal residuals cannot identify two witnesses.
use super::{Candidate, Intro, Local, Plan, Search, Target, WitnessGoal};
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

// Suspend traversal while the proof driver checks the continuation.
// At a yield the branch is empty. Pending alternatives carry the Close
// frames needed to reconstruct lexical scope before another candidate.
pub(super) struct Witnesses {
    goal: WitnessGoal,
    level: usize,
    heights: std::ops::RangeInclusive<usize>,
    pending: Vec<(Vec<Frame>, Step, bool)>,
}

impl Search<'_> {
    pub(super) fn witnesses(&self, goal: WitnessGoal) -> Witnesses {
        let first = if self.address.is_some() {
            goal.depth
        } else {
            0
        };
        Witnesses {
            heights: first..=goal.depth,
            goal,
            level: self.domains.len(),
            pending: Vec::new(),
        }
    }

    pub(super) fn next_witness(
        &mut self,
        cursor: &mut Witnesses,
    ) -> Result<Option<(Id, Residual)>, String> {
        loop {
            self.leave(cursor.level);
            let (mut branch, mut step, mut reached) = if let Some(saved) = cursor.pending.pop() {
                for frame in &saved.0 {
                    if let Resume::Close(local) = &frame.resume {
                        self.enter(local);
                    }
                }
                saved
            } else {
                let Some(height) = cursor.heights.next() else {
                    return Ok(None);
                };
                let mut goal = cursor.goal.clone();
                goal.depth = height;
                (
                    Vec::new(),
                    self.expand(goal, cursor.heights.is_empty())?,
                    height == 0 || self.address.is_some(),
                )
            };
            loop {
                self.k.tick()?;
                if self.limits.deeper && branch.len() > crate::lf::MAX_CHECK_DEPTH {
                    self.blocked = true;
                    break;
                }
                step = match step {
                    Step::Choose(goal, mut choices) => {
                        let Some(rule) = choices.pop() else { break };
                        if !choices.is_empty() {
                            // Beyond the original search, pay for each saved frame.
                            // The enclosing step already paid for the choice itself.
                            if self.limits.deeper {
                                for _ in &branch {
                                    self.k.tick()?;
                                }
                            }
                            cursor.pending.push((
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
                                self.expand(child, cursor.heights.is_empty())?
                            }
                            Rule::Introduce(Intro::Pair(left, right)) => {
                                let mut child = goal.clone();
                                child.ty = left;
                                branch.push(Frame {
                                    goal,
                                    resume: Resume::Right(right),
                                });
                                self.expand(child, cursor.heights.is_empty())?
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
                            self.expand(child, cursor.heights.is_empty())?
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
                            return Ok(Some((term, rest)));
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
                                self.expand(child, cursor.heights.is_empty())?
                            }
                            Resume::Join(left) => {
                                Step::Check(parent, self.k.push(Pair(left, term)))
                            }
                        }
                    }
                };
            }
        }
    }

    fn expand(&mut self, goal: WitnessGoal, last: bool) -> Result<Step, String> {
        // A shallower pass is not the frontier of the whole search.
        if last && goal.depth == 0 {
            self.boundary(Target::Witness(&goal));
        }
        let mut atoms = Self::values(self.k, &goal.grades, self.source.objects);
        self.projections(&mut atoms)?;
        let mut plans = self.plans(Target::Witness(&goal), &atoms, goal.depth)?;
        let shape = self.k.whnf(goal.ty)?;
        let intro = self.introduction(shape);
        let rules = if self.address.is_some() {
            match self.select(&plans, &[], intro.as_ref()) {
                None => Vec::new(),
                Some(i) if i < plans.len() => self
                    .pick(plans.swap_remove(i))
                    .into_iter()
                    .map(Rule::Apply)
                    .collect(),
                Some(_) => vec![Rule::Introduce(intro.unwrap())],
            }
        } else {
            let mut rules = Vec::new();
            for choice in plans {
                match choice {
                    Candidate::Rule(plan) => rules.push(Rule::Apply(plan)),
                    Candidate::Inferred { operands, .. } => {
                        // Every checked term is one backward step, even
                        // when another term leaves the same residual.
                        rules.extend(operands.into_iter().map(|t| {
                            Rule::Apply(Plan::new(t, Vec::new(), Vec::new(), Some(goal.depth - 1)))
                        }));
                    }
                }
            }
            rules.extend(intro.map(Rule::Introduce));
            rules.reverse();
            rules
        };
        Ok(Step::Choose(goal, rules))
    }
}

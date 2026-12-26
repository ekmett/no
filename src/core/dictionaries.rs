//! Postpone class lookup until ordinary LF inference has seen the whole
//! term. Each omitted dictionary captures the givens at its own depth.
use super::{Binder, Elab, Id, Qty, Var};

#[derive(Clone, Copy)]
struct Goal {
    class: Id,
    carrier: Id,
    outer: Option<usize>,
}

#[derive(Default)]
pub(super) struct Dictionaries {
    // Persistent stack. Retaining a scope costs one index per request.
    locals: Vec<(usize, Goal)>,
    pub(super) current: Option<usize>,
    requests: Vec<(Id, Goal)>,
}

impl Dictionaries {
    pub(super) fn pending(&self) -> usize {
        self.requests.len()
    }

    // The checker revisits local definitions after generalization
    // has inserted a prefix of erased parameters.
    pub(super) fn levels(&self, mut next: Option<usize>, prefix: usize) -> Vec<usize> {
        let mut levels = Vec::new();
        while let Some(i) = next {
            let (level, given) = self.locals[i];
            levels.push(prefix + level);
            next = given.outer;
        }
        levels
    }
}

impl Elab<'_> {
    fn dictionary(&mut self, q: Qty, dom: Id) -> Result<Option<Goal>, String> {
        if q != Qty::Many || !self.k.has_classes() {
            return Ok(None);
        }
        Ok(self.k.class_goal(dom)?.map(|(class, carrier)| Goal {
            class,
            carrier,
            outer: self.dictionaries.current,
        }))
    }

    pub(super) fn enter(&mut self, q: Qty, dom: Id, vis: Binder) -> Result<(), String> {
        if vis == Binder::Implicit {
            if let Some(goal) = self.dictionary(q, dom)? {
                self.dictionaries.current = Some(self.dictionaries.locals.len());
                self.dictionaries.locals.push((self.locals.len(), goal));
            }
        }
        self.locals.push(dom);
        Ok(())
    }

    pub(super) fn request_dictionary(&mut self, hole: Id, q: Qty, dom: Id) -> Result<(), String> {
        if let Some(goal) = self.dictionary(q, dom)? {
            self.dictionaries.requests.push((hole, goal));
        }
        Ok(())
    }

    pub(super) fn reject_dictionary(&mut self, q: Qty, dom: Id) -> Result<(), String> {
        if let Some(goal) = self.dictionary(q, dom)? {
            return Err(format!(
                "cannot supply an explicit dictionary for {}",
                self.k.render(goal.class, 1)
            ));
        }
        Ok(())
    }

    fn evidence(&mut self, goal: Goal, depth: usize, carrier: Id) -> Result<Id, String> {
        // A given stands for a parameter of an abstract type. A lambda
        // over a concrete dictionary may never change its implementation.
        let head = self.k.whnf(carrier)?;
        let mut found = None;
        let mut next = if matches!(self.k.node(head), Var(_)) {
            goal.outer
        } else {
            None
        };
        while let Some(i) = next {
            self.k.tick()?;
            let (level, given) = self.dictionaries.locals[i];
            next = given.outer;
            if given.class != goal.class {
                continue;
            }
            let ty = self.copy(given.carrier, level, depth, None, false)?;
            if !self.k.fixed_under(ty, depth) {
                return Err(format!(
                    "cannot infer local carrier for {}",
                    self.k.render(goal.class, 1)
                ));
            }
            if self.k.equal_at(ty, carrier, depth)? && found.replace(level).is_some() {
                return Err(format!(
                    "ambiguous local instances for {}",
                    self.k.render(goal.class, 1)
                ));
            }
        }
        if let Some(level) = found {
            return Ok(self.k.push(Var(depth - 1 - level)));
        }
        self.k
            .instance(goal.class, carrier, self.names)?
            .ok_or_else(|| {
                format!(
                    "no instance for {} {}",
                    self.k.render(goal.class, 1),
                    self.k.render(carrier, 4)
                )
            })
    }

    pub(super) fn resolve_dictionaries(
        &mut self,
        first: usize,
        required: bool,
    ) -> Result<(), String> {
        let mut keep = first;
        for i in first..self.dictionaries.requests.len() {
            let (hole, goal) = self.dictionaries.requests[i];
            let depth = self.holes[&hole].depth;
            let carrier = self.copy(goal.carrier, depth, depth, None, false)?;
            if !self.k.fixed_under(carrier, depth) {
                if required {
                    return Err(format!(
                        "cannot infer carrier for {}",
                        self.k.render(goal.class, 1)
                    ));
                }
                self.dictionaries.requests[keep] = (hole, goal);
                keep += 1;
                continue;
            }
            let value = self.evidence(goal, depth, carrier)?;
            let arg = self.copy(hole, depth, depth, None, false)?;
            // Ordinary dependent matching may have equated two holes
            // or already forced a particular dictionary. It cannot
            // select an alternative implementation.
            if self.holes.contains_key(&arg) {
                let before = self.solved;
                self.bind(arg, value, depth)?;
                self.retry(before)?;
            } else if arg != value
                && !matches!((self.k.node(arg),self.k.node(value)),
                (Var(i),Var(j)) if i == j)
            {
                return Err(format!(
                    "noncanonical dictionary for {}",
                    self.k.render(goal.class, 1)
                ));
            }
        }
        self.dictionaries.requests.truncate(keep);
        Ok(())
    }
}

#[test]
fn forced_argument_still_needs_the_unique_local() -> Result<(), String> {
    use super::{App, HashSet, Kernel, TYPE};
    use crate::lf_parse::Parser;
    let mut k = Kernel::new(100_000);
    Parser::new("%class pointed a where\n  point : a\n")?.run(&mut k, false)?;
    let class = k.lookup("pointed")?;
    let written = HashSet::new();
    // Outer carrier, its implicit dictionary, then an explicit parameter
    // with exactly the same type. Only the former may solve an obligation.
    for forced in [None, Some(1), Some(0)] {
        let mut e = Elab::new(&mut k, &written, &[TYPE], None);
        let carrier = e.k.push(Var(0));
        let dom = e.k.push(App(class, carrier));
        e.enter(Qty::Many, dom, Binder::Implicit)?;
        let later = e.k.weaken(dom, 1)?;
        e.enter(Qty::Many, later, Binder::Arrow)?;
        let wanted = e.k.weaken(dom, 2)?;
        let hole = e.fresh(class, 1);
        e.request_dictionary(hole, Qty::Many, wanted)?;
        if let Some(i) = forced {
            let arg = e.k.push(Var(i));
            e.constrain(hole, arg, 3)?;
        }
        let result = e.resolve_dictionaries(0, true);
        if forced == Some(0) {
            assert!(result.unwrap_err().contains("noncanonical"));
        } else {
            result?;
            let arg = e.copy(hole, 3, 3, None, true)?;
            assert!(matches!(e.k.node(arg), Var(1)));
        }
    }
    Ok(())
}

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

    // A given's domain lives immediately before its binder. Preserve that
    // level both during ordinary descent and while resuming an open goal.
    pub(super) fn give(&mut self, level: usize, dom: Id) -> Result<(), String> {
        if let Some(goal) = self.dictionary(Qty::Many, dom)? {
            self.dictionaries.current = Some(self.dictionaries.locals.len());
            self.dictionaries.locals.push((level, goal));
        }
        Ok(())
    }

    pub(super) fn enter(&mut self, q: Qty, dom: Id, vis: Binder) -> Result<(), String> {
        if vis == Binder::Implicit && q == Qty::Many {
            self.give(self.locals.len(), dom)?;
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

    // Enumerate spellable carriers for discovery only. Local givens
    // have exactly the same lexical levels and ambiguity rules as replay.
    // Aliases share evidence but can yield distinct checked graphs.
    pub(super) fn carriers(&mut self, classes: &[Id], depth: usize) -> Result<Vec<Id>, String> {
        let scope = self.names.ok_or("missing class scope")?;
        let mut types = self.k.visible_types(scope)?;
        if self.dictionaries.current.is_some() {
            for (i, &ty) in self.locals.iter().rev().enumerate() {
                self.k.tick()?;
                if ty == super::TYPE {
                    types.push(self.k.push(Var(i)));
                }
            }
        }
        let mut choices = Vec::new();
        'candidate: for ty in types {
            self.k.tick()?;
            let carrier = self.k.whnf(ty)?;
            if !matches!(self.k.node(carrier), super::Const | Var(_)) {
                continue;
            }
            for &class in classes {
                self.k.tick()?;
                let goal = Goal {
                    class,
                    carrier,
                    outer: self.dictionaries.current,
                };
                if self.evidence(goal, depth, carrier).is_err() {
                    self.k.check_budget()?;
                    continue 'candidate;
                }
            }
            choices.push(ty);
        }
        Ok(choices)
    }

    // A missing instance for a fixed carrier rules out every completion
    // of the remaining premises. Never bind the holes here. An unresolved
    // carrier can still be determined by one of the explicit operands.
    pub(super) fn check_dictionaries(&mut self) -> Result<(), String> {
        for i in 0..self.dictionaries.requests.len() {
            let (hole, goal) = self.dictionaries.requests[i];
            let depth = self.holes[&hole].depth;
            let carrier = self.copy(goal.carrier, depth, depth, None, false)?;
            if self.k.fixed_under(carrier, depth) {
                let head = self.k.whnf(carrier)?;
                self.evidence(goal, depth, head)?;
            }
        }
        Ok(())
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
            } else if !self.k.equal_at(arg, value, depth)? {
                return Err(format!(
                    "noncanonical dictionary for {}",
                    self.k.render(goal.class, 1)
                ));
            } else if arg != value && self.k.is_instance(value) {
                // Matching may have unfolded a global to its constructor.
                // Keep the selected declaration in the final LF graph.
                self.bind(hole, value, depth)?;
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

#[test]
fn forced_global_keeps_its_declaration() -> Result<(), String> {
    use super::{App, HashSet, Kernel, TYPE};
    use crate::lf_parse::Parser;
    let mut k = Kernel::new(200_000);
    Parser::new(
        r#"
        color : type
        red : color
        blue : color
        %class pointed a where
          point : a
        %instance pointed color where
          point = red
        seen : {0 a : type}, [pointed a]. a -> type
        one : {0 a : type}, [pointed a], 0 x : a. seen x
        %check (x => one x) : 0 x : color. seen x
        "#,
    )?
    .run(&mut k, false)?;
    let class = k.lookup("pointed")?;
    let carrier = k.lookup("color")?;
    let dom = k.push(App(class, carrier));
    let selected = k.canonical_instance(class, carrier)?.unwrap();
    let expanded = k.whnf(selected)?;
    assert_ne!(expanded, selected);
    let written = HashSet::new();
    let ctor = k.class_constructor(class).unwrap();
    let at = k.push(App(ctor, carrier));
    let different = k.push(App(at, k.lookup("blue")?));
    for arg in [selected, expanded, different] {
        let mut e = Elab::new(&mut k, &written, &[TYPE], None);
        let hole = e.fresh(class, 1);
        e.constrain(hole, arg, 1)?;
        if arg == different {
            e.request_dictionary(hole, Qty::Many, dom)?;
            assert!(e
                .resolve_dictionaries(0, true)
                .unwrap_err()
                .contains("noncanonical"));
            continue;
        }
        let old = e.holes[&hole].solution;
        assert_eq!(e.solved, 1);
        let mut m = super::Matcher(e, Vec::new());
        m.attempt(|m| {
            m.0.request_dictionary(hole, Qty::Many, dom)?;
            m.0.resolve_dictionaries(0, true)?;
            assert_eq!(m.0.copy(hole, 1, 1, None, true)?, selected);
            assert_eq!(m.0.solved, 1);
            Ok(None::<()>)
        })?;
        assert_eq!(m.0.holes[&hole].solution, old);
        assert_eq!(m.0.solved, 1);
    }
    Ok(())
}

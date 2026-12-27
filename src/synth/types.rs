//! A free erased type is another choice on the current address. A layer
//! contains exactly the terms with that many connective nodes. Every
//! constructor pays once, even across multiple parameters of the head.
use super::{Binder, Hypotheses, Id, Plan, Premises, Qty, Search, SpineSet, Target, TYPE};
use crate::lf::Node::*;

#[derive(Clone, Copy)]
pub(super) struct Origin {
    pub head: Id,
    pub ty: Id,
    pub height: Option<usize>,
}

#[derive(Clone)]
pub(super) struct Overlap {
    origin: Option<Origin>,
    short: Vec<Id>,
}

pub(super) struct Open {
    pub carriers: Option<Vec<Id>>,
    pub origin: Option<Origin>,
    pub ty: Id,
    pub goal: Id,
    pub available: Vec<Qty>,
    pub prefix: Vec<Id>,
    pub remaining: usize,
}

enum Build {
    Draw(usize),
    Negate,
    Pair,
    Arrow(Qty),
}

impl Search<'_> {
    fn type_choice(&mut self, remaining: &mut usize) -> Result<Option<Id>, String> {
        let (d, pool) = self.address.as_mut().unwrap();
        let mut size = 0;
        loop {
            self.k.tick()?;
            match d.uniform(2, pool) {
                Some(0) => break,
                Some(_) if size < *remaining => size += 1,
                Some(_) => {
                    // Larger terms and forms outside this grammar (e.g.
                    // indexed applications) remain an open obligation.
                    d.unresolved();
                    return Ok(None);
                }
                None => return Ok(None),
            }
        }
        *remaining -= size;
        let mut atoms = self.k.visible_types(self.source.scope)?;
        for (i, &dom) in self.domains.iter().rev().enumerate() {
            self.k.tick()?;
            if dom == TYPE {
                atoms.push(self.k.push(Var(i)));
            }
        }
        let mut todo = vec![Build::Draw(size)];
        let mut terms = Vec::new();
        while let Some(step) = todo.pop() {
            self.k.tick()?;
            match step {
                Build::Draw(0) => {
                    let Some(i) = d.uniform(atoms.len(), pool) else {
                        return Ok(None);
                    };
                    terms.push(atoms[i]);
                }
                Build::Draw(n) => match d.uniform(4, pool) {
                    Some(0) => todo.extend([Build::Negate, Build::Draw(n - 1)]),
                    Some(i) => {
                        let Some(left) = d.uniform(n, pool) else {
                            return Ok(None);
                        };
                        let op = match i {
                            1 => Build::Pair,
                            2 => Build::Arrow(Qty::One),
                            _ => Build::Arrow(Qty::Many),
                        };
                        todo.extend([op, Build::Draw(n - 1 - left), Build::Draw(left)]);
                    }
                    None => return Ok(None),
                },
                Build::Negate => {
                    let inner = terms.pop().unwrap();
                    terms.push(self.k.push(Not(inner)));
                }
                Build::Pair | Build::Arrow(_) => {
                    let right = terms.pop().unwrap();
                    let left = terms.pop().unwrap();
                    let node = if let Build::Arrow(q) = step {
                        Pi(q, left, self.k.weaken(right, 1)?, Binder::Arrow)
                    } else {
                        With(left, right)
                    };
                    terms.push(self.k.push(node));
                }
            }
        }
        let ty = terms.pop().unwrap();
        if !self.source.visible(self.k, ty)? || self.probe(ty, Some(TYPE), None, false)?.is_none() {
            return Ok(None);
        }
        Ok(Some(ty))
    }

    pub(super) fn specialize(
        &mut self,
        mut head: Id,
        mut open: Open,
        short: Vec<Id>,
        target: Target<'_>,
    ) -> Result<Option<Plan>, String> {
        let needs = loop {
            let arg = if let Some(choices) = open.carriers.take() {
                let (d, pool) = self.address.as_mut().unwrap();
                let Some(i) = d.uniform(choices.len(), pool) else {
                    return Ok(None);
                };
                choices[i]
            } else {
                let Some(ty) = self.type_choice(&mut open.remaining)? else {
                    return Ok(None);
                };
                ty
            };
            for ty_arg in open.prefix.drain(..).chain(std::iter::once(arg)) {
                let ty = self.k.whnf(open.ty)?;
                let Pi(Qty::Zero, TYPE, body, Binder::Implicit) = self.k.node(ty) else {
                    return Err("lost erased type binder".into());
                };
                if !self.source.visible(self.k, ty_arg)? {
                    self.blocked = true;
                    return Ok(None);
                }
                head = self.k.push(App(head, ty_arg));
                self.written.insert(head);
                open.ty = self.k.subst(body, ty_arg)?;
            }
            let result = self.k.whnf(open.ty)?;
            if !matches!(self.k.node(result), Pi(..)) {
                break Vec::new();
            }
            let needs = crate::elab::premises(
                self.k,
                head,
                open.ty,
                open.goal,
                Hypotheses {
                    domains: &self.domains,
                    givens: &self.givens,
                    written: Some(self.written),
                },
                Some(self.source.scope),
            );
            self.k.check_budget()?;
            match needs {
                Ok(Premises::Ready(fields)) => break fields,
                Ok(Premises::OpenType {
                    prefix, carriers, ..
                }) => {
                    open.prefix = prefix;
                    open.carriers = carriers;
                }
                Ok(Premises::NeedsOperands(operands)) => {
                    // A free prefix may precede a determined parameter.
                    // Explicitly supply the former, then infer the latter
                    // from exactly the same checked operands as usual.
                    let mut atoms = Self::values(self.k, &open.available, self.source.objects);
                    self.projections(&mut atoms)?;
                    let terms = self.checked_spines(
                        target,
                        head,
                        &atoms,
                        &operands,
                        &mut SpineSet::default(),
                    )?;
                    if terms.is_empty() {
                        self.blocked = true;
                        return Ok(None);
                    }
                    let (d, pool) = self.address.as_mut().unwrap();
                    let Some(i) = d.uniform(terms.len(), pool) else {
                        return Ok(None);
                    };
                    head = terms[i];
                    break Vec::new();
                }
                // Only implicit dictionaries may remain. In that case
                // there is no backwards premise, but a complete LF
                // application can already be checked at this target.
                Err(_) if target.probe(self, head)?.is_some() => break Vec::new(),
                Err(_) => {
                    self.blocked = true;
                    return Ok(None);
                }
            }
        };
        let mut plan = Plan::new(head, needs, open.available, Some(open.remaining));
        if !short.is_empty() || open.origin.is_some() {
            plan.overlap = Some(Box::new(Overlap {
                origin: open.origin,
                short,
            }));
        }
        Ok(Some(plan))
    }

    // Compare the completed checked graphs, not the syntax chosen for
    // the type or the residual. The ordinary spelling owns a shared proof.
    pub(super) fn duplicate(&mut self, target: Target<'_>, plan: &Plan) -> Result<bool, String> {
        let Some(overlap) = &plan.overlap else {
            return Ok(false);
        };
        let mut seen = SpineSet::checked(self.source.scope);
        if let (Some(origin), Target::Proof(goal)) = (overlap.origin, target) {
            let mut raw = plan.head;
            let mut args = Vec::new();
            while raw != origin.head {
                self.k.tick()?;
                let App(f, x) = self.k.node(raw) else {
                    return Err("lost explicit application head".into());
                };
                if !self.written.contains(&raw) {
                    args.push(x);
                }
                raw = f;
            }
            for x in args.into_iter().rev() {
                raw = self.k.push(App(raw, x));
            }
            let inferred = crate::relational::application(
                self.k,
                self.source,
                goal,
                origin.head,
                (origin.ty, origin.height),
                &self.domains,
                crate::relational::ApplicationPath::Replay(raw),
            );
            self.k.check_budget()?;
            if let Ok(Some(other)) = inferred {
                target.probe_once(self, other, Some(&mut seen))?;
            }
        }
        for &other in &overlap.short {
            target.probe_once(self, other, Some(&mut seen))?;
        }
        Ok(target
            .probe_once(self, plan.head, Some(&mut seen))?
            .is_none())
    }
}

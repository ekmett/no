//! Upper bounds on visible scalar answers. A checked bound belongs to
//! one closed demand in one disposable program. It never licenses a
//! claim about proof multiplicity or changes coverage of subgoals.
use super::{Binder, HashSet, Id, Kernel, Node, Program, Term};
use crate::lf::{MAX_CHECK_DEPTH, TYPE};
use crate::usage::Qty;

const UNKNOWN: &str = "incomplete query coverage in answer enumeration";

impl Program {
    pub fn supports_root(&self, name: &str) -> bool {
        self.support_root.as_deref() == Some(name)
    }

    pub fn excludes_open_result(&self, name: &str, owner: Id) -> bool {
        self.supports_root(name) && self.open_results.contains(&owner)
    }

    // The caller retains owned keys, and must show that the actual
    // census reached every member of this conservative upper bound.
    pub fn bound_answers(
        &mut self,
        k: &mut Kernel,
        objects: &[Id],
        mut include: impl FnMut(&mut Kernel, Id) -> Result<(), String>,
    ) -> Result<bool, String> {
        self.support_root = None;
        if self.open_results.is_empty() {
            return Ok(false);
        }
        let [q] = self.queries.as_slice() else {
            return Err(UNKNOWN.into());
        };
        let Term::Call(name, args) = &q.pattern()[q.root] else {
            return Err(UNKNOWN.into());
        };
        let family = k.lookup(name)?;
        if args.is_empty()
            || !k.inert_constant(family)
            || k.comparison_head(family)
            || self.blocked(name)
            || self.shared_decision(name)
            || self.primitive_proofs(q).is_some()
            || self.fused(name, args.len())
            || self.aggregate(name, args.len()).is_some()
            || self.predicate(name, args.len()).is_some()
            || q.plans().is_some()
        {
            return Err(UNKNOWN.into());
        }
        let start = k.remaining_steps();
        let mut left = start;
        let checked = k.isolated(&mut left, |k| -> Result<(), String> {
            let mut seen = HashSet::new();
            let mut producers = HashSet::new();
            // This is precisely the source of candidate heads used by
            // LF resolution. Invert the whole telescope: a remaining Pi
            // cannot be convertible to a rigid applied family.
            for &id in objects {
                k.tick()?;
                if !seen.insert(id) {
                    continue;
                }
                let mut ty = k.constant_type(id);
                let mut binders = Vec::new();
                loop {
                    ty = k.whnf(ty)?;
                    let Node::Pi(q, dom, rest, vis) = k.node(ty) else {
                        break;
                    };
                    if binders.len() >= MAX_CHECK_DEPTH {
                        return Err(UNKNOWN.into());
                    }
                    binders.push((q, dom, vis));
                    ty = rest;
                }
                if self.open_results.contains(&id) {
                    if !carrier(k, ty, &binders)? && !terminal(k, id, ty, &binders)? {
                        return Err(UNKNOWN.into());
                    }
                } else if k.rigid_head(ty) == Some(family) {
                    // Even a rule with premises contributes its whole
                    // result. Missing or impossible premises can only
                    // make the later reachability check fail closed.
                    if !k.fixed_under(ty, 0) {
                        return Err(UNKNOWN.into());
                    }
                    include(k, ty)?;
                    producers.insert(id);
                } else if k.rigid_head(ty).is_none() {
                    return Err(UNKNOWN.into());
                }
            }
            if producers.is_empty() || !self.open_results.is_subset(&seen) {
                return Err(UNKNOWN.into());
            }
            for ids in self.resolution.values() {
                k.charge(ids.len());
                k.check_budget()?;
                if ids.iter().any(|id| !seen.contains(id)) {
                    return Err(UNKNOWN.into());
                }
            }
            // Include aliases only when they preserve a whole checked
            // declaration. An extracted field needs its own bound.
            for c in &self.clauses {
                k.tick()?;
                if !self.admits(name, args.len(), c) {
                    continue;
                }
                k.charge(c.nodes.len());
                k.check_budget()?;
                let label = c.constructor.as_deref().ok_or(UNKNOWN)?;
                let source = match self.projection(label) {
                    Some(p) if p.steps.is_empty() => &p.source,
                    Some(_) => return Err(UNKNOWN.into()),
                    None => label,
                };
                if !producers.contains(&k.lookup(source)?)
                    || c.nodes.iter().any(|n| matches!(n, Term::Pending))
                {
                    return Err(UNKNOWN.into());
                }
            }
            Ok(())
        });
        k.charge(start - left);
        k.check_budget()?;
        checked?;
        self.support_root = Some(name.clone());
        Ok(true)
    }
}

type Field = (Qty, Id, Binder);

// At a closed, rigid applied goal no variable given can supply the
// dictionary. Coherence requires a canonical instance at a carrier
// reducing to a nullary name, which cannot convert to this application.
fn carrier(k: &mut Kernel, result: Id, fields: &[Field]) -> Result<bool, String> {
    let Node::Var(i) = k.node(result) else {
        return Ok(false);
    };
    let Some(level) = fields.len().checked_sub(i + 1) else {
        return Ok(false);
    };
    if !matches!(fields[level], (Qty::Zero, TYPE, _)) {
        return Ok(false);
    }
    for (j, &(grade, dom, vis)) in fields[level + 1..].iter().enumerate() {
        if grade == Qty::Many && vis == Binder::Implicit {
            if let Some((_, a)) = k.class_goal(dom)? {
                let a = k.whnf(a)?;
                if matches!(k.node(a), Node::Var(n) if n == j) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

// Only a full, checked last-premise projection can contract. The LF
// checker verifies all grades, the result type under every binder,
// and that no discarded argument could consume a linear resource.
// For an instantiated functional result, applying further arguments
// to either side preserves conversion. The census still has to find
// each resulting key through the actual active heads above.
fn terminal(k: &mut Kernel, id: Id, result: Id, fields: &[Field]) -> Result<bool, String> {
    let Some(body) = k.definition(id) else {
        return Ok(false);
    };
    if !matches!(
        fields.last(),
        Some((Qty::One | Qty::Many, _, Binder::Arrow))
    ) {
        return Ok(false);
    }
    let mut head = result;
    while let Node::App(f, _) = k.node(head) {
        k.tick()?;
        head = f;
    }
    if !matches!(k.node(head), Node::Var(_)) {
        return Ok(false);
    }
    let mut projection = k.push(Node::Var(0));
    for _ in fields {
        k.tick()?;
        projection = k.lambda("x".into(), projection);
    }
    if k.check_closed(projection, k.constant_type(id), true)
        .is_err()
    {
        k.check_budget()?;
        return Ok(false);
    }
    k.equal(body, projection)
}

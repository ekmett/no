//! Revisit suspended decisions in the completed signature. Unfolding
//! during clause projection would let temporary numeric handles escape.
use super::{Arithmetic, Binder, Id, Kernel, Node, Program, Term};
use crate::lf::{INT, MAX_CHECK_DEPTH, NAT, TYPE};
use crate::lf_parse::Discovery;
use crate::scope::visible;

// The same eligibility check protects incomplete constructor heads
// and the predicate applications exposed by a transparent definition.
pub(super) fn scalar_spine(k: &mut Kernel, mut t: Id) -> Result<Option<(Id, Vec<Id>)>, String> {
    let mut args = Vec::new();
    while let Node::App(f, x) = k.node(t) {
        args.push(x);
        t = f;
    }
    if !matches!(k.node(t), Node::Const) {
        return Ok(None);
    }
    let mut ty = k.constant_type(t);
    for _ in &args {
        let head = k.whnf(ty)?;
        let Node::Pi(_, domain, body, _) = k.node(head) else {
            return Ok(None);
        };
        if !matches!(k.whnf(domain)?, NAT | INT) {
            return Ok(None);
        }
        ty = body;
    }
    if k.whnf(ty)? != TYPE {
        return Ok(None);
    }
    args.reverse();
    Ok(Some((t, args)))
}

impl Arithmetic<'_> {
    // A partially applied comparison or a transparent name can supply
    // a predicate once the rest of its checked telescope is applied.
    pub fn alias(k: &Kernel, mut t: Id) -> bool {
        while let Node::App(f, _) = k.node(t) {
            t = f;
        }
        k.definition(t).is_some() || k.comparison_head(t)
    }
}

// Follow only references in the checked expression, including when
// its definition lives in a private dependency. Operands retain their
// original syntax, and both children of a conjunction remain obligations.
fn guard(k: &mut Kernel, t: Id, depth: usize) -> Result<Id, String> {
    if depth > MAX_CHECK_DEPTH {
        return Err("arithmetic decision too deep".into());
    }
    k.tick()?;
    let t = if !Arithmetic::decision(k, t)
        && Arithmetic::alias(k, t)
        && scalar_spine(k, t)?.is_some()
    {
        k.whnf(t)?
    } else {
        t
    };
    match k.node(t) {
        Node::With(a, b) => {
            let x = guard(k, a, depth + 1)?;
            let y = guard(k, b, depth + 1)?;
            Ok(if x == a && y == b {
                t
            } else {
                k.push(Node::With(x, y))
            })
        }
        Node::Not(a) => {
            let x = guard(k, a, depth + 1)?;
            Ok(if x == a { t } else { k.push(Node::Not(x)) })
        }
        _ => Ok(t),
    }
}

fn family(k: &mut Kernel, body: Id, arity: usize) -> Result<Id, String> {
    let mut binders = Vec::new();
    let mut t = body;
    while let Node::Lam(name, x) = k.node(t) {
        binders.push(name);
        t = x;
    }
    // A checked definition can supply fewer lambdas than its declared
    // telescope. Apply the residual function to the missing coordinates.
    let missing = arity
        .checked_sub(binders.len())
        .ok_or("extra predicate binder")?;
    if missing > 0 {
        t = k.weaken(t, missing)?;
        let name = k.remember_name("_".into());
        for i in (0..missing).rev() {
            let arg = k.push(Node::Var(i));
            t = k.push(Node::App(t, arg));
            binders.push(name);
        }
    }
    let mut result = guard(k, t, 0)?;
    if (result == t && missing == 0) || !Arithmetic::decision(k, result) {
        return Ok(body);
    }
    for name in binders.into_iter().rev() {
        result = k.push(Node::Lam(name, result));
    }
    Ok(result)
}

fn premises(k: &mut Kernel, ty: Id) -> Result<Id, String> {
    let mut binders = Vec::new();
    let mut t = ty;
    // A plain positive premise still calls its predicate with all of its
    // constructors. Only an existing decide position permits unfolding.
    while let Node::Pi(q, a, b, v) = k.node(t) {
        let domain = if v == Binder::Arrow && Arithmetic::decision(k, a) {
            guard(k, a, 0)?
        } else {
            a
        };
        binders.push((t, q, domain, v, a != domain, b));
        t = b;
    }
    for (old, q, domain, v, changed, body) in binders.into_iter().rev() {
        t = if changed || t != body {
            k.push(Node::Pi(q, domain, t, v))
        } else {
            old
        };
    }
    Ok(t)
}

impl Program {
    // Re-project in the stable search arena. Only the original visible
    // declaration supplies the type or body. Replace a clause in place
    // to preserve alternative order and multiplicity.
    pub(crate) fn resolve_aliases(
        &mut self,
        k: &mut Kernel,
        discovery: Discovery,
    ) -> Result<(), String> {
        for (index, c) in self.clauses.iter_mut().enumerate() {
            let Some(constructor) = &c.constructor else {
                continue;
            };
            if !c.nodes.iter().any(|x| matches!(x, Term::Pending))
                || !visible(&self.scope, &c.label)
            {
                continue;
            }
            let decl = k.lookup(&c.label)?;
            let ty = k.constant_type(decl);
            let mut projected = Program::default();
            if constructor == "decide" {
                let Some(body) = k.definition(decl) else {
                    continue;
                };
                let reduced = family(k, body, c.head.len())?;
                if body == reduced {
                    continue;
                }
                (discovery.lower)(&mut projected, k, &c.label, ty, reduced, c.line);
            } else {
                let reduced = premises(k, ty)?;
                if ty == reduced {
                    continue;
                }
                projected.clause(k, reduced, c.line, &c.label, true)?;
            }
            if let Some(result) = projected.clauses.pop() {
                *c = result;
                self.candidates
                    .retain(|candidate| candidate.clause != index);
                for mut candidate in projected.candidates {
                    candidate.clause = index;
                    self.candidates.push(candidate);
                }
            }
        }
        self.candidates.sort_by_key(|c| c.clause);
        Ok(())
    }
}

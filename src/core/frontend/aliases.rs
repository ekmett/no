//! Revisit suspended decisions in the completed signature. Unfolding
//! during clause projection would let temporary numeric handles escape.
use super::{Arithmetic, Binder, Id, Kernel, Node, Operand, Program, Term};
use crate::lf::{INT, MAX_CHECK_DEPTH, NAT, TYPE};
use crate::lf_parse::Discovery;
use crate::scope::visible;

// Only independent scalar slots can exclude a partially projected head.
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

fn binary(k: &mut Kernel, t: Id, op: Id, a: Id, b: Id, depth: usize) -> Result<(Id, bool), String> {
    let (x, left) = operand(k, a, depth + 1)?;
    let (y, right) = operand(k, b, depth + 1)?;
    if x == a && y == b {
        return Ok((t, left && right));
    }
    let f = k.push(Node::App(op, x));
    Ok((k.push(Node::App(f, y)), left && right))
}

// Keep the lowered syntax and whether the entire operand is arithmetic.
// Even under a primitive operation a neutral eliminator needs its named
// call, so a later premise can pin the missing constructor.
fn operand(k: &mut Kernel, t: Id, depth: usize) -> Result<(Id, bool), String> {
    if depth > MAX_CHECK_DEPTH {
        return Err("arithmetic operand too deep".into());
    }
    k.tick()?;
    match Operand::read(k, t) {
        Some(Operand::Binary(op, _, a, b)) => binary(k, t, op, a, b, depth),
        Some(Operand::Widen(a)) => {
            let (x, numeric) = operand(k, a, depth + 1)?;
            let term = if x == a {
                t
            } else {
                k.push(Node::App(k.of_nat, x))
            };
            Ok((term, numeric))
        }
        None => {
            // Checked helpers can hide a lambda behind further applications.
            // Reduce only the operator, then substitute under the original
            // binders. Normalizing the whole application can fold arithmetic.
            if let Node::App(f, x) = k.node(t) {
                let head = k.whnf(f)?;
                let candidate = match k.node(head) {
                    Node::Lam(_, body) => Some(k.subst(body, x)?),
                    _ if head != f => {
                        let app = k.push(Node::App(head, x));
                        Operand::read(k, app).is_some().then_some(app)
                    }
                    _ => None,
                };
                if let Some(value) = candidate {
                    let (projected, numeric) = operand(k, value, depth + 1)?;
                    return Ok((if numeric { projected } else { t }, numeric));
                }
            }
            if k.fixed_under(t, 0) {
                let value = super::computed::numeral(k, t)?;
                return Ok((value.unwrap_or(t), value.is_some()));
            }
            // A closed child may occur inside an open definition. Resolve
            // it in this stable arena without substituting into the body.
            if let Some((head, mut args)) = Operand::open_application(k, t) {
                if super::computed::signature(k, head, args.len())?.is_some() {
                    let mut changed = false;
                    for x in &mut args {
                        let (y, _) = operand(k, *x, depth + 1)?;
                        changed |= *x != y;
                        *x = y;
                    }
                    if changed {
                        return Ok((
                            args.into_iter().fold(head, |f, x| k.push(Node::App(f, x))),
                            false,
                        ));
                    }
                }
            }
            Ok((t, false))
        }
        _ => Ok((t, true)),
    }
}

// Follow only references in the checked expression, including when
// its definition lives in a private dependency. Both children of a
// conjunction remain obligations.
fn guard(k: &mut Kernel, t: Id, depth: usize) -> Result<Id, String> {
    if depth > MAX_CHECK_DEPTH {
        return Err("arithmetic decision too deep".into());
    }
    k.tick()?;
    let t = if !Arithmetic::decision(k, t) && Arithmetic::alias(k, t) {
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
        Node::App(f, b) => {
            let Node::App(op, a) = k.node(f) else {
                return Ok(t);
            };
            if !k.comparison_head(op) {
                return Ok(t);
            }
            Ok(binary(k, t, op, a, b, depth)?.0)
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

pub(super) fn premises(k: &mut Kernel, ty: Id) -> Result<Id, String> {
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
    // Project only the original syntax and stable numeric sort IDs.
    // A transparent predicate can consume other inputs, including none.
    pub(crate) fn project_decision(
        &mut self,
        k: &mut Kernel,
        head: Id,
        mut body: Id,
        line: usize,
        discovery: Discovery,
    ) -> Result<(), String> {
        let mut kind = k.constant_type(head);
        let mut sorts = Vec::new();
        while let Node::Pi(_, domain, rest, _) = k.node(kind) {
            k.tick()?;
            if let Node::Lam(_, rhs) = k.node(body) {
                body = rhs;
            } else if !Arithmetic::alias(k, body) {
                return Ok(());
            }
            sorts.push(match k.whnf(domain)? {
                sort @ (NAT | INT) => Some(sort),
                _ => None,
            });
            kind = rest;
        }
        if kind != TYPE || !(Arithmetic::decision(k, body) || Arithmetic::alias(k, body)) {
            return Ok(());
        }
        // A type alias alone need not have a decision. Only the shape
        // of the fully applied checked family can establish this.
        if !Arithmetic::decision(k, body) || !matches!(k.node(body), Node::App(..)) {
            let mut term = head;
            for index in 0..sorts.len() {
                let arg = k.push(Node::Var(index));
                term = k.push(Node::App(term, arg));
            }
            if !super::views::decision::raw(k, term)? {
                return Ok(());
            }
        }
        let name = k.spelling(head).ok_or("missing decision family")?;
        (discovery.lower)(self, k, name, &sorts, body, line);
        Ok(())
    }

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
            // A saturated named scalar can also hide primitive operations.
            // Keep predicate calls and constructor heads in their original form.
            if !c.nodes.iter().any(|x| {
                matches!(x, Term::Pending)
                    || constructor == "decide"
                        && matches!(x, Term::Scalar(_, args) if !args.is_empty())
            }) || !visible(&self.scope, &c.label)
            {
                continue;
            }
            let decl = k.lookup(&c.label)?;
            let ty = self
                .projections
                .get(c.identity())
                .map_or_else(|| k.constant_type(decl), |p| p.ty);
            let mut projected = Program::default();
            if constructor == "decide" {
                let Some(body) = k.definition(decl) else {
                    continue;
                };
                let reduced = family(k, body, c.head.len())?;
                if body == reduced {
                    continue;
                }
                projected.project_decision(k, decl, reduced, c.line, discovery)?;
            } else {
                let reduced = premises(k, ty)?;
                if ty == reduced {
                    continue;
                }
                projected.clause(k, reduced, c.line, &c.label, true)?;
            }
            if let Some(mut result) = projected.clauses.pop() {
                result.constructor = c.constructor.clone();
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

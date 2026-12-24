//! Construct the refutation map of a closed structural linear function.
//! The first traversal proposes a term. The checker then validates both
//! its type and the cut equation with two fresh rigid variables.
use crate::lf::{Binder, Id, Kernel, Node::*, TYPE};
use crate::usage::Qty;

fn closed(k: &Kernel, t: Id, depth: usize) -> bool {
    match k.node(t) {
        Var(i) => i < depth,
        Lam(_, b) => closed(k, b, depth + 1),
        Pi(_, a, b, _) => closed(k, a, depth) && closed(k, b, depth + 1),
        Pair(a, b) | With(a, b) | Cut(a, b) | App(a, b) | Counter(a, b) | Unpack(a, b) => {
            closed(k, a, depth) && closed(k, b, depth)
        }
        Inj(_, x) | Proj(_, x) | Not(x) => closed(k, x, depth),
        Cases(s, l, r) => closed(k, s, depth) && closed(k, l, depth) && closed(k, r, depth),
        _ => true,
    }
}

fn abstract_evidence(k: &mut Kernel, hint: &str, body: Id) -> Id {
    let mut name = hint.to_string();
    while k.lookup(&name).is_ok() {
        name.push('\'');
    }
    k.lambda(name, body)
}

fn apply(k: &mut Kernel, f: Id, n: Id) -> Result<Id, String> {
    let v = k.whnf(f)?;
    if let Lam(_, b) = k.node(v) {
        if closed(k, v, 0) {
            return pull(k, b, n);
        }
    }
    Err("expected a closed transparent function for contraposition".to_string())
}

fn pull(k: &mut Kernel, t: Id, n: Id) -> Result<Id, String> {
    let v = k.whnf(t)?;
    match k.node(v) {
        Var(0) => Ok(n),
        Proj(l, x) => {
            let w = k.push(Inj(l, n));
            pull(k, x, w)
        }
        Inj(l, x) => {
            let w = k.push(Proj(l, n));
            pull(k, x, w)
        }
        Pair(x, y) => {
            let arg = k.push(Var(0));
            let a = pull(k, x, arg)?;
            let b = pull(k, y, arg)?;
            let left = abstract_evidence(k, "leftEvidence", a);
            let right = abstract_evidence(k, "rightEvidence", b);
            Ok(k.push(Cases(n, left, right)))
        }
        Cases(s, l, r) => {
            let a = apply(k, l, n)?;
            let b = apply(k, r, n)?;
            let pair = k.push(Pair(a, b));
            pull(k, s, pair)
        }
        App(f, x) if closed(k, x, 0) => {
            let w = k.push(Counter(x, n));
            pull(k, f, w)
        }
        _ => Err("no structural refutation map for this term".to_string()),
    }
}

pub fn target(k: &mut Kernel, forward: Id) -> Result<Id, String> {
    let a = k.whnf(k.constant_type(forward))?;
    let Pi(Qty::One, dom, cod, Binder::Arrow) = k.node(a) else {
        return Err("contraposition expects a nondependent linear arrow".to_string());
    };
    let cod = k.subst(cod, TYPE)?;
    let nd = k.push(Not(dom));
    let nc = k.push(Not(cod));
    k.arrow(nc, nd)
}
pub fn derive(k: &mut Kernel, forward: Id) -> Result<Id, String> {
    let n = k.push(Var(0));
    let body = apply(k, forward, n)?;
    Ok(abstract_evidence(k, "negative", body))
}
pub fn validate(k: &mut Kernel, forward: Id, backward: Id, ty: Id) -> Result<(), String> {
    let n = k.push(Var(0));
    k.check_closed(backward, ty, true)?;

    // x : dom, n : Not cod |- cut (forward x) n = cut x (backward n).
    let x = k.push(Var(1));
    let fx = k.push(App(forward, x));
    let gn = k.push(App(backward, n));
    let l = k.push(Cut(fx, n));
    let r = k.push(Cut(x, gn));
    if !k.equal_at(l, r, 2)? {
        return Err("refutation map does not satisfy the cut equation".to_string());
    }
    Ok(())
}

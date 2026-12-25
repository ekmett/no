//! Check a refutation map against its type and the cut equation.
use crate::lf::{Binder, Id, Kernel, Node::*, TYPE};
use crate::usage::Qty;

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

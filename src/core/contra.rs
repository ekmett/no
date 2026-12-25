//! Check a refutation map against its type and the cut equation.
use crate::lf::{Id, Kernel, Node::*, TYPE};
use crate::usage::Qty;

#[derive(Clone, Copy)]
pub struct Contraposition {
    pub forward: Id,
    pub parameters: usize,
    pub dependent: bool,
    pub(crate) ty: Id,
}

impl Contraposition {
    pub(crate) fn new(k: &mut Kernel, forward: Id) -> Result<Self, String> {
        // Keep the shared telescope. At the first linear binder,
        // Π(1 x : A). B x becomes Π(0 x : A). not (B x) -o not A.
        let mut prefix = Vec::new();
        let mut a = k.constant_type(forward);
        let (dom, cod, binder) = loop {
            a = k.whnf(a)?;
            let Pi(q, dom, cod, binder) = k.node(a) else {
                return Err("contraposition expects a linear input".into());
            };
            if q == Qty::One {
                break (dom, cod, binder);
            }
            prefix.push((q, dom, binder));
            a = cod;
        };
        let independent = k.strengthen(cod)?;
        let dependent = independent.is_none();
        let domain = k.weaken(dom, usize::from(dependent))?;
        let nd = k.push(Not(domain));
        let nc = k.push(Not(independent.unwrap_or(cod)));
        let mut ty = k.arrow(nc, nd)?;
        if dependent {
            ty = k.push(Pi(Qty::Zero, dom, ty, binder));
        }
        let parameters = prefix.len();
        for (q, domain, visibility) in prefix.into_iter().rev() {
            ty = k.push(Pi(q, domain, ty, visibility));
        }
        // A family returning a kind is not an object map.
        k.check_closed(ty, TYPE, false)?;
        Ok(Self {
            forward,
            parameters,
            dependent,
            ty,
        })
    }

    pub(crate) fn validate(self, k: &mut Kernel, backward: Id) -> Result<(), String> {
        k.check_closed(backward, self.ty, true)?;

        // Γ, x : A, n : not (B x) |- cut (f Γ x) n ≡ cut x (g Γ x n).
        // Only the dependent g takes the extra, erased copy of x.
        let depth = self.parameters + 2;
        let (mut f, mut g) = (self.forward, backward);
        for i in (2..depth).rev() {
            let parameter = k.push(Var(i));
            f = k.push(App(f, parameter));
            g = k.push(App(g, parameter));
        }
        let x = k.push(Var(1));
        let n = k.push(Var(0));
        if self.dependent {
            g = k.push(App(g, x));
        }
        let fx = k.push(App(f, x));
        let gn = k.push(App(g, n));
        let l = k.push(Cut(fx, n));
        let r = k.push(Cut(x, gn));
        if !k.equal_at(l, r, depth)? {
            return Err("refutation map does not satisfy the cut equation".to_string());
        }
        Ok(())
    }
}

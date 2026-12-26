//! Application coherence is independent of the visibility of the
//! function's binders. Source and graph readers separately control
//! which declarations may be named.
use super::{Id, Kernel, Node::*};

impl Kernel {
    // Called after ordinary checking, with an already reduced domain.
    pub(super) fn coherent(&mut self, term: Id, domain: Id) -> Result<(), String> {
        let Some((family, carrier)) = self.class_application(domain) else {
            return Ok(());
        };
        let carrier = self.whnf(carrier)?;
        if matches!(self.node(carrier), Var(_)) {
            let mut found = None;
            for i in 0..self.context.len() {
                self.tick()?;
                let local = &self.context[self.context.len() - 1 - i];
                if !local.given {
                    continue;
                }
                let Some((head, arg)) = self.class_application(local.ty) else {
                    continue;
                };
                if head != family {
                    continue;
                }
                // The carrier lives in the context preceding its binder.
                let ty = self.weaken(arg, i + 1)?;
                if self.equal(ty, carrier)? && found.replace(i).is_some() {
                    return Err("ambiguous local class evidence".into());
                }
            }
            if let Some(i) = found {
                let arg = self.whnf(term)?;
                if matches!(self.node(arg), Var(j) if i == j) {
                    return Ok(());
                }
            }
        } else if let Some(instance) = self.canonical_instance(family, carrier)? {
            if self.equal(term, instance)? {
                return Ok(());
            }
        }
        Err("expected the canonical class evidence".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        lf::{Binder, LocalCheck, Qty, TYPE},
        lf_parse::Parser,
    };

    fn signature() -> Result<Kernel, String> {
        let mut k = Kernel::new(1_000_000);
        Parser::new(
            "color : type\nred : color\nblue : color\n\
            %class action a where\n  start : a\n\
            %instance action color where\n  start = red",
        )?
        .run(&mut k, false)?;
        Ok(k)
    }

    #[test]
    fn checked_aliases_do_not_change_the_dictionary() -> Result<(), String> {
        let mut k = signature()?;
        let family = k.lookup("action")?;
        let carrier = k.lookup("color")?;
        let class = k.push(App(family, carrier));
        let method = k.lookup("start")?;
        let selected = k.canonical_instance(family, carrier)?.unwrap();
        let alias = k.declare("chosen", class, Some(selected))?;
        // Build a second well-typed value directly in the arena. It
        // must not pass even through a visible ordinary function type.
        let ctor = k.class_constructor(family).unwrap();
        let at = k.push(App(ctor, carrier));
        let other = k.push(App(at, k.lookup("blue")?));
        k.check_closed(other, class, true)?;
        let check = |q, b| LocalCheck::Argument(q, b, class);
        k.check_local_with_givens(&[], selected, check(Qty::Many, Binder::Implicit), &[])?;
        assert!(k
            .check_local_with_givens(&[], other, check(Qty::Many, Binder::Implicit), &[])
            .unwrap_err()
            .contains("canonical"));
        assert!(k
            .check_local_with_givens(&[], selected, check(Qty::Zero, Binder::Implicit), &[])
            .is_err());
        let invalid = k.push(Pi(Qty::Many, class, carrier, Binder::Arrow));
        let formed = k.classify(invalid).unwrap_err();
        let opened = k
            .check_local_with_givens(&[carrier], selected, check(Qty::Many, Binder::Arrow), &[])
            .unwrap_err();
        assert_eq!(formed, opened);
        assert!(k.context.is_empty());
        assert!(k.check_local(&[], selected, Some(class)).is_err());
        let also = k.declare("also", TYPE, Some(carrier))?;
        let start = k.push(App(method, also));
        let arrow = k.push(Pi(Qty::Many, class, carrier, Binder::Arrow));
        k.check_closed(start, arrow, true)?;
        let named = k.declare("get", arrow, Some(start))?;
        // Even a true implicit binder cannot override a known carrier.
        let bound = k.push(Var(0));
        let use_bound = k.push(App(start, bound));
        let local = k.lambda("d".into(), use_bound);
        let concrete = k.push(Pi(Qty::Many, class, carrier, Binder::Implicit));
        assert!(k
            .check_closed(local, concrete, true)
            .unwrap_err()
            .contains("canonical"));
        for f in [start, named] {
            let good = k.push(App(f, alias));
            k.check_closed(good, carrier, true)?;
            k.check_graph_proof(good, carrier)?;
            let bad = k.push(App(f, other));
            assert!(k
                .check_closed(bad, carrier, true)
                .unwrap_err()
                .contains("canonical"));
            assert!(k
                .check_graph_proof(bad, carrier)
                .unwrap_err()
                .contains("canonical"));
        }
        Ok(())
    }

    #[test]
    fn only_a_matching_implicit_given_can_supply_an_abstract_method() -> Result<(), String> {
        let mut k = signature()?;
        let method = k.lookup("start")?;
        let ty = k.constant_type(method);
        k.check_closed(k.definition(method).unwrap(), ty, true)?;
        let Pi(q, dom, tail, vis) = k.node(ty) else {
            unreachable!()
        };
        let Pi(grade, class, result, _) = k.node(tail) else {
            unreachable!()
        };
        let d = k.push(Var(0));
        let a = k.push(Var(1));
        let f = k.push(App(method, a));
        let call = k.push(App(f, d));
        let lam = k.lambda("d".into(), call);
        let get = k.lambda("a".into(), lam);
        k.check_graph_proof(get, ty)?;
        let ordinary = k.push(Pi(grade, class, result, Binder::Arrow));
        let wrong = k.push(Pi(q, dom, ordinary, vis));
        assert!(k
            .check_graph_proof(get, wrong)
            .unwrap_err()
            .contains("canonical"));
        // Having only domain types during a provisional check cannot
        // promote an ordinary binder to an implicit given.
        assert!(k.check_local(&[TYPE, class], call, Some(result)).is_err());
        k.check_local_with_givens(
            &[TYPE, class],
            call,
            LocalCheck::Definition(Some(result)),
            &[1],
        )?;

        Ok(())
    }
}

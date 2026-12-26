//! Classes are nominal data families with private dictionary constructors.
//! The registry maps a class and a carrier to checked LF evidence.
use super::{Id, Kernel, Node::*, Qty, TYPE};
use crate::scope::{module_visible, Scope};
use std::sync::Arc;

#[derive(Clone)]
pub(super) struct Class {
    family: Id,
    constructor: Id,
    // In declaration order, each method type has the carrier at index zero.
    methods: Arc<[(String, Id)]>,
}

#[derive(Clone)]
pub(super) struct Instance {
    family: Id,
    carrier: Id,
    evidence: Id,
    module: Arc<str>,
}

impl Instance {
    pub(super) fn key(&self) -> (Id, Id) {
        (self.family, self.carrier)
    }
}

impl Kernel {
    pub fn has_classes(&self) -> bool {
        !self.classes.is_empty()
    }

    pub(crate) fn class_constructor(&self, family: Id) -> Option<Id> {
        Some(self.class_entry(family)?.constructor)
    }

    fn class_entry(&self, family: Id) -> Option<&Class> {
        let i = self
            .classes
            .binary_search_by_key(&family, |c| c.family)
            .ok()?;
        Some(&self.classes[i])
    }

    pub fn class_methods(&self, family: Id) -> Option<&[(String, Id)]> {
        Some(&self.class_entry(family)?.methods)
    }

    // Called exactly once per fresh family, in declaration order.
    pub(crate) fn register_class(
        &mut self,
        family: Id,
        constructor: Id,
        methods: Vec<(String, Id)>,
    ) -> Result<(), String> {
        if self.classes.last().is_some_and(|c| c.family >= family) {
            return Err("expected a new class declaration".into());
        }
        if !matches!(
            self.node(self.constant_type(family)),
            Pi(Qty::Zero, TYPE, TYPE, _)
        ) || self.definition(family).is_some()
            || !self.constructors.contains_key(&constructor)
            || methods.is_empty()
        {
            return Err("expected a unary dictionary family with methods".into());
        }
        self.classes.push(Class {
            family,
            constructor,
            methods: methods.into(),
        });
        self.has_implicits = true;
        Ok(())
    }

    // Declaration, projection and readback share one balanced partition.
    pub(crate) fn method_halves<T>(methods: &[T]) -> (&[T], &[T]) {
        methods.split_at(methods.len() / 2)
    }

    // Read back a neutral dictionary projection without refolding any
    // ordinary case expression. Match the registered dependent eliminator,
    // its rigid scrutinee and the generated identity arm. The method itself
    // may have an additive type, so consume exactly one path to a leaf.
    pub(super) fn neutral_method(&self, mut t: Id) -> Option<String> {
        if !self.has_classes() {
            return None;
        }
        let mut path = Vec::new();
        while let Proj(left, x) = self.node(t) {
            // A balanced tree over a usize number of fields cannot be deeper.
            if path.len() == usize::BITS as usize {
                return None;
            }
            path.push(left);
            t = x;
        }
        let App(scrutinee, arm) = self.node(t) else {
            return None;
        };
        let App(indexed, given) = self.node(scrutinee) else {
            return None;
        };
        let App(motive, _) = self.node(indexed) else {
            return None;
        };
        let App(elim, _) = self.node(motive) else {
            return None;
        };
        if !matches!(self.node(given), Var(_)) || !self.eliminators.contains_key(&elim) {
            return None;
        }
        let Lam(_, body) = self.node(arm) else {
            return None;
        };
        let Lam(_, payload) = self.node(body) else {
            return None;
        };
        if !matches!(self.node(payload), Var(0)) {
            return None;
        }

        // Each private eliminator is declared with its class, in order.
        let index = self
            .classes
            .binary_search_by_key(&elim, |c| self.constructors[&c.constructor].cases[1])
            .ok()?;
        let class = &self.classes[index];
        let mut methods = class.methods.as_ref();
        for left in path.into_iter().rev() {
            if methods.len() <= 1 {
                return None;
            }
            let (l, r) = Self::method_halves(methods);
            methods = if left { l } else { r };
        }
        let [(name, _)] = methods else { return None };
        Some(match self.spelling(class.family)?.rsplit_once("::") {
            Some((module, _)) => format!("{module}::{name}"),
            None => name.clone(),
        })
    }

    pub fn class_goal(&mut self, ty: Id) -> Result<Option<(Id, Id)>, String> {
        if !self.has_classes() {
            return Ok(None);
        }
        let ty = self.whnf(ty)?;
        Ok(self.class_application(ty))
    }

    // Constraints have their own formation rule. They are not ordinary
    // type families, even when passed to a higher-kinded parameter.
    pub(super) fn class_application(&self, ty: Id) -> Option<(Id, Id)> {
        match self.node(ty) {
            App(f, x) if self.class_entry(f).is_some() => Some((f, x)),
            _ => None,
        }
    }

    pub(crate) fn check_instance_head(&mut self, ty: Id) -> Result<(Id, Id), String> {
        let (family, carrier) = self
            .class_application(ty)
            .ok_or("expected a class applied to one carrier")?;
        self.check_closed(carrier, TYPE, false)?;
        Ok((family, carrier))
    }

    fn instance_entry(&self, id: Id) -> Option<&Instance> {
        let i = self
            .instances
            .binary_search_by_key(&id, |d| d.evidence)
            .ok()?;
        Some(&self.instances[i])
    }

    pub fn is_instance(&self, id: Id) -> bool {
        self.instance_entry(id).is_some()
    }

    pub(crate) fn visible_instance(&self, id: Id, scope: &Scope) -> bool {
        self.instance_entry(id)
            .is_some_and(|d| module_visible(scope, &d.module))
    }

    // Before enumerating operands, a leading constraint only rules out
    // the head if no carrier could obtain evidence. A local given or
    // any directly visible instance keeps the full application check.
    pub fn possible_instances(
        &mut self,
        mut ty: Id,
        locals: crate::elab::Hypotheses<'_>,
        scope: &Scope,
    ) -> Result<bool, String> {
        if !self.has_classes() {
            return Ok(true);
        }
        'binder: loop {
            let wh = self.whnf(ty)?;
            let Pi(q, domain, rest, super::Binder::Implicit) = self.node(wh) else {
                return Ok(true);
            };
            ty = rest;
            if q != Qty::Many {
                continue;
            }
            let Some((family, _)) = self.class_goal(domain)? else {
                continue;
            };
            for &level in locals.givens {
                self.tick()?;
                let dom = *locals
                    .domains
                    .get(level)
                    .ok_or("invalid local class binder")?;
                if self.class_goal(dom)?.is_some_and(|(c, _)| c == family) {
                    continue 'binder;
                }
            }
            for i in 0..self.instances.len() {
                self.tick()?;
                let d = &self.instances[i];
                if d.family == family && module_visible(scope, &d.module) {
                    continue 'binder;
                }
            }
            return Ok(false);
        }
    }

    // Transparent aliases must reduce to a declared type. Unknowns
    // cannot select an instance.
    fn named_carrier(&mut self, ty: Id) -> Result<Option<Id>, String> {
        if !self.fixed_under(ty, 0) {
            return Ok(None);
        }
        let carrier = self.whnf(ty)?;
        Ok(
            (matches!(self.node(carrier), Const) && self.constant_type(carrier) == TYPE)
                .then_some(carrier),
        )
    }

    // Graph-only declaration identity. Length-delimiting the qualified
    // class name keeps the two names unambiguous across module boundaries.
    fn instance_name(&self, family: Id, carrier: Id) -> String {
        let class = &self.decl(family).name;
        format!(
            "@instance::{}_{}::{}",
            class.len(),
            class,
            self.decl(carrier).name
        )
    }

    pub(crate) fn canonical_instance(
        &mut self,
        family: Id,
        carrier: Id,
    ) -> Result<Option<Id>, String> {
        let Some(key) = self.named_carrier(carrier)? else {
            return Ok(None);
        };
        let Some(&i) = self.by_carrier.get(&(family, key)) else {
            return Ok(None);
        };
        let id = self.instances[i].evidence;
        Ok(self.equal(carrier, key)?.then_some(id))
    }

    pub(crate) fn instance(
        &mut self,
        family: Id,
        carrier: Id,
        names: Option<&Scope>,
    ) -> Result<Option<Id>, String> {
        Ok(self.canonical_instance(family, carrier)?.filter(|&id| {
            let d = self.instance_entry(id).unwrap();
            d.module.is_empty() || names.is_some_and(|s| module_visible(s, &d.module))
        }))
    }

    // The caller checks the dictionary in the preceding scope. Publish
    // the definition only after checking overlap over the whole import
    // closure, including private dependencies of other modules.
    pub(crate) fn register_instance(
        &mut self,
        ty: Id,
        body: Id,
        module: &str,
    ) -> Result<(), String> {
        let (family, carrier) = self
            .class_goal(ty)?
            .ok_or("expected a class applied to one carrier")?;
        let key = self
            .named_carrier(carrier)?
            .ok_or("expected a closed named instance carrier")?;
        if !self.fixed_under(body, 0) {
            return Err("expected a closed dictionary".into());
        }
        if self.by_carrier.contains_key(&(family, key)) {
            return Err(format!(
                "duplicate instance for {} {}",
                self.decl(family).name,
                self.decl(key).name
            ));
        }
        let name = self.instance_name(family, key);
        let evidence = self.declare(&name, ty, Some(body))?;
        self.by_carrier.insert((family, key), self.instances.len());
        self.instances.push(Instance {
            family,
            carrier: key,
            evidence,
            module: module.into(),
        });
        Ok(())
    }

    pub(super) fn check_class_postulate(&mut self, ty: Id) -> Result<(), String> {
        if self.has_classes() {
            self.inspect_clause(ty, |k, c| {
                if k.class_goal(c.result)?.is_some() {
                    return Err("cannot postulate class evidence; use %instance".into());
                }
                Ok(())
            })?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf_parse::Parser;

    #[test]
    fn constraint_groups_round_trip_without_evidence_slots() -> Result<(), String> {
        let mut k = Kernel::new(200_000);
        Parser::new(
            "%class action a where\n  step : a ⊸ a\n\
             %class show a where\n  display : a ⊸ nat\n\
             both : {0 a : type}. [action a]. [show a]. a ⊸ nat\n\
             mixed : {0 a : type}, [action a], {w d : nat}, [show a]. a ⊸ nat",
        )?
        .run(&mut k, false)?;
        for (name, groups) in [("both", 1), ("mixed", 2)] {
            let ty = k.constant_type(k.lookup(name)?);
            let text = k.pretty(ty, &mut Vec::new(), 64);
            assert_eq!(text.matches('[').count(), groups);
            assert!(text.contains("action ") && text.contains("show ") && text.contains('⊸'));
            Parser::new(&format!("%check {name} : {text}"))?.run(&mut k, false)?;
        }
        Ok(())
    }

    #[test]
    fn printed_constraints_keep_the_carrier_and_reinfer_the_dictionary() -> Result<(), String> {
        let mut k = Kernel::new(200_000);
        Parser::new(
            "color : type\nred : color\n\
             %class action a where\n  start : a\n\
             %instance action color where\n  start = red\n\
             apply : {0 a : type}, [action a]. a -o a\n\
             applied : color = apply start",
        )?
        .run(&mut k, false)?;
        let original = k.definition(k.lookup("applied")?).unwrap();
        for (name, text) in [
            ("pretty", k.pretty(original, &mut Vec::new(), 32)),
            ("display", k.render(original, 32)),
        ] {
            assert_eq!(text, "((apply {color}) (start {color}))");
            Parser::new(&format!("{name} : color = {text}"))?.run(&mut k, false)?;
            let reloaded = k.definition(k.lookup(name)?).unwrap();
            assert!(k.equal(original, reloaded)?);
        }
        Ok(())
    }

    #[test]
    fn instance_identity_visibility_and_rollback() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        Parser::new(
            "%data point : type -> type where\n  pack : {0 a : type}. a -o point a\n\
             color : type\nred : color\nhue : type = color\n",
        )?
        .run(&mut k, false)?;
        let family = k.lookup("point")?;
        let ctor = k.lookup("pack")?;
        let carrier = k.lookup("color")?;
        let alias = k.lookup("hue")?;
        let slot = k.push(Var(0));
        let before = k.mark();
        k.register_class(family, ctor, vec![("start".into(), slot)])?;
        assert_eq!(k.class_constructor(family), Some(ctor));
        let ty = k.push(App(family, alias));
        let at = k.push(App(ctor, alias));
        let body = k.push(App(at, k.lookup("red")?));
        k.check_closed(body, ty, true)?;
        let signature = k.mark();
        k.register_instance(ty, body, "palette::")?;
        let id = k.canonical_instance(family, carrier)?.unwrap();
        assert_eq!(k.definition(id), Some(body));
        assert!(k.is_instance(id));
        assert_eq!(k.instance(family, slot, None)?, None);
        assert_eq!(k.instance(family, alias, None)?, None);
        let mut scope = Scope::default();
        Arc::make_mut(&mut scope).include("palette");
        assert!(k.visible_instance(id, &scope));
        assert_eq!(k.instance(family, carrier, Some(&scope))?, Some(id));
        let canonical = k.push(App(family, carrier));
        assert!(k.register_instance(canonical, body, "other::").is_err());
        assert!(k.declare("fake", ty, None).is_err());
        let mut old = k.fork_at(signature, None);
        assert_eq!(old.canonical_instance(family, carrier)?, None);
        let name = k.spelling(id).unwrap().to_owned();
        k.rewind(signature);
        assert!(k.lookup(&name).is_err());
        k.push(Var(0));
        k.register_instance(ty, body, "other::")?;
        let later = k.canonical_instance(family, alias)?.unwrap();
        assert_ne!(id, later);
        assert_eq!(k.spelling(later), Some(name.as_str()));
        k.rewind(before);
        assert!(!k.has_classes());
        assert_eq!(k.class_methods(family), None);
        Ok(())
    }

    #[test]
    fn constraints_only_form_unrestricted_implicit_domains() -> Result<(), String> {
        use super::super::{Binder, KIND};
        let mut k = Kernel::new(100_000);
        Parser::new("color : type\nhue : type = color\n%class point a where\n  start : a\n")?
            .run(&mut k, false)?;
        let family = k.lookup("point")?;
        let color = k.lookup("color")?;
        let alias = k.lookup("hue")?;
        let constraint = k.push(App(family, alias));
        assert_eq!(k.check_instance_head(constraint)?, (family, alias));
        let given = k.push(Pi(Qty::Many, constraint, color, Binder::Implicit));
        k.check_graph_proof(given, TYPE)?;
        let pair = k.push(With(constraint, color));
        let explicit = k.push(Pi(Qty::Many, constraint, color, Binder::Arrow));
        let erased = k.push(Pi(Qty::Zero, constraint, color, Binder::Implicit));
        let linear = k.push(Pi(Qty::One, constraint, color, Binder::Implicit));
        let result = k.push(Pi(Qty::Many, color, constraint, Binder::Arrow));
        for t in [constraint, pair, explicit, erased, linear, result] {
            assert!(k.check_graph_proof(t, TYPE).is_err());
        }
        let kind = k.constant_type(family);
        k.check_closed(kind, KIND, false)?;
        assert!(k.check_graph_proof(family, kind).is_err());
        Ok(())
    }
}

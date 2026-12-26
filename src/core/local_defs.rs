//! Transparent aliases live only during source elaboration. A fresh
//! symbol identifies each declaration, even under name shadowing.
use super::{Elab, HashMap, HashSet, Id, Kernel, Marked, Qty, Resume, Step, TYPE};
use crate::lf::{Binder, LocalCheck, Node::*};

pub struct LocalDef {
    pub key: Id,
    pub ty: Option<Id>,
    pub value: Id,
}
pub(super) struct Group {
    defs: Vec<LocalDef>,
    pub(super) body: Id,
}

#[derive(Default)]
pub struct Locals {
    groups: HashMap<Id, Group>,
    // A source marker belongs to this lexical alias, never its spelling
    // at a use site. No second LF occurrence is introduced.
    pub(crate) public: HashMap<Id, usize>,
}

impl Locals {
    pub fn group(&mut self, k: &mut Kernel, defs: Vec<LocalDef>, body: Id) -> Id {
        let key = k.symbol("local definitions".into());
        self.groups.insert(key, Group { defs, body });
        key
    }
    pub fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }
    pub fn clear(&mut self) {
        self.groups.clear();
        self.public.clear();
    }

    // Include annotations and captures inside nested groups, including
    // unused definitions. Both traversals use explicit stacks.
    fn order(&self, k: &mut Kernel, g: &Group) -> Result<Vec<usize>, String> {
        let index: HashMap<_, _> = g
            .defs
            .iter()
            .enumerate()
            .map(|(i, def)| (def.key, i))
            .collect();
        let mut deps = vec![Vec::new(); g.defs.len()];
        for (i, def) in g.defs.iter().enumerate() {
            let mut work = vec![def.value];
            work.extend(def.ty);
            let mut seen = HashSet::new();
            while let Some(t) = work.pop() {
                k.tick()?;
                if !seen.insert(t) || k.fixed_under(t, 0) {
                    continue;
                }
                if let Some(&j) = index.get(&t) {
                    deps[i].push(j);
                } else if let Some(nested) = self.groups.get(&t) {
                    work.push(nested.body);
                    for inner in &nested.defs {
                        work.extend(inner.ty);
                        work.push(inner.value);
                    }
                } else {
                    let mut node = k.node(t);
                    let mut field = 0;
                    while let Some((child, _)) = node.child(field) {
                        work.push(*child);
                        field += 1;
                    }
                }
            }
        }
        let mut active = vec![false; g.defs.len()];
        let mut done = vec![false; g.defs.len()];
        let mut sorted = Vec::new();
        for start in 0..g.defs.len() {
            let mut stack = vec![start];
            while let Some(&i) = stack.last() {
                k.tick()?;
                if done[i] {
                    stack.pop();
                } else if let Some(j) = deps[i].pop() {
                    active[i] = true;
                    if active[j] {
                        return Err(format!(
                            "cyclic local definition {}",
                            k.render(g.defs[j].key, 1)
                        ));
                    }
                    stack.push(j);
                } else {
                    active[i] = false;
                    done[i] = true;
                    sorted.push(i);
                    stack.pop();
                }
            }
        }
        Ok(sorted)
    }
}

pub(super) struct Definitions<'a> {
    defs: &'a [LocalDef],
    order: std::vec::IntoIter<usize>,
    after: Step,
}

struct Check {
    givens: Option<usize>,
    name: Option<Id>,
    domains: Vec<Id>,
    value: Id,
    kind: LocalCheck,
}

pub(super) struct Expansion<'a> {
    syntax: &'a Locals,
    depth: HashMap<Id, usize>,
    pub(super) partials: HashMap<Id, Marked>,
    values: HashMap<(Id, usize), (Id, Id)>,
    checks: Vec<Check>,
    shifted: HashMap<(Id, usize, usize), Id>,
    pub(super) solved: HashMap<(Id, usize, usize, usize), Id>,
}

impl<'a> Expansion<'a> {
    pub(super) fn group(&self, key: Id) -> Option<&'a Group> {
        self.syntax.groups.get(&key)
    }
    pub(super) fn contains(&self, key: Id) -> bool {
        self.depth.contains_key(&key)
    }
}

impl<'a> Elab<'a> {
    pub(super) fn use_bindings(&mut self, syntax: &'a Locals) {
        if !syntax.is_empty() {
            self.expansion = Some(Box::new(Expansion {
                syntax,
                depth: HashMap::new(),
                partials: HashMap::new(),
                values: HashMap::new(),
                checks: Vec::new(),
                shifted: HashMap::new(),
                solved: HashMap::new(),
            }));
        }
    }

    // A transparent alias of an inferred parameter shares its type hole.
    // Only follow the exact parameter and hole, never a declared local
    // type or a structurally similar solution.
    pub(super) fn parameter_head(&self, t: Id) -> Id {
        let Some(e) = &self.expansion else { return t };
        let Some(&base) = e.depth.get(&t) else {
            return t;
        };
        let (value, ty) = e.values[&(t, base)];
        if self.parameters.get(&value) == Some(&ty) {
            value
        } else {
            t
        }
    }

    pub(super) fn start_locals(
        &mut self,
        g: &'a Group,
        after: Step,
        pending: &mut Vec<Resume<'a>>,
    ) -> Result<Step, String> {
        let order = self.expansion.as_ref().unwrap().syntax.order(self.k, g)?;
        Ok(self.next_local(
            Definitions {
                defs: &g.defs,
                order: order.into_iter(),
                after,
            },
            pending,
        ))
    }

    pub(super) fn next_local(
        &self,
        mut defs: Definitions<'a>,
        pending: &mut Vec<Resume<'a>>,
    ) -> Step {
        let Some(i) = defs.order.next() else {
            return defs.after;
        };
        let def = &defs.defs[i];
        if let Some(t) = def.ty {
            pending.push(Resume::Annotation(defs, def));
            Step::Enter(t, self.parameter_sort(t))
        } else {
            pending.push(Resume::Value(defs, def.key, None));
            Step::Enter(def.value, None)
        }
    }

    pub(super) fn install_local(
        &mut self,
        key: Id,
        annotation: Option<Id>,
        (value, inferred): (Id, Id),
    ) -> Result<(), String> {
        let depth = self.locals.len();
        let ty = annotation.unwrap_or(inferred);
        let term = self.ascribe(value, ty)?;
        let e = self.expansion.as_mut().unwrap();
        e.depth.insert(key, depth);
        e.values.insert((key, depth), (term, ty));
        e.checks.push(Check {
            name: Some(key),
            givens: self.dictionaries.current,
            domains: self.locals.clone(),
            value,
            // Keep the signature when an inferred alias returns a
            // local family lambda. Ordinary values synthesize afresh.
            kind: LocalCheck::Definition(if matches!(self.k.node(value), Lam(..)) {
                Some(ty)
            } else {
                annotation
            }),
        });
        Ok(())
    }

    // An introduction requiring an expected type cannot synthesize as
    // the head of an elimination. The checked polymorphic identity
    // unit : (0 a : type) -> a -o a carries that type through ordinary
    // LF checking and graph replay, preserving demand on the payload.
    fn ascribe(&mut self, value: Id, ty: Id) -> Result<Id, String> {
        if !matches!(
            self.k.node(value),
            Lam(..) | Pair(..) | Cases(..) | Counter(..) | Unpack(..) | Decide | Inj(..)
        ) {
            return Ok(value);
        }
        if matches!(self.k.node(value), Lam(..)) {
            let mut result = ty;
            let mut d = self.locals.len();
            loop {
                result = self.normal(result, d)?;
                if result == TYPE {
                    return Ok(value);
                }
                let Pi(_, _, cod, _) = self.k.node(result) else {
                    break;
                };
                result = cod;
                d += 1;
            }
        }
        let identity = self.k.lookup("unit")?;
        let typed = self.k.push(App(identity, ty));
        let result = self.k.push(App(typed, value));
        if self.focus.is_some() {
            self.weights.insert(typed, Qty::Zero);
            self.weights.insert(result, Qty::One);
        }
        Ok(result)
    }

    pub(super) fn family_argument(&mut self, value: Id, q: Qty, vis: Binder, ty: Id) {
        self.expansion.as_mut().unwrap().checks.push(Check {
            name: None,
            givens: self.dictionaries.current,
            domains: self.locals.clone(),
            value,
            kind: LocalCheck::Argument(q, vis, ty),
        });
    }

    pub(super) fn local_value(&mut self, key: Id, depth: usize) -> Result<(Id, Id), String> {
        let e = self.expansion.as_mut().unwrap();
        if let Some(&result) = e.values.get(&(key, depth)) {
            return Ok(result);
        }
        let base = e.depth[&key];
        let (value, ty) = e.values[&(key, base)];
        let by = depth
            .checked_sub(base)
            .ok_or("local definition escaped its scope")?;
        let result = (self.shift_local(value, by)?, self.shift_local(ty, by)?);
        self.expansion
            .as_mut()
            .unwrap()
            .values
            .insert((key, depth), result);
        Ok(result)
    }

    // The original marked product, never a local annotation, carries
    // checked operands. Keep its consumed binders under the new locals.
    pub(super) fn local_marks(&mut self, key: Id, depth: usize) -> Result<Marked, String> {
        let e = self.expansion.as_ref().unwrap();
        let mut view = Marked::default();
        if let Some(saved) = e.partials.get(&key) {
            view.consumed = saved.consumed;
            for &mark in &saved.marks {
                self.k.tick()?;
                view.marks.push(mark);
            }
            // local_value already checked this scope.
            let by = depth - e.depth[&key];
            if let Some(tail) = saved.tail {
                view.tail = Some(if by == 0 || self.k.fixed_under(tail, view.consumed) {
                    tail
                } else {
                    self.shift_under(tail, by, view.consumed)?
                });
            }
        }
        Ok(view)
    }

    // Weaken a shared graph once per depth. A hole is still identified
    // by its original symbol; its solution is rebased during final copying.
    pub(super) fn shift_local(&mut self, root: Id, by: usize) -> Result<Id, String> {
        self.shift_under(root, by, 0)
    }

    fn shift_under(&mut self, root: Id, by: usize, binders: usize) -> Result<Id, String> {
        let mut once;
        let memo = if let Some(e) = &mut self.expansion {
            &mut e.shifted
        } else {
            once = HashMap::new();
            &mut once
        };
        let mut work = vec![(root, binders, false)];
        while let Some((t, under, visited)) = work.pop() {
            self.k.tick()?;
            let key = (t, by, under);
            if memo.contains_key(&key) {
                continue;
            }
            let mut node = self.k.node(t);
            if self.k.fixed_under(t, under) || matches!(node, Symbol(_)) {
                memo.insert(key, t);
                continue;
            }
            if let Var(i) = node {
                node = Var(i + by);
            } else {
                if !visited {
                    work.push((t, under, true));
                }
                let mut field = 0;
                while let Some((child, binders)) = node.child(field) {
                    if visited {
                        *child = memo[&(*child, by, under + binders)];
                    } else {
                        work.push((*child, under + binders, false));
                    }
                    field += 1;
                }
                if !visited {
                    continue;
                }
            }
            let out = self.k.push(node);
            if let Some(&weight) = self.weights.get(&t) {
                self.weights.insert(out, weight);
            }
            memo.insert(key, out);
        }
        Ok(memo[&(root, by, binders)])
    }

    // Implicit arguments may become known only after checking a later
    // sibling. Revisit each saved judgment once solutions are available,
    // including aliases discarded by expansion.
    pub(super) fn validate_locals(&mut self, params: &[(usize, Id)]) -> Result<(), String> {
        let Some(e) = self.expansion.as_mut() else {
            return Ok(());
        };
        let public = &e.syntax.public;
        for check in std::mem::take(&mut e.checks) {
            let mut domains: Vec<_> = params.iter().map(|&(_, t)| t).collect();
            let d = check.domains.len();
            let mut value = check.value;
            let mut kind = check.kind;
            if self.holes.is_empty() {
                domains.extend(check.domains);
            } else {
                for (i, t) in check.domains.into_iter().enumerate() {
                    domains.push(self.copy(t, i, i + params.len(), None, true)?);
                }
                value = self.copy(value, d, d + params.len(), None, true)?;
                if let LocalCheck::Definition(Some(a)) | LocalCheck::Argument(_, _, a) = &mut kind {
                    *a = self.copy(*a, d, d + params.len(), None, true)?;
                }
            }
            let givens = self.dictionaries.levels(check.givens, params.len());
            let checked = self
                .k
                .check_local_with_givens(&domains, value, kind, &givens)
                .map_err(|e| match check.name {
                    Some(name) => format!("local definition {}: {e}", self.k.render(name, 1)),
                    None => e,
                })?;
            if let Some(name) = check.name.filter(|i| public.contains_key(i)) {
                if !matches!(self.k.whnf(checked)?, crate::lf::NAT | crate::lf::INT) {
                    return Err(format!(
                        "public local {} must have type nat or int",
                        self.k.render(name, 1)
                    ));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf::{Binder, NAT};
    use crate::scope::Scope;

    fn elaborate(k: &mut Kernel, syntax: &Locals, raw: Id, ty: Option<Id>) -> Result<Id, String> {
        super::super::in_bindings(k, &HashSet::new(), raw, ty, &Scope::default(), syntax)
            .map(|(v, _)| v)
    }

    #[test]
    fn nested_local_values_restore_annotations_and_diagnostics() -> Result<(), String> {
        let mut k = Kernel::new(500_000);
        let n = k.push(Num(crate::number::zero()));
        let mut locals = Locals::default();
        let mut rhs = n;
        for i in 0..crate::lf::MAX_CHECK_DEPTH {
            let key = k.symbol("x".into());
            let ty = (i % 2 == 0).then_some(NAT);
            rhs = locals.group(
                &mut k,
                vec![LocalDef {
                    key,
                    ty,
                    value: rhs,
                }],
                key,
            );
        }
        assert_eq!(elaborate(&mut k, &locals, rhs, Some(NAT))?, n);

        use crate::lf_parse::Parser;
        for (inner, expected) in [
            (
                "let y = fst 0 in y",
                "local definition x: local definition y: projection expects an additive pair",
            ),
            (
                "let y : fst 0 = 0 in y",
                "local definition x: projection expects an additive pair",
            ),
        ] {
            let source = format!("bad : nat = let x = {inner} in x");
            let err = Parser::new(&source)?.run(&mut k, false).unwrap_err();
            assert!(err.ends_with(expected), "{err}");
        }
        Ok(())
    }

    #[test]
    fn family_reduction_checks_discarded_arguments() -> Result<(), String> {
        let mut k = Kernel::new(50_000);
        let mut locals = Locals::default();
        let n = k.push(Num(crate::number::Word::small(7)));
        let value = k.lambda("n".into(), NAT);
        let ty = k.push(Pi(Qty::Many, NAT, TYPE, Binder::Arrow));
        let key = k.symbol("family".into());
        for arg in [n, k.lookup("unit")?] {
            let body = k.push(App(key, arg));
            let raw = locals.group(
                &mut k,
                vec![LocalDef {
                    key,
                    ty: Some(ty),
                    value,
                }],
                body,
            );
            let out = elaborate(&mut k, &locals, raw, None);
            if arg == n {
                assert_eq!(out?, NAT);
            } else {
                assert!(out.is_err());
            }
        }
        let plain = k.push(App(value, n));
        assert!(elaborate(&mut k, &locals, plain, None).is_err());
        Ok(())
    }

    #[test]
    fn sharing_survives_weakening_and_preserves_demand() -> Result<(), String> {
        let mut k = Kernel::new(50_000);
        let mut locals = Locals::default();
        let x = k.push(Var(0));
        let add = k.lookup("add")?;
        let plus_x = k.push(App(add, x));
        let one = k.push(Num(crate::number::Word::small(1)));
        let value = k.push(App(plus_x, one));
        let key = k.symbol("next".into());
        let choice = k.push(Pair(key, key));
        let body = k.lambda("x".into(), choice);
        let group = locals.group(
            &mut k,
            vec![LocalDef {
                key,
                ty: None,
                value,
            }],
            body,
        );
        let raw = k.lambda("x".into(), group);
        let both = k.push(With(NAT, NAT));
        let result = k.push(Pi(Qty::Many, NAT, both, Binder::Arrow));
        let ty = k.arrow(NAT, result)?;
        let checked = elaborate(&mut k, &locals, raw, Some(ty))?;
        k.check_closed(checked, ty, true)?;
        let Lam(_, inner) = k.node(checked) else {
            unreachable!()
        };
        let Lam(_, body) = k.node(inner) else {
            unreachable!()
        };
        let Pair(l, r) = k.node(body) else {
            unreachable!()
        };
        assert_eq!(l, r);
        let plus_l = k.push(App(add, l));
        let twice = k.push(App(plus_l, r));
        let inner = k.lambda("x".into(), twice);
        let raw = k.lambda("x".into(), inner);
        let result = k.push(Pi(Qty::Many, NAT, NAT, Binder::Arrow));
        let ty = k.arrow(NAT, result)?;
        assert!(k
            .check_closed(raw, ty, true)
            .unwrap_err()
            .contains("inferred many"));
        Ok(())
    }

    #[test]
    fn both_readers_recheck_local_eliminations() -> Result<(), String> {
        let source = "%synth bump : nat -o nat";
        let certificate = "bump = n => let f : nat -o nat = x => add x 1 in f n";
        let mut statement = crate::lf_parse::Modules::default().statement(source, 100_000)?;
        assert_eq!(statement.replay(certificate)?, 1);
        let graph = statement.compile_proof(certificate)?;
        assert_eq!(statement.replay(&graph)?, 1);
        assert!(statement
            .replay(&certificate.replace("add x 1", "add x n"))
            .is_err());
        Ok(())
    }

    #[test]
    fn shared_expansion_still_charges_each_use() -> Result<(), String> {
        use std::fmt::Write;
        let mut source = "f : nat -> nat\nf x = t1000\n  where\n    t0 = x".to_string();
        for i in 0..1000 {
            write!(source, "\n    t{} = add t{i} t{i}", i + 1).unwrap();
        }
        let mut k = Kernel::new(100_000);
        let failure = crate::lf_parse::Parser::new(&source)?
            .run(&mut k, false)
            .unwrap_err();
        assert!(failure.contains("step budget exhausted"), "{failure}");
        assert!(!k.declared("f"));
        Ok(())
    }

    #[test]
    fn returned_local_families_use_checked_kinds() -> Result<(), String> {
        use crate::lf_parse::Parser;
        let mut k = Kernel::new(100_000);
        let source = "family = let f : nat -> type = n => nat in f\n\
            %check 1 : family 2\n\
            partial = let f : nat -> nat -> type = m n => lt m n in f 1\n\
            %check decide : partial 2";
        Parser::new(source)?.run(&mut k, false)?;
        for source in [
            "bad = x => nat",
            "bad = let f = n => nat in f",
            "bad = let f : nat -> type = n => 1 in f",
            "bad = let f : nat -> type = n => nat in x => f x",
            "bad = let f : nat -> type = n => nat in (x => nat) 1",
            "bad = let f : nat -> nat -> type = m n => nat in f unit",
        ] {
            assert!(Parser::new(source)?.run(&mut k, false).is_err(), "{source}");
            assert!(!k.declared("bad"));
        }
        Ok(())
    }

    #[test]
    fn derived_types_and_written_signatures_remain_distinct() -> Result<(), String> {
        use crate::lf_parse::Parser;
        let mut k = Kernel::new(100_000);
        let source = "pick : (0 p : nat -> type) -> p 0\n\
            used : nat = let v = pick (n => nat) in v\n\
            unused = let v = pick (n => nat) in 1\n\
            family = let f : (0 p : nat -> type) -> p 0 -> type = p n => nat in f (m => nat) 1";
        Parser::new(source)?.run(&mut k, false)?;
        for source in [
            "bad = let v : (n => nat) 0 = 1 in 1",
            "bad = let v = pick (n => 1) in 1",
            "bad = let f : (0 p : nat -> type) -> p 0 -> type = p n => nat in f (m => nat) unit",
        ] {
            assert!(Parser::new(source)?.run(&mut k, false).is_err(), "{source}");
            assert!(!k.declared("bad"));
        }
        Ok(())
    }

    #[test]
    fn local_family_can_apply_a_lambda_argument() -> Result<(), String> {
        use crate::lf_parse::Parser;
        let mut k = Kernel::new(100_000);
        let source = "f : type = let fam : (0 g : nat -> nat) -> type = g => lt (g 1) 2 in fam (x => x)\n\
            %check decide : f\n\
            g : type = let fam : (0 g : nat -> type) -> type = g => g 3 in fam (n => nat)\n\
            %check 1 : g\n\
            h : nat -> type = n => let fam : (0 g : nat -> type) -> type = g => (0 n : nat) -> g n in fam (m => lt n m)\n\
            %check (n x => x) : (0 n : nat) -> h n -o h n";
        Parser::new(source)?.run(&mut k, false)?;
        for source in [
            "bad : type = let fam : (0 g : nat -> type) -> type = g => g 3 in fam (n => n)",
            "bad : type = let fam : (0 g : nat -> type) -> type = g => nat in fam (n => n)",
            "bad : type = let fam : (0 g : nat -> type) -> type = g => (x => nat) 3 in fam (n => nat)",
        ] {
            assert!(Parser::new(source)?.run(&mut k, false).is_err(), "{source}");
            assert!(!k.declared("bad"));
        }
        Ok(())
    }

    #[test]
    fn group_heads_retain_explicit_and_numeric_arguments() -> Result<(), String> {
        use crate::lf_parse::Parser;
        let mut k = Kernel::new(100_000);
        let source = "id : {0 a : type} -> a -o a = a x => x\n\
            x : nat = (let other = 0 in id) {nat} 3\n\
            y : int = (let other = 0 in add) 1 (-2)\n\
            z : int = (let one = 1 in add one) (-2)";
        Parser::new(source)?.run(&mut k, false)?;
        for source in [
            "bad = (let v : nat = unit in id) {nat} 1",
            "bad = (let v = 3 in id) {nat} v",
            "bad = (let v = 0 in x => x) 1",
        ] {
            assert!(Parser::new(source)?.run(&mut k, false).is_err(), "{source}");
            assert!(!k.declared("bad"));
        }
        Ok(())
    }

    #[test]
    fn aliases_propagate_parameter_constraints() -> Result<(), String> {
        use crate::lf_parse::Parser;
        let mut k = Kernel::new(100_000);
        let source = "f : let t = A in t -o t\nf x = x\n%check f 8 : nat\n\
            g : let t = A in let u = t in u -o u\ng x = x\n%check g 9 : nat\n\
            h : let t = F in t 0 -o t 0\nh x = x\n%check h {n => nat} 9 : nat";
        Parser::new(source)?.run(&mut k, false)?;
        for source in [
            "bad : let t = A in nat",
            "bad : let t : nat = A in t -o t",
            "bad : let t = A in lt t 1 -o t",
        ] {
            assert!(Parser::new(source)?.run(&mut k, false).is_err(), "{source}");
            assert!(!k.declared("bad"));
        }
        Ok(())
    }
}

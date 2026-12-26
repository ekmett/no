//! A class is a nominal LF family. Its methods are ordinary checked
//! projections, with an erased carrier and an unrestricted dictionary.
use super::{Binder, Id, Kernel, Node, Parser, Qty, TYPE};
use std::collections::HashSet;
use std::sync::Arc;

// Share the same balanced shape for the family and the instance term.
// A single field needs no wrapper, even when its own type is additive.
pub(super) fn bundle(
    k: &mut Kernel,
    fields: &[Id],
    join: fn(Id, Id) -> Node,
) -> Result<Id, String> {
    match fields {
        [] => Err("expected at least one class method".into()),
        [field] => Ok(*field),
        _ => {
            let (ls, rs) = Kernel::method_halves(fields);
            let l = bundle(k, ls, join)?;
            let r = bundle(k, rs, join)?;
            Ok(k.push(join(l, r)))
        }
    }
}

// Follow the same partition through the checked field types and the
// dictionary variable. The count determines where a method begins.
fn project(
    k: &mut Kernel,
    mut fields: Id,
    mut value: Id,
    mut methods: &[Id],
    mut index: usize,
) -> Result<(Id, Id), String> {
    while methods.len() > 1 {
        let Node::With(l, r) = k.node(fields) else {
            return Err("expected an additive class dictionary".into());
        };
        let (first, second) = Kernel::method_halves(methods);
        let left = index < first.len();
        value = k.push(Node::Proj(left, value));
        if left {
            fields = l;
            methods = first;
        } else {
            fields = r;
            methods = second;
            index -= first.len();
        }
    }
    Ok((fields, value))
}

// Instantiate the existing dependent eliminator at the family of
// method tuples. In the caller's context the carrier is #1 and the
// dictionary is #0. The single branch returns its payload unchanged.
fn unpack(k: &mut Kernel, full: &str, case: Id, fields: Id, domain: Id) -> Result<Id, String> {
    let tuple = k.weaken(fields, 1)?;
    let motive = k.lambda("dict".into(), tuple);
    let motive = k.lambda("a".into(), motive);
    let carrier = k.push(Node::Var(1));
    let dictionary = k.push(Node::Var(0));
    let branch = k.lambda("fields".into(), dictionary);
    let branch = k.lambda("a".into(), branch);
    let body = [motive, carrier, dictionary, branch]
        .into_iter()
        .fold(case, |f, x| k.push(Node::App(f, x)));
    // Check the entire elimination once. Each accessor then checks just
    // its projection from a single use of the dictionary.
    let body = k.lambda("dict".into(), body);
    let body = k.lambda("a".into(), body);
    let arrow = k.push(Node::Pi(Qty::One, domain, tuple, Binder::Arrow));
    let ty = k.push(Node::Pi(Qty::Zero, TYPE, arrow, Binder::Implicit));
    k.check_closed(ty, TYPE, false)?;
    k.check_closed(body, ty, true)?;
    let unpack = k.declare(&format!("@class::unpack::{full}"), ty, Some(body))?;
    let head = k.push(Node::App(unpack, carrier));
    Ok(k.push(Node::App(head, dictionary)))
}

impl Parser {
    pub(super) fn lower_class(
        &mut self,
        k: &mut Kernel,
        site: usize,
        param: usize,
        methods: Vec<(usize, Id)>,
    ) -> Result<String, String> {
        let mut names = HashSet::new();
        for pos in std::iter::once(site).chain(methods.iter().map(|&(pos, _)| pos)) {
            let name = self.tokens[pos].text.as_str();
            if !names.insert(name)
                || self.scope.contains_key(name)
                || self.rules.contains(name)
                || k.declared(name)
            {
                self.at = pos;
                return Err(format!("duplicate LF name {name}"));
            }
        }

        // Elaborate the signatures together under their original carrier.
        let carrier = self.tokens[param].text.clone();
        let raw: Vec<_> = methods.iter().map(|&(_, ty)| ty).collect();
        let fields = bundle(k, &raw, Node::With)?;
        let body = k.lambda(carrier.clone(), fields);
        let kind = k.push(Node::Pi(Qty::Zero, TYPE, TYPE, Binder::Arrow));
        let body = self.elaborate(k, body, Some(kind))?;
        k.check_closed(body, kind, false)?;
        let Node::Lam(_, fields) = k.node(body) else {
            return Err("expected a dictionary family".into());
        };

        let name = self.tokens[site].text.clone();
        let full = format!("{}{name}", self.prefix);
        let family = k.declare(&full, kind, None)?;
        let a = k.push(Node::Var(0));
        let dictionary = k.push(Node::App(family, a));
        let result = k.weaken(dictionary, 1)?;
        let arrow = k.push(Node::Pi(Qty::One, fields, result, Binder::Arrow));
        let ty = k.push(Node::Pi(Qty::Zero, TYPE, arrow, Binder::Implicit));
        k.check_closed(ty, TYPE, false)?;
        let ctor = k.declare(&format!("@class::ctor::{full}"), ty, None)?;
        let [_, case, _] = k.close_data_named(family, &[ctor], &format!("@class::elim::{full}"))?;
        let tuple = unpack(k, &full, case, fields, dictionary)?;

        let mut signature = Vec::with_capacity(methods.len());
        for (i, &(pos, _)) in methods.iter().enumerate() {
            let (field, value) = project(k, fields, tuple, &raw, i)?;
            let result = k.weaken(field, 1)?;
            let tail = k.push(Node::Pi(Qty::Many, dictionary, result, Binder::Implicit));
            let ty = k.push(Node::Pi(Qty::Zero, TYPE, tail, Binder::Implicit));
            let binder = if carrier == "dict" {
                "instance"
            } else {
                "dict"
            };
            let get = k.lambda(binder.into(), value);
            let get = k.lambda(carrier.clone(), get);
            k.check_closed(ty, TYPE, false)?;
            k.check_closed(get, ty, true)?;
            let method = self.tokens[pos].text.clone();
            let full = format!("{}{method}", self.prefix);
            let id = k.declare(&full, ty, Some(get))?;
            self.register(k, &full, ty, id, self.tokens[pos].line)?;
            signature.push((method, field));
        }
        k.register_class(family, ctor, signature)?;
        if !self.prefix.is_empty() {
            let scope = Arc::make_mut(&mut self.scope);
            for pos in std::iter::once(site).chain(methods.iter().map(|&(pos, _)| pos)) {
                let short = &self.tokens[pos].text;
                scope.insert(short.clone(), format!("{}{short}", self.prefix));
            }
        }
        Ok(format!("%class {name}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write;

    #[test]
    fn projections_follow_declaration_order() -> Result<(), String> {
        for n in [1, 2, 3, 7, 16, 17] {
            let mut source = String::from("color : type\n");
            for i in 0..n {
                writeln!(source, "c{i} : color").unwrap();
            }
            source.push_str("%class tones dict where\n");
            for i in 0..n {
                writeln!(source, "  tone{i} : dict").unwrap();
            }
            source.push_str("%instance tones color where\n");
            for i in (0..n).rev() {
                writeln!(source, "  tone{i} = c{i}").unwrap();
            }

            let mut k = Kernel::new(1_000_000);
            Parser::new(&source)?.run(&mut k, false)?;
            let carrier = k.lookup("color")?;
            let family = k.lookup("tones")?;
            let dictionary = k.canonical_instance(family, carrier)?.unwrap();
            for i in 0..n {
                let method = k.lookup(&format!("tone{i}"))?;
                let method = k.push(Node::App(method, carrier));
                let value = k.push(Node::App(method, dictionary));
                k.check_closed(value, carrier, true)?;
                let expected = k.lookup(&format!("c{i}"))?;
                assert!(k.equal(value, expected)?, "field {i} of {n}");
            }
        }
        Ok(())
    }
}

//! Align surface applications with elaborated LF spines. The same
//! declaration determines both where search inserts a fresh index and
//! where reconstruction must put braces around its value.
use super::{Binder, Frame, HashMap, HeadIndex, Id, Kernel, Node, Program, Query, Term};

struct Parameter {
    implicit: bool,
    first_order: bool,
}

#[derive(Default)]
pub(super) struct Signatures(HashMap<String, Vec<Parameter>>);

impl Signatures {
    fn parameters(&mut self, k: &mut Kernel, name: &str) -> Result<&[Parameter], String> {
        if !self.0.contains_key(name) {
            let Ok(head) = k.lookup(name) else {
                return Ok(&[]);
            };
            let mut ty = k.constant_type(head);
            let mut fields = Vec::new();
            loop {
                let shape = k.whnf(ty)?;
                let Node::Pi(_, domain, body, binder) = k.node(shape) else {
                    break;
                };
                let domain = k.whnf(domain)?;
                fields.push(Parameter {
                    implicit: binder == Binder::Implicit,
                    first_order: k.rigid_head(domain).is_some() || domain == crate::lf::TYPE,
                });
                ty = body;
            }
            self.0.insert(name.to_owned(), fields);
        }
        Ok(&self.0[name])
    }
}

pub(super) struct Expansion {
    slot: Id,
    args: Vec<Option<Id>>,
}

impl Frame<'_> {
    // Clause heads already contain elaborated LF applications. Align only
    // a typed query with those spines. At a function domain a short spine
    // may already denote the desired partial application.
    pub(super) fn expansions(
        &self,
        k: &mut Kernel,
        signatures: &mut Signatures,
        root: Id,
    ) -> Result<Vec<Expansion>, String> {
        let mut result = Vec::new();
        if !matches!(&self.nodes[root], Term::Call(name, _) if k.declared(name)) {
            if !self.braced.is_empty() {
                return Err("braced arguments require a typed query".into());
            }
            return Ok(result);
        }
        let mut pending = vec![(root, true)];
        while let Some((slot, saturated)) = pending.pop() {
            let (name, args) = match &self.nodes[slot] {
                Term::Call(name, args) => (name, args),
                Term::Cons(x, xs) => {
                    pending.extend([(*x, false), (*xs, false)]);
                    continue;
                }
                Term::Apply(_, args) => {
                    pending.extend(args.iter().map(|&x| (x, false)));
                    continue;
                }
                _ => continue,
            };
            let fields = signatures.parameters(k, name)?;
            let marked = self.braced.get(&slot);
            let short = saturated
                && fields.len() > args.len()
                && fields.iter().filter(|p| !p.implicit).count() == args.len();
            if marked.is_none() && !short {
                // The complete positional form includes all indices.
                pending.extend(
                    args.iter()
                        .enumerate()
                        .map(|(i, &x)| (x, fields.get(i).is_some_and(|p| p.first_order))),
                );
                continue;
            }
            let mut expanded = Vec::new();
            let mut pos = 0;
            for field in fields {
                if !saturated && pos == args.len() {
                    break;
                }
                let written = marked.is_some_and(|xs| xs.contains(&pos));
                if field.implicit && !written {
                    expanded.push(None);
                    continue;
                }
                if !field.implicit && written {
                    return Err(format!(
                        "braced argument at an explicit parameter of {name}"
                    ));
                }
                let &arg = args.get(pos).ok_or("wrong query arity")?;
                pending.push((arg, field.first_order));
                expanded.push(Some(arg));
                pos += 1;
            }
            if pos != args.len() {
                return Err(format!(
                    "unexpected braced argument or wrong arity for {name}"
                ));
            }
            if expanded.len() != args.len() {
                result.push(Expansion {
                    slot,
                    args: expanded,
                });
            }
        }
        Ok(result)
    }
}

impl Query {
    // ANF has already numbered source variables and computations. Fresh
    // implicit fields occupy new slots, so sharing and input order survive.
    pub(super) fn expand(&mut self, expansions: Vec<Expansion>, ids: &[Id]) -> Result<(), String> {
        if !expansions.is_empty() {
            let mut pattern = self.nodes.clone();
            for Expansion { slot, args } in expansions {
                let mut expanded = Vec::new();
                for arg in args {
                    expanded.push(match arg {
                        Some(x) => ids[x],
                        None => {
                            let fresh = pattern.len();
                            pattern.push(Term::Free);
                            fresh
                        }
                    });
                }
                let Term::Call(_, xs) = &mut pattern[ids[slot]] else {
                    return Err("expected a declared LF application".into());
                };
                *xs = expanded;
            }
            self.pattern = Some(pattern);
        }

        Ok(())
    }
}

impl Program {
    pub fn implicit(&self, name: &str, i: usize) -> bool {
        self.signatures
            .0
            .get(name)
            .and_then(|fields| fields.get(i))
            .is_some_and(|p| p.implicit)
    }

    // Once closed scalars have been reified, check the remaining names
    // at every depth. A private index may be inside a constructed result.
    pub(super) fn resolve_visibility(
        &mut self,
        k: &mut Kernel,
        visible: impl Fn(&str) -> bool,
    ) -> Result<(), String> {
        for c in self.clauses.iter_mut().filter(|c| c.constructor.is_some()) {
            for (i, node) in c.nodes.iter().enumerate() {
                if let Term::Call(name, args) = node {
                    if !visible(name) {
                        c.indices.push((i, HeadIndex::Private));
                    } else if !args.is_empty() {
                        self.signatures.parameters(k, name)?;
                    }
                }
            }
            c.indices.sort_unstable_by_key(|&(i, _)| i);
            c.indices.dedup_by_key(|v| v.0);
        }
        Ok(())
    }
}

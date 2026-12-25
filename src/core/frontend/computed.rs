//! Computed source arguments require an assignment of the original arithmetic
//! variables. Replay evaluates every source definition in first-use order.
use super::{builtin, HashMap, HeadIndex, Id, Kernel, Node, Program, Query, Term, Word};
use crate::anf;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
pub(super) struct Value {
    number: Word,
    // A signed LF value cannot narrow back to nat, even if nonnegative.
    pub(super) signed: bool,
}

impl Value {
    fn literal(self) -> Term {
        if self.signed {
            Term::Integer(self.number)
        } else {
            Term::Num(self.number)
        }
    }

    pub(super) fn matches(self, k: &mut Kernel, term: Id) -> Result<bool, String> {
        Ok(scalar(k, term)?
            .is_some_and(|actual| actual.number == self.number && (!self.signed || actual.signed)))
    }
}

fn scalar(k: &mut Kernel, id: Id) -> Result<Option<Value>, String> {
    let value = k.whnf(id)?;
    Ok(match k.node(value) {
        Node::Num(number) => Some(Value {
            number,
            signed: false,
        }),
        Node::Integer(number) => Some(Value {
            number,
            signed: true,
        }),
        _ => None,
    })
}

fn closed(k: &mut Kernel, decl: Id) -> Result<Option<Value>, String> {
    if !matches!(
        k.whnf(k.constant_type(decl))?,
        crate::lf::NAT | crate::lf::INT
    ) {
        return Ok(None);
    }
    scalar(k, decl)
}

fn resolve(
    k: &mut Kernel,
    values: &mut HashMap<Id, Option<Value>>,
    decl: Id,
) -> Result<Option<Value>, String> {
    if let Some(&v) = values.get(&decl) {
        return Ok(v);
    }
    let value = closed(k, decl)?;
    values.insert(decl, value);
    Ok(value)
}

pub(super) type Applications = BTreeMap<Id, (Id, Option<Value>, bool)>;

// A closed scalar application is checked while the source signature is
// stable. Open arguments, partial calls, and non-scalar results remain
// ordinary syntax. Never contract a function past a missing argument.
pub(super) fn applications(
    k: &mut Kernel,
    nodes: &[Term],
    scope: &super::Scope,
) -> Result<Applications, String> {
    use crate::lf::{INT, NAT};
    let mut results = Applications::new();
    let mut known = HashMap::new();
    'calls: for (i, node) in nodes.iter().enumerate() {
        let Term::Call(name, args) = node else {
            continue;
        };
        if args.is_empty() || !k.declared(name) || !crate::lf_parse::visible(scope, name) {
            continue;
        }
        let head = k.lookup(name)?;
        if k.definition(head).is_none() {
            continue;
        }
        let mut ty = k.constant_type(head);
        let mut domains = Vec::new();
        for _ in args {
            k.tick()?;
            let kind = k.whnf(ty)?;
            let Node::Pi(_, dom, rest, binder) = k.node(kind) else {
                continue 'calls;
            };
            if binder == super::Binder::Implicit || !k.fixed_under(rest, 0) {
                continue 'calls;
            }
            let domain = k.whnf(dom)?;
            if !matches!(domain, NAT | INT) {
                continue 'calls;
            }
            domains.push(domain);
            ty = rest;
        }
        let result = k.whnf(ty)?;
        if !matches!(result, NAT | INT) {
            continue;
        }
        results.insert(i, (head, None, result == INT));
        let mut values = Vec::new();
        for (&arg, domain) in args.iter().zip(domains) {
            let value = match &nodes[arg] {
                Term::Num(number) => Value {
                    number: *number,
                    signed: false,
                },
                Term::Integer(number) => Value {
                    number: *number,
                    signed: true,
                },
                Term::Call(f, xs)
                    if xs.is_empty() && k.declared(f) && crate::lf_parse::visible(scope, f) =>
                {
                    let Some(v) = resolve(k, &mut known, k.lookup(f)?)? else {
                        continue 'calls;
                    };
                    v
                }
                _ => {
                    let Some(&(_, Some(v), _)) = results.get(&arg) else {
                        continue 'calls;
                    };
                    v
                }
            };
            values.push(match domain {
                NAT if !value.signed => Node::Num(value.number),
                INT => Node::Integer(value.number),
                _ => continue 'calls,
            });
        }
        let mut term = head;
        for value in values {
            let arg = k.push(value);
            term = k.push(Node::App(term, arg));
        }
        if let Some(value) = scalar(k, term)? {
            results.insert(i, (head, Some(value), result == INT));
        }
    }
    Ok(results)
}

impl Program {
    // Clause projection rewinds temporary integers. Resolve the actual
    // declaration indices in the completed signature before search clones
    // its number pool. No private name is looked up on behalf of the caller.
    pub(crate) fn resolve_heads(&mut self, k: &mut Kernel) -> Result<(), String> {
        let scope = self.scope.clone();
        let visible = |name: &str| crate::lf_parse::visible(&scope, name);
        if self
            .queries
            .iter()
            .any(|q| q.computed.signed.contains(&None))
        {
            return Err("computed argument requires nat but its arithmetic is signed".into());
        }
        let dependent = self.queries.iter().any(|q| {
            q.delayed.is_some()
                || !q.computed.signed.is_empty()
                || q.computed.natural.iter().any(|(_, ty)| ty.is_some())
        });
        let mut known = HashMap::new();
        for c in &mut self.clauses {
            if c.constructor.is_none() {
                continue;
            }
            // These slots carry the declaration IDs of operands in the
            // checked LF term. No name resolution takes place here.
            let mut pending = false;
            for (slot, node) in c.nodes.iter_mut().enumerate() {
                match node {
                    Term::Scalar(decl) => {
                        *node =
                            resolve(k, &mut known, *decl)?.map_or(Term::Pending, Value::literal);
                    }
                    Term::Atom(decl, name) => {
                        if let Some(v) = resolve(k, &mut known, *decl)? {
                            if !visible(name) {
                                *node = v.literal();
                                continue;
                            }
                            c.indices.push((slot, HeadIndex::Named(v.number)));
                        }
                        *node = Term::Call(std::mem::take(name), Vec::new());
                    }
                    _ => (),
                }
                pending |= matches!(node, Term::Pending);
            }
            for (slot, (_, value, _)) in applications(k, &c.nodes, &scope)? {
                c.indices
                    .push((slot, HeadIndex::Applied(value.map(|v| v.number))));
            }
            if pending {
                // In particular, an opaque equality cannot become a call
                // to first-order unification. Other guards remain live.
                for &goal in &c.body {
                    let rhs = match c.nodes[goal] {
                        Term::Define(_, rhs) => rhs,
                        _ => goal,
                    };
                    let Term::Call(_, args) = &c.nodes[rhs] else {
                        continue;
                    };
                    if args.iter().any(|&x| matches!(c.nodes[x], Term::Pending)) {
                        c.nodes[goal] = Term::Pending;
                    }
                }
            }
        }
        self.resolve_visibility(k, visible, dependent)
    }
}

#[derive(Default)]
pub(super) struct Operands {
    inputs: Vec<Id>,
    // A missing selector means the domain is statically natural.
    natural: Vec<(Id, Option<Id>)>,
    // An explicitly signed expression requires its selected domain to be int.
    pub(super) signed: Vec<Option<Id>>,
    // Query coordinate, source declaration and exact LF value.
    constants: BTreeMap<Id, (Id, Value)>,
    indices: Vec<(Id, HeadIndex)>,
}

impl Operands {
    pub(super) fn install(&mut self, applied: &Applications, ids: &[Id]) {
        for (&slot, &(head, v, _)) in applied {
            let id = ids[slot];
            self.indices
                .push((id, HeadIndex::Applied(v.map(|n| n.number))));
            if let Some(value) = v {
                self.constants.insert(id, (head, value));
            }
        }
        // State::head_index searches the final ANF coordinates.
        self.indices.sort_unstable_by_key(|&(slot, _)| slot);
        self.indices.dedup_by_key(|entry| entry.0);
    }
    pub(super) fn instantiate(&self, heap: &mut Vec<Term>, setup: &mut Vec<Id>) {
        for (&slot, &(_, v)) in &self.constants {
            if matches!(&heap[slot], Term::Call(_, args) if args.is_empty()) {
                heap[slot] = Term::Num(v.number);
            }
        }
        for &(input, domain) in &self.natural {
            setup.push(heap.len());
            heap.push(match domain {
                None => Term::Call(builtin::NATURAL.into(), vec![input]),
                Some(ty) => Term::Call(builtin::INPUT_DOMAIN.into(), vec![ty, input]),
            });
        }
        for &ty in self.signed.iter().flatten() {
            setup.push(heap.len());
            heap.push(Term::Call(builtin::INPUT_DOMAIN.into(), vec![ty]));
        }
    }
}

impl Query {
    // Substitute just the closed operands checked in the source scope.
    // Keep the source nodes, signed sorts, cast sites and wire IDs intact.
    pub fn resolved_nodes(&self) -> Cow<'_, [Term]> {
        let mut nodes = Cow::Borrowed(self.nodes.as_slice());
        for (&slot, &(_, value)) in &self.computed.constants {
            nodes.to_mut()[slot] = value.literal();
        }
        nodes
    }

    pub fn application_indices(&self) -> &[(Id, HeadIndex)] {
        &self.computed.indices
    }

    pub fn inputs(&self) -> &[Id] {
        &self.computed.inputs
    }

    pub fn natural_inputs(&self) -> impl Iterator<Item = Id> + '_ {
        self.computed
            .natural
            .iter()
            .filter_map(|&(id, ty)| ty.is_none().then_some(id))
    }

    pub(crate) fn constants(&self) -> impl Iterator<Item = Id> + '_ {
        self.computed.constants.values().map(|&(decl, _)| decl)
    }

    // A direct comparison and a nested expression check a closed scalar
    // against exactly the same source value and sort.
    pub(super) fn scalar_operand(&self, id: Id) -> Option<Value> {
        Some(match self.nodes.get(id)? {
            Term::Num(number) => Value {
                number: *number,
                signed: false,
            },
            Term::Integer(number) => Value {
                number: *number,
                signed: true,
            },
            Term::Call(..) => self.computed.constants.get(&id)?.1,
            _ => return None,
        })
    }

    fn definition(&self, goal: Id) -> Result<(Id, &str, &[Id]), String> {
        if let Term::Define(out, rhs) = self.nodes[goal] {
            if let Term::Call(name, args) = &self.nodes[rhs] {
                return Ok((out, name, args));
            }
        }
        Err("invalid computed query definition".into())
    }

    fn operand(&self, id: Id) -> (Id, bool) {
        match &self.nodes[id] {
            Term::Call(f, xs) if f == "of_nat" && xs.len() == 1 => (xs[0], true),
            _ => (id, false),
        }
    }

    // ANF numbers variables by first occurrence. Visiting uses before
    // definitions removes every temporary, even one shared by several uses.
    pub(super) fn resolve_operands(
        &mut self,
        k: &mut Kernel,
        roots: Vec<(Id, Option<Id>)>,
    ) -> Result<(), String> {
        let mut slots = BTreeSet::new();
        let mut natural = HashMap::<Id, BTreeSet<Option<Id>>>::new();
        for (out, domain) in roots {
            natural.entry(out).or_default().insert(domain);
        }
        // Constructor fields and arithmetic operands have the same
        // scalar interpretation, including inside nested lists.
        for (id, node) in self.nodes.iter().enumerate() {
            if matches!(node, Term::Call(_, args) if args.is_empty()) {
                slots.insert(id);
            }
        }
        for &g in self.setup.iter().rev() {
            let (out, _, args) = self.definition(g)?;
            slots.remove(&out);
            // Replay propagates signed input sorts to their results.
            // A single natural use therefore constrains all contributing
            // source inputs, even for a shared intermediate.
            let required = natural.remove(&out);
            for &arg in args {
                let (id, cast) = self.operand(arg);
                slots.insert(id);
                if cast {
                    natural.entry(id).or_default().insert(None);
                } else if let Some(domains) = &required {
                    natural
                        .entry(id)
                        .or_default()
                        .extend(domains.iter().copied());
                }
            }
        }
        let mut known = HashMap::new();
        for id in slots {
            match &self.nodes[id] {
                Term::Free => {
                    self.computed.inputs.push(id);
                    if let Some(domains) = natural.remove(&id) {
                        if domains.contains(&None) {
                            self.computed.natural.push((id, None));
                        } else {
                            self.computed
                                .natural
                                .extend(domains.into_iter().map(|ty| (id, ty)));
                        }
                    }
                }
                Term::Call(name, args) if args.is_empty() => {
                    // Names have passed source scope resolution. An opaque
                    // declaration cannot turn into a witness slot.
                    if let Ok(decl) = k.lookup(name) {
                        if let Some(value) = resolve(k, &mut known, decl)? {
                            if value.signed {
                                if let Some(domains) = natural.remove(&id) {
                                    self.computed.signed.extend(domains);
                                }
                            }
                            self.computed.constants.insert(id, (decl, value));
                        }
                    }
                }
                _ => (),
            }
        }
        Ok(())
    }

    pub(super) fn check_calculations(
        &self,
        k: &mut Kernel,
        bound: &HashMap<Id, Id>,
        results: &HashMap<Id, Vec<Id>>,
        inputs: &[Word],
    ) -> Result<(), String> {
        if inputs.len() != self.inputs().len() {
            return Err("wrong number of computed query inputs".into());
        }
        if self.setup.is_empty() {
            return Ok(());
        }
        let mut values = HashMap::new();
        for (&id, &number) in self.inputs().iter().zip(inputs) {
            let mut v = Value {
                number,
                signed: k.pool.negative(number),
            };
            if let Some(&term) = bound.get(&id) {
                v = scalar(k, term)?.ok_or("expected a scalar computed input")?;
                if v.number != number {
                    return Err("computed input disagrees with the source query".into());
                }
            }
            values.insert(id, v);
        }
        for &g in &self.setup {
            k.tick()?;
            let (out, name, args) = self.definition(g)?;
            let read = |arg| -> Result<Value, String> {
                let (id, cast) = self.operand(arg);
                let mut v = self
                    .scalar_operand(id)
                    .or_else(|| values.get(&id).copied())
                    .ok_or("missing or opaque computed operand")?;
                if cast {
                    if v.signed || k.pool.negative(v.number) {
                        return Err("computed of_nat expects a natural".into());
                    }
                    v.signed = true;
                }
                Ok(v)
            };
            let value = match args {
                [x] if name == builtin::REIFY => read(*x)?,
                [x, y] => {
                    let a = read(*x)?;
                    let b = read(*y)?;
                    let op = anf::arithmetic(name, 2).ok_or("unknown computed operator")?;
                    let number = anf::eval(&mut k.pool, op, a.number, b.number)
                        .ok_or("undefined computed argument")?;
                    Value {
                        number,
                        signed: anf::signed_result(name, 2, a.signed || b.signed),
                    }
                }
                _ => return Err("invalid computed operator arity".into()),
            };
            for &term in &results[&out] {
                if !value.matches(k, term)? {
                    return Err("computed argument disagrees with the source query or sort".into());
                }
            }
            values.insert(out, value);
        }
        Ok(())
    }
}

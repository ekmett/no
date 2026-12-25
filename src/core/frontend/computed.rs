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
    signed: bool,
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

impl Program {
    // Clause projection rewinds temporary integers. Resolve the actual
    // declaration indices in the completed signature before search clones
    // its number pool. No private name is looked up on behalf of the caller.
    pub(crate) fn resolve_heads(&mut self, k: &mut Kernel) -> Result<(), String> {
        let scope = self.scope.clone();
        let visible = |name: &str| crate::lf_parse::visible(&scope, name);
        let mut known = HashMap::new();
        for c in &mut self.clauses {
            let Some(label) = c.constructor.as_deref() else {
                continue;
            };
            // These slots carry the declaration IDs of operands in the
            // checked LF term. No name resolution takes place here.
            let mut pending = false;
            for node in &mut c.nodes {
                if let Term::Scalar(decl) = *node {
                    *node = resolve(k, &mut known, decl)?.map_or(Term::Pending, Value::literal);
                }
                pending |= matches!(node, Term::Pending);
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
            let bare = |&id: &Id| matches!(&c.nodes[id],Term::Call(_,args) if args.is_empty());
            if !visible(label) || !c.head.iter().any(bare) {
                continue;
            }
            let constructor = k.lookup(label)?;
            let mut goal = k.constant_type(constructor);
            while let Node::Pi(_, _, body, _) = k.node(goal) {
                goal = body;
            }
            c.indices.clear();
            for &slot in c.head.iter().rev() {
                let Node::App(f, arg) = k.node(goal) else {
                    return Err("missing checked index".into());
                };
                goal = f;
                let Term::Call(name, args) = &c.nodes[slot] else {
                    continue;
                };
                if !args.is_empty() {
                    continue;
                }
                let decl = match k.node(arg) {
                    Node::App(cast, x) if cast == k.of_nat => x,
                    _ => arg,
                };
                if !matches!(k.node(decl), Node::Const) || k.spelling(decl) != Some(name.as_str()) {
                    continue;
                }
                match (resolve(k, &mut known, decl)?, visible(name)) {
                    (Some(v), true) => c.indices.push((slot, HeadIndex::Named(v.number))),
                    (Some(v), false) => c.nodes[slot] = v.literal(),
                    (None, _) => (),
                }
            }
        }
        self.resolve_visibility(k, visible)
    }
}

#[derive(Default)]
pub(super) struct Operands {
    inputs: Vec<Id>,
    // Query coordinate, source declaration and exact LF value.
    constants: BTreeMap<Id, (Id, Value)>,
}

impl Operands {
    pub(super) fn instantiate(&self, heap: &mut [Term]) {
        for (&slot, &(_, v)) in &self.constants {
            heap[slot] = Term::Num(v.number);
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

    pub fn inputs(&self) -> &[Id] {
        &self.computed.inputs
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
            Term::Call(_, args) if args.is_empty() => self.computed.constants.get(&id)?.1,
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
    pub(super) fn resolve_operands(&mut self, k: &mut Kernel) -> Result<(), String> {
        let mut slots = BTreeSet::new();
        // Direct indices and arithmetic operands use the same scalar
        // interpretation. A bare query variable already appears in the goal.
        if let Term::Call(_, args) = &self.nodes[self.root] {
            for &arg in args {
                let (id, _) = self.operand(arg);
                if matches!(self.nodes[id], Term::Call(_, _)) {
                    slots.insert(id);
                }
            }
        }
        for &g in self.setup.iter().rev() {
            let (out, _, args) = self.definition(g)?;
            slots.remove(&out);
            for &arg in args {
                slots.insert(self.operand(arg).0);
            }
        }
        for id in slots {
            match &self.nodes[id] {
                Term::Free => self.computed.inputs.push(id),
                Term::Call(name, args) if args.is_empty() => {
                    // Names have passed source scope resolution. An opaque
                    // declaration cannot turn into a witness slot.
                    if let Ok(decl) = k.lookup(name) {
                        if let Some(value) = closed(k, decl)? {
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
            if let Some(&term) = bound.get(&out) {
                if !value.matches(k, term)? {
                    return Err("computed argument disagrees with the source query or sort".into());
                }
            }
            values.insert(out, value);
        }
        Ok(())
    }
}

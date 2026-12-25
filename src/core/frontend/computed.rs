//! Computed source arguments require an assignment of the original arithmetic
//! variables. Replay evaluates every source definition in first-use order.
use super::{builtin, HashMap, Id, Kernel, Node, Query, Term, Word};
use crate::anf;
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
struct Value {
    number: Word,
    // A signed LF value cannot narrow back to nat, even if nonnegative.
    signed: bool,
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

#[derive(Default)]
pub(super) struct Operands {
    inputs: Vec<Id>,
    // Query coordinate, source declaration and exact LF value.
    constants: Vec<(Id, Id, Value)>,
}

impl Operands {
    pub(super) fn instantiate(&self, heap: &mut [Term]) {
        for &(slot, _, v) in &self.constants {
            heap[slot] = Term::Num(v.number);
        }
    }
}

impl Query {
    pub fn inputs(&self) -> &[Id] {
        &self.computed.inputs
    }

    pub(crate) fn constants(&self) -> impl Iterator<Item = Id> + '_ {
        self.computed.constants.iter().map(|&(_, decl, _)| decl)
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
                Term::Call(name, args) if args.is_empty() && k.declared(name) => {
                    // Names have passed source scope resolution. An opaque
                    // declaration cannot turn into a witness slot.
                    let decl = k.lookup(name)?;
                    if let Some(v) = scalar(k, decl)? {
                        self.computed.constants.push((id, decl, v));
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
        let mut values: HashMap<_, _> = self
            .computed
            .constants
            .iter()
            .map(|&(slot, _, value)| (slot, value))
            .collect();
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
                let mut v = match self.nodes[id] {
                    Term::Num(number) => Value {
                        number,
                        signed: false,
                    },
                    Term::Integer(number) => Value {
                        number,
                        signed: true,
                    },
                    _ => *values
                        .get(&id)
                        .ok_or("missing or opaque computed operand")?,
                };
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
                        signed: a.signed || b.signed || anf::signed_arithmetic(name, 2).is_some(),
                    }
                }
                _ => return Err("invalid computed operator arity".into()),
            };
            if let Some(&term) = bound.get(&out) {
                let actual = scalar(k, term)?.ok_or("expected a scalar computed argument")?;
                if actual.number != value.number || (value.signed && !actual.signed) {
                    return Err("computed argument disagrees with the source query or sort".into());
                }
            }
            values.insert(out, value);
        }
        Ok(())
    }
}

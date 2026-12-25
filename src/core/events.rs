//! A fixed-width derivation for the nondependent arrow and additive fragment.
//! The checked source supplies the goal and the types of constants. The DAG
//! supplies syntax only. No LF proof-term checker runs to justify an event.
//!
//! A row is (rule, code, environment, type, left, right, footprint).
//! Addresses start at one, with zero denoting absence. Code points into the
//! canonical evidence DAG. Other references point into the earlier rows.
//! A shared piece of syntax still produces one derivation per occurrence.

use super::{evidence, Id, Kernel, Modules, Node, Parser, Qty, Signature, TYPE};
use std::collections::HashMap;
use std::fmt::{self, Write};

const HEADER: &str = "NO-EVENTS-1\n";
const LINEAR: usize = 1;
const MANY: usize = 2;

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
struct Row {
    rule: &'static str,
    code: usize,
    env: usize,
    ty: usize,
    left: usize,
    right: usize,
    uses: usize,
}

enum Stream<'a> {
    Emit(String),
    Check(&'a str),
}

// The checker consumes exactly the bytes the producer would emit. This
// requires neither a second event parser nor a copy of the proposed table.
impl Write for Stream<'_> {
    fn write_str(&mut self, piece: &str) -> fmt::Result {
        match self {
            Self::Emit(text) => text.push_str(piece),
            Self::Check(rest) => *rest = rest.strip_prefix(piece).ok_or(fmt::Error)?,
        }
        Ok(())
    }
}

impl Row {
    fn type_node(rule: &'static str, left: usize, right: usize) -> Self {
        Self {
            rule,
            left,
            right,
            ..Self::default()
        }
    }
}

struct Machine<'a> {
    k: &'a mut Kernel,
    graph: &'a evidence::Graph,
    stream: Stream<'a>,
    rows: Vec<Row>,
    // Only immutable types and usage lists are interned. The active stack
    // contains the exact bind rows that a de Bruijn index can address.
    shared: HashMap<Row, usize>,
    types: HashMap<Id, usize>,
    stack: Vec<usize>,
}

impl Machine<'_> {
    // Execute one deterministic transition. Validate the supplied stream
    // online, before making this row addressable by subsequent transitions.
    fn step(&mut self, r: Row) -> Result<usize, String> {
        self.k.tick()?;
        let id = self.rows.len();
        writeln!(
            self.stream,
            "{} {} {} {} {} {} {}",
            r.rule, r.code, r.env, r.ty, r.left, r.right, r.uses
        )
        .map_err(|_| format!("expected {} at event {}", r.rule, id))?;
        self.rows.push(r);
        Ok(id)
    }

    fn share(&mut self, r: Row) -> Result<usize, String> {
        if let Some(&id) = self.shared.get(&r) {
            return Ok(id);
        }
        let id = self.step(r)?;
        self.shared.insert(r, id);
        Ok(id)
    }

    fn code(&self, id: Id) -> Result<usize, String> {
        self.graph
            .index(id)
            .map(|i| i + 1)
            .ok_or_else(|| "missing LF code address".into())
    }

    // Structural equality of this fragment ignores binder names and
    // visibility. The exact source binders remain bound by the input DAG.
    fn ty(&mut self, id: Id) -> Result<usize, String> {
        if let Some(&ty) = self.types.get(&id) {
            return Ok(ty);
        }
        let r = match self.k.node(id) {
            Node::Const if self.k.constant_type(id) == TYPE && self.k.rigid_head(id).is_some() => {
                Row {
                    rule: "atom",
                    code: self.code(id)?,
                    ..Row::default()
                }
            }
            Node::Pi(q, a, b, _) if q != Qty::Zero => Row {
                rule: "arrow",
                ty: if q == Qty::One { LINEAR } else { MANY },
                left: self.ty(a)?,
                right: self.ty(b)?,
                ..Row::default()
            },
            Node::With(a, b) => Row::type_node("with", self.ty(a)?, self.ty(b)?),
            // The graph stores A + B as not (not A & not B). This
            // structural fragment needs no normalization or conversion.
            Node::Not(p) => {
                let Node::With(l, r) = self.k.node(p) else {
                    return Err("expected an additive sum".into());
                };
                let (Node::Not(a), Node::Not(b)) = (self.k.node(l), self.k.node(r)) else {
                    return Err("expected sum components".into());
                };
                Row::type_node("sum", self.ty(a)?, self.ty(b)?)
            }
            _ => return Err("type outside LF event fragment".into()),
        };
        let result = self.share(r)?;
        self.types.insert(id, result);
        Ok(result)
    }

    // A footprint is a strictly descending list of linear bind addresses.
    // Interning (head,tail) makes address equality equivalent to set equality
    // even when two alternatives consume their inputs in opposite orders.
    fn cons(&mut self, left: usize, right: usize) -> Result<usize, String> {
        self.share(Row {
            rule: "use",
            left,
            right,
            ..Row::default()
        })
    }

    fn merge(&mut self, left: usize, right: usize) -> Result<usize, String> {
        if left == 0 || right == 0 {
            return Ok(left.max(right));
        }
        let (x, y) = (self.rows[left], self.rows[right]);
        if x.left == y.left {
            return Err("overlapping linear footprints".into());
        }
        let (head, tail) = if x.left > y.left {
            (x.left, self.merge(x.right, right)?)
        } else {
            (y.left, self.merge(left, y.right)?)
        };
        let uses = self.cons(head, tail)?;
        self.step(Row {
            rule: "merge",
            left,
            right,
            uses,
            ..Row::default()
        })?;
        Ok(uses)
    }

    fn alternatives(&self, left: usize, right: usize) -> Result<usize, String> {
        let uses = self.rows[left].uses;
        if uses != self.rows[right].uses {
            return Err("unequal additive footprints".into());
        }
        Ok(uses)
    }

    fn handler(&mut self, id: Id, domain: usize, goal: usize) -> Result<usize, String> {
        let ty = self.share(Row {
            ty: LINEAR,
            ..Row::type_node("arrow", domain, goal)
        })?;
        self.term(id, Some(ty))
    }

    fn term(&mut self, id: Id, want: Option<usize>) -> Result<usize, String> {
        self.k.tick()?;
        let code = self.code(id)?;
        let env = self.stack.last().copied().unwrap_or(0);
        let expected = self.rows[want.unwrap_or(0)];
        let (rule, ty, left, right, uses) = match self.k.node(id) {
            Node::Const => {
                let ty = self.ty(self.k.constant_type(id))?;
                ("const", ty, 0, 0, 0)
            }
            Node::Var(i) => {
                let at = self
                    .stack
                    .len()
                    .checked_sub(i.saturating_add(1))
                    .ok_or("unbound variable")?;
                let binder = self.stack[at];
                let b = self.rows[binder];
                let uses = if b.right == LINEAR {
                    self.cons(binder, 0)?
                } else {
                    0
                };
                ("var", b.left, binder, 0, uses)
            }
            Node::Lam(_, body) if expected.rule == "arrow" => {
                let ty = want.ok_or("lambda requires a function type")?;
                let binder = self.step(Row {
                    rule: "bind",
                    code,
                    env,
                    ty,
                    left: expected.left,
                    right: expected.ty,
                    uses: 0,
                })?;
                self.stack.push(binder);
                let child = self.term(body, Some(expected.right))?;
                self.stack.pop();
                let mut uses = self.rows[child].uses;
                // The newest binder, when used, is necessarily the head.
                if expected.ty == LINEAR {
                    if self.rows[uses].left != binder {
                        return Err("unused linear binder".into());
                    }
                    uses = self.rows[uses].right;
                }
                ("lam", ty, binder, child, uses)
            }
            Node::App(f, x) => {
                let left = self.term(f, None)?;
                let arrow = self.rows[self.rows[left].ty];
                if arrow.rule != "arrow" {
                    return Err("application expects an arrow".into());
                }
                let right = self.term(x, Some(arrow.left))?;
                let arg = self.rows[right].uses;
                if arrow.ty == MANY && arg != 0 {
                    return Err("unrestricted argument captures a linear variable".into());
                }
                let uses = self.merge(self.rows[left].uses, arg)?;
                ("app", arrow.right, left, right, uses)
            }
            Node::Pair(x, y) => {
                if want.is_some() && expected.rule != "with" {
                    return Err("pair expects an additive type".into());
                }
                let left = self.term(x, want.map(|_| expected.left))?;
                let right = self.term(y, want.map(|_| expected.right))?;
                let (a, b) = (self.rows[left], self.rows[right]);
                (
                    "pair",
                    self.share(Row::type_node("with", a.ty, b.ty))?,
                    left,
                    right,
                    self.alternatives(left, right)?,
                )
            }
            Node::Proj(first, pair) => {
                let left = self.term(pair, None)?;
                let x = self.rows[left];
                let product = self.rows[x.ty];
                if product.rule != "with" {
                    return Err("projection expects an additive type".into());
                }
                if first {
                    ("fst", product.left, left, 0, x.uses)
                } else {
                    ("snd", product.right, left, 0, x.uses)
                }
            }
            Node::Inj(first, x) => {
                let ty = want
                    .filter(|_| expected.rule == "sum")
                    .ok_or("injection expects a sum")?;
                let domain = if first { expected.left } else { expected.right };
                let child = self.term(x, Some(domain))?;
                let tag = if first { "inl" } else { "inr" };
                (tag, ty, child, 0, self.rows[child].uses)
            }
            Node::Cases(s, l, r) => {
                let ty = want.ok_or("cases requires an expected type")?;
                let subject = self.term(s, None)?;
                let sum = self.rows[self.rows[subject].ty];
                if sum.rule != "sum" {
                    return Err("cases expects an additive sum".into());
                }
                let left = self.handler(l, sum.left, ty)?;
                let right = self.handler(r, sum.right, ty)?;
                let uses = self.alternatives(left, right)?;
                // Cases is a sequence of the subject and an additive
                // choice. Each binary step fits the same physical row.
                let arms = self.step(Row {
                    rule: "arms",
                    code,
                    env,
                    ty,
                    left,
                    right,
                    uses,
                })?;
                let merged = self.merge(self.rows[subject].uses, uses)?;
                ("cases", ty, subject, arms, merged)
            }
            _ => return Err("term outside LF event fragment".into()),
        };
        if want.is_some_and(|t| t != ty) {
            return Err("wrong event result type".into());
        }
        self.step(Row {
            rule,
            code,
            env,
            ty,
            left,
            right,
            uses,
        })
    }
}

pub fn run(
    modules: &Modules,
    source: &str,
    dag: &str,
    events: Option<&str>,
    budget: usize,
) -> Result<String, String> {
    let mut parser = Parser::new(source)?;
    let mut k = Kernel::new(budget);
    modules.prepare(&mut parser, &mut k)?;
    let (name, goal) = parser.synthesis_goal(&mut k, Signature::Opaque)?;
    let body = dag
        .strip_prefix(evidence::HEADER)
        .ok_or("expected LF evidence graph")?;
    let (_, term) = evidence::Reader::new(body).judgment(&mut k)?;
    let mut graph = evidence::Graph::new(&parser.scope);
    let t = graph.root(&mut k, goal)?;
    let e = graph.root(&mut k, term)?;
    writeln!(graph.text, "bind {name} {t} {e}").unwrap();
    if dag != graph.text {
        return Err("noncanonical or mismatched LF evidence graph".into());
    }
    let stream = match events {
        Some(s) => Stream::Check(s.strip_prefix(HEADER).ok_or("expected LF event table")?),
        None => Stream::Emit(HEADER.into()),
    };
    let mut machine = Machine {
        k: &mut k,
        graph: &graph,
        stream,
        rows: vec![Row::default()],
        shared: HashMap::new(),
        types: HashMap::new(),
        stack: Vec::new(),
    };
    let target = machine.ty(goal)?;
    let result = machine.term(term, Some(target))?;
    if machine.rows[result].uses != 0 {
        return Err("unconsumed linear footprint".into());
    }
    match machine.stream {
        Stream::Emit(text) => Ok(text),
        Stream::Check("") => Ok(format!("verified {result} events, width 7\n")),
        Stream::Check(_) => Err("extra event material".into()),
    }
}

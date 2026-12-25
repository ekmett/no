//! Fixed-width derivations for arrows, additives and quantified types or natural indices.
//! The checked source supplies the goal and the types of constants. The DAG
//! supplies syntax only. No LF proof-term checker runs to justify an event.
//!
//! A row is (rule, code, environment, type, left, right, footprint).
//! Addresses start at one, with zero denoting absence. Code points into the
//! canonical evidence DAG. Other references point into the earlier rows.
//! A shared piece of syntax still produces one derivation per occurrence.

use super::{evidence, Binder, Id, Kernel, Modules, Node, Parser, Qty, Signature, TYPE};
use crate::lf::{Mark, NAT};
use std::collections::{HashMap, HashSet};
use std::fmt::{self, Write};

const HEADER: &str = "NO-EVENTS-1\n";
const LINEAR: usize = 1;
const MANY: usize = 2;

fn grade(q: Qty) -> usize {
    match q {
        Qty::Zero => 0,
        Qty::One => LINEAR,
        Qty::Many => MANY,
    }
}

fn predicate(k: &Kernel, id: Id) -> bool {
    matches!(k.node(id), Node::Const)
        && k.rigid_head(id).is_some()
        && matches!(
            k.node(k.constant_type(id)),
            Node::Pi(Qty::Many, NAT, TYPE, Binder::Arrow)
        )
}

// A de Bruijn index of i crosses exactly i intervening binders.
fn lookup<T>(scope: &[T], i: usize) -> Result<(&T, &[T]), String> {
    let at = scope
        .len()
        .checked_sub(i.saturating_add(1))
        .ok_or("unbound variable")?;
    Ok((&scope[at], &scope[at + 1..]))
}

// The checked signature fixes how to read a natural domain. An unused
// family alone leaves ordinary object and type quantification unchanged.
fn indexed(k: &Kernel, start: &Mark, goal: Id) -> bool {
    let mut pending = vec![goal];
    pending.extend(k.declarations_since(start).map(|id| k.constant_type(id)));
    let mut seen = HashSet::new();
    while let Some(t) = pending.pop() {
        if !seen.insert(t) {
            continue;
        }
        match k.node(t) {
            Node::Pi(Qty::Zero, NAT, _, _) => return true,
            Node::App(f, _) if predicate(k, f) => return true,
            Node::Pi(_, a, b, _) | Node::With(a, b) | Node::App(a, b) => pending.extend([a, b]),
            Node::Not(a) => pending.push(a),
            _ => {}
        }
    }
    false
}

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

#[derive(Clone, Copy)]
enum Change {
    Raise(usize),
    Instantiate(usize),
}

struct Machine<'a> {
    k: &'a mut Kernel,
    graph: &'a evidence::Graph,
    indexed: bool,
    stream: Stream<'a>,
    rows: Vec<Row>,
    // Only immutable types and usage lists are interned. The active stack
    // contains the exact bind rows that a de Bruijn index can address.
    shared: HashMap<Row, usize>,
    types: HashMap<(Id, usize), usize>,
    sizes: Vec<(u32, u32)>,
    stack: Vec<usize>,
}

impl Machine<'_> {
    // Execute one deterministic transition. Validate the supplied stream
    // online, before making this row addressable by subsequent transitions.
    fn step(&mut self, r: Row) -> Result<usize, String> {
        self.k.tick()?;
        let id = self.rows.len();
        // A shared type can grow at each instantiation. Bound its
        // expanded shape before subsequent substitutions traverse it.
        let shape = match r.rule {
            "atom" | "tvar" | "nlit" | "nvar" => (1, 1),
            "all" | "npi" | "fiber" => {
                let (n, d) = self.sizes[r.left];
                (n + 1, d + 1)
            }
            "arrow" | "with" | "sum" => {
                let (n, d) = self.sizes[r.left];
                let (m, e) = self.sizes[r.right];
                if r.rule == "sum" {
                    (n + m + 4, d.max(e) + 3)
                } else {
                    (n + m + 1, d.max(e) + 1)
                }
            }
            _ => (0, 0),
        };
        if shape.0 > 32768 || shape.1 > 256 {
            return Err("expanded event type too large".into());
        }
        self.sizes.push(shape);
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

    // Graph indices count every binder. The active fragment has a
    // separate dense telescope of either type variables or naturals.
    fn scope(&self) -> Vec<bool> {
        self.stack
            .iter()
            .map(|&i| matches!(self.rows[i].rule, "tbind" | "nbind"))
            .collect()
    }

    fn rank(scope: &[bool], index: usize) -> Result<usize, String> {
        let (&quantified, inner) = lookup(scope, index)?;
        if !quantified {
            return Err("expected a quantified variable".into());
        }
        Ok(inner.iter().filter(|&&q| q).count())
    }

    fn natural(&mut self, id: Id, scope: &[bool]) -> Result<usize, String> {
        let r = match self.k.node(id) {
            Node::Var(i) => Row::type_node("nvar", Self::rank(scope, i)?, 0),
            Node::Num(n) if !self.k.pool.negative(n) && self.k.pool.fits_bits(n, 256) => Row {
                rule: "nlit",
                code: self.code(id)?,
                ..Row::default()
            },
            _ => return Err("expected a natural binder or bounded literal".into()),
        };
        self.share(r)
    }

    fn ty(&mut self, id: Id) -> Result<usize, String> {
        let mut scope = self.scope();
        let depth = scope.iter().filter(|&&quantified| quantified).count();
        self.read_type(id, &mut scope, depth)
    }

    fn read_type(&mut self, id: Id, scope: &mut Vec<bool>, depth: usize) -> Result<usize, String> {
        // An open node shared by two contexts may denote different
        // types even when both have the same number of type binders.
        if let Some(&ty) = self.types.get(&(id, depth)) {
            return Ok(ty);
        }
        self.k.tick()?;
        let r = match self.k.node(id) {
            Node::Const if self.k.constant_type(id) == TYPE && self.k.rigid_head(id).is_some() => {
                Row {
                    rule: "atom",
                    code: self.code(id)?,
                    left: if self.indexed { 0 } else { depth },
                    ..Row::default()
                }
            }
            Node::Var(i) if !self.indexed => Row::type_node("tvar", Self::rank(scope, i)?, 0),
            Node::App(p, x) if self.indexed && predicate(self.k, p) => Row {
                rule: "fiber",
                code: self.code(p)?,
                left: self.natural(x, scope)?,
                ..Row::default()
            },
            Node::Pi(q, NAT, b, visibility)
                if self.indexed && (visibility != Binder::Implicit || q == Qty::Zero) =>
            {
                scope.push(true);
                let body = self.read_type(b, scope, depth + 1)?;
                scope.pop();
                Row {
                    ty: grade(q),
                    ..Row::type_node("npi", body, 0)
                }
            }
            Node::Pi(Qty::Zero, TYPE, b, Binder::Named(_)) if !self.indexed => {
                scope.push(true);
                let body = self.read_type(b, scope, depth + 1)?;
                scope.pop();
                Row::type_node("all", body, 0)
            }
            Node::Pi(q, a, b, Binder::Named(_) | Binder::Arrow) if q != Qty::Zero => {
                let left = self.read_type(a, scope, depth)?;
                scope.push(false);
                let right = self.read_type(b, scope, depth)?;
                scope.pop();
                Row {
                    ty: grade(q),
                    ..Row::type_node("arrow", left, right)
                }
            }
            Node::With(a, b) => Row::type_node(
                "with",
                self.read_type(a, scope, depth)?,
                self.read_type(b, scope, depth)?,
            ),
            // The graph stores A + B as not (not A & not B). This
            // structural fragment needs no normalization or conversion.
            Node::Not(p) if !self.indexed => {
                let Node::With(l, r) = self.k.node(p) else {
                    return Err("expected an additive sum".into());
                };
                let (Node::Not(a), Node::Not(b)) = (self.k.node(l), self.k.node(r)) else {
                    return Err("expected sum components".into());
                };
                Row::type_node(
                    "sum",
                    self.read_type(a, scope, depth)?,
                    self.read_type(b, scope, depth)?,
                )
            }
            _ => return Err("type outside LF event fragment".into()),
        };
        let result = self.share(r)?;
        if self.k.fixed_under(id, 0) {
            self.types.insert((id, depth), result);
        }
        Ok(result)
    }

    // Capture-avoiding substitution on interned rows. Type and natural
    // arguments obey the same law. Global atoms move only in the type
    // telescope. A predicate retains its identity as its index changes.
    fn change(&mut self, ty: usize, op: Change, cutoff: usize) -> Result<usize, String> {
        if matches!(op, Change::Raise(0)) {
            return Ok(ty);
        }
        self.k.tick()?;
        let mut r = self.rows[ty];
        match r.rule {
            "nlit" => return Ok(ty),
            "atom" if self.indexed => return Ok(ty),
            "tvar" | "nvar" if r.left < cutoff => return Ok(ty),
            "tvar" | "nvar" | "atom" => match op {
                Change::Raise(by) => r.left += by,
                Change::Instantiate(arg) if r.rule != "atom" && r.left == cutoff => {
                    return self.change(arg, Change::Raise(cutoff), 0);
                }
                Change::Instantiate(_) => r.left -= 1,
            },
            "fiber" => r.left = self.change(r.left, op, cutoff)?,
            "all" | "npi" => r.left = self.change(r.left, op, cutoff + 1)?,
            "arrow" | "with" | "sum" => {
                r.left = self.change(r.left, op, cutoff)?;
                r.right = self.change(r.right, op, cutoff)?;
            }
            _ => return Err("expected an event type".into()),
        }
        self.share(r)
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

    fn argument(&mut self, id: Id, demand: usize) -> Result<usize, String> {
        let index = self.natural(id, &self.scope())?;
        // The same index can be erased at one use and linear at another.
        // Validate its address even when no resource is consumed.
        let mut binder = 0;
        let mut uses = 0;
        if let Node::Var(i) = self.k.node(id) {
            binder = *lookup(&self.stack, i)?.0;
            let supplied = self.rows[binder].right;
            match (demand, supplied) {
                (0, _) | (_, MANY) => {}
                (LINEAR, LINEAR) => uses = self.cons(binder, 0)?,
                _ => return Err("unavailable natural index".into()),
            }
        }
        self.step(Row {
            rule: "narg",
            code: self.code(id)?,
            env: self.stack.last().copied().unwrap_or(0),
            ty: demand,
            left: index,
            right: binder,
            uses,
        })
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
                let (&binder, inner) = lookup(&self.stack, i)?;
                let b = self.rows[binder];
                if b.rule != "bind" {
                    return Err("quantified variable used as an object".into());
                }
                let crossed = inner
                    .iter()
                    .filter(|&&i| matches!(self.rows[i].rule, "tbind" | "nbind"))
                    .count();
                let ty = self.change(b.left, Change::Raise(crossed), 0)?;
                let uses = if b.right == LINEAR {
                    self.cons(binder, 0)?
                } else {
                    0
                };
                ("var", ty, binder, 0, uses)
            }
            Node::Lam(_, body) => {
                let ty = want.ok_or("lambda requires a function type")?;
                let (bind, intro, domain, result) = match expected.rule {
                    "all" => ("tbind", "intro", 0, expected.left),
                    "npi" => ("nbind", "nintro", 0, expected.left),
                    "arrow" => ("bind", "lam", expected.left, expected.right),
                    _ => return Err("lambda requires a function type".into()),
                };
                let binder = self.step(Row {
                    rule: bind,
                    code,
                    env,
                    ty,
                    left: domain,
                    right: expected.ty,
                    uses: 0,
                })?;
                self.stack.push(binder);
                let child = self.term(body, Some(result))?;
                self.stack.pop();
                let mut uses = self.rows[child].uses;
                // The newest binder, when used, is necessarily the head.
                if expected.ty == LINEAR {
                    if self.rows[uses].left != binder {
                        return Err("unused linear binder".into());
                    }
                    uses = self.rows[uses].right;
                }
                (intro, ty, binder, child, uses)
            }
            Node::App(f, x) => {
                let left = self.term(f, None)?;
                let arrow = self.rows[self.rows[left].ty];
                if arrow.rule == "all" {
                    let right = self.ty(x)?;
                    let result = self.change(arrow.left, Change::Instantiate(right), 0)?;
                    ("inst", result, left, right, self.rows[left].uses)
                } else if arrow.rule == "npi" {
                    let right = self.argument(x, arrow.ty)?;
                    let result =
                        self.change(arrow.left, Change::Instantiate(self.rows[right].left), 0)?;
                    let uses = self.merge(self.rows[left].uses, self.rows[right].uses)?;
                    ("napp", result, left, right, uses)
                } else if arrow.rule == "arrow" {
                    let right = self.term(x, Some(arrow.left))?;
                    let arg = self.rows[right].uses;
                    if arrow.ty == MANY && arg != 0 {
                        return Err("unrestricted argument captures a linear variable".into());
                    }
                    let uses = self.merge(self.rows[left].uses, arg)?;
                    ("app", arrow.right, left, right, uses)
                } else {
                    return Err("application expects an arrow".into());
                }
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
    let start = k.mark();
    let (name, goal) = parser.synthesis_goal(&mut k, Signature::Opaque)?;
    let indexed = indexed(&k, &start, goal);
    let body = dag
        .strip_prefix(evidence::HEADER)
        .ok_or("expected LF evidence graph")?;
    let (_, term) = evidence::Reader::new(body, &parser.scope).judgment(&mut k)?;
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
        indexed,
        stream,
        rows: vec![Row::default()],
        shared: HashMap::new(),
        types: HashMap::new(),
        sizes: vec![(0, 0)],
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

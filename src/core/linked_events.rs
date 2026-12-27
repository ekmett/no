//! Chronological usage occurrences for a self-contained sequence of
//! explicit bindings and query patterns. A fixed check uses its lexical
//! prefix but introduces no name or graph root. Queries use the completed
//! signature.
use super::{evidence, grade, lookup, Id, Kernel, Modules, Node, Parser, Qty, Stream, TYPE};
use crate::lf::{Binder, Decision, NaturalOp, MAX_CHECK_DEPTH, NAT};
use crate::lf_parse::{variable, Binding, Certificate, Input, Request};
use crate::number::Word;
use std::collections::{HashMap, HashSet};
use std::fmt::{self, Write};

const HEADER: &str = "NO-EVENTS-3\n";
const NAT_BITS: usize = 256;
const LIMIT: usize = 262144;
const NODES: usize = 32768;
const ROWS: usize = 65536;
const QUERY_NAMES: usize = 256;

// Check spelling before conversion into the shared pool loses leading
// zeros. The actual 256-bit bound is checked on each decoded number.
fn decimal(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 78
        && (s == "0" || !s.starts_with('0'))
        && s.bytes().all(|b| b.is_ascii_digit())
}

fn natural(k: &Kernel, n: Word) -> bool {
    !k.pool.negative(n) && k.pool.fits_bits(n, NAT_BITS)
}

// Membership records the checked prefix. Only a natural binding to a
// numeral or an earlier known natural has a value. Carry it forward once
// so shared references never re-traverse a chain of aliases.
type Globals = HashMap<Id, Option<Word>>;

#[derive(PartialEq)]
enum InputNat {
    Literal(Word),
    Name(Id),
    Local(usize),
}

impl InputNat {
    fn read(k: &Kernel, globals: &Globals, locals: &[Option<Id>], t: Id) -> Option<Self> {
        match k.node(t) {
            Node::Num(n) if natural(k, n) => Some(Self::Literal(n)),
            Node::Var(i) if *lookup(locals, i).ok()?.0 == Some(NAT) => Some(Self::Local(i)),
            Node::Const if globals.contains_key(&t) && k.constant_type(t) == NAT => {
                Some(Self::Name(t))
            }
            _ => None,
        }
    }

    fn value(self, globals: &Globals) -> Option<Word> {
        match self {
            Self::Literal(n) => Some(n),
            Self::Name(t) => globals.get(&t).copied().flatten(),
            Self::Local(_) => None,
        }
    }
}

fn natural_comparison(k: &Kernel, op: Id) -> bool {
    k.comparison_head(op) && (k.declaration_is(op, "lt") || k.declaration_is(op, "ne"))
}

// Compare the primitive and original operand identities before consulting
// any binding values. A hypothesis needs only a well-typed comparison.
fn comparison(
    k: &Kernel,
    globals: &Globals,
    locals: &[Option<Id>],
    t: Id,
) -> Option<(Id, InputNat, InputNat)> {
    let Node::App(f, y) = k.node(t) else {
        return None;
    };
    let Node::App(op, x) = k.node(f) else {
        return None;
    };
    if !natural_comparison(k, op) {
        return None;
    }
    Some((
        op,
        InputNat::read(k, globals, locals, x)?,
        InputNat::read(k, globals, locals, y)?,
    ))
}

fn checked_decision(k: &mut Kernel, globals: &Globals, ty: Id) -> Result<(), String> {
    k.charge(2);
    k.check_budget()?;
    let (op, a, b) = comparison(k, globals, &[], ty).ok_or("expected a natural comparison")?;
    let (Some(x), Some(y)) = (a.value(globals), b.value(globals)) else {
        return Err("comparison needs two known natural values".into());
    };
    if !matches!(
        Decision::compare(k.declaration_is(op, "lt"), &k.pool, x, y),
        Decision::Truth(true)
    ) {
        return Err("expected a true natural comparison in linked event".into());
    }
    Ok(())
}

// A comparison matched as a unit still occupies five syntax nodes.
// The caller has already charged the outer application.
fn operands(k: &mut Kernel, left: &mut usize) -> Result<(), String> {
    *left = left
        .checked_sub(4)
        .ok_or("linked LF comparison too large")?;
    k.charge(4);
    k.check_budget()
}

// The evidence bound does not bound its inferred types. Count the
// implicit With node and both expanded operands before building it.
fn pair_type(k: &mut Kernel, a: Id, b: Id) -> Result<Id, String> {
    let mut todo = vec![(a, 2), (b, 2)];
    let mut remaining = NODES - 1;
    while let Some((id, depth)) = todo.pop() {
        if depth > MAX_CHECK_DEPTH || remaining == 0 {
            return Err("expanded linked pair type too large".into());
        }
        remaining -= 1;
        k.tick()?;
        let mut node = k.node(id);
        let mut i = 0;
        while let Some((child, _)) = node.child(i) {
            todo.push((*child, depth + 1));
            i += 1;
        }
    }
    Ok(k.push(Node::With(a, b)))
}

struct Tape<'a> {
    stream: Stream<'a>,
    rows: usize,
}

impl Tape<'_> {
    fn row(&mut self, k: &mut Kernel, args: fmt::Arguments<'_>) -> Result<usize, String> {
        k.tick()?;
        if self.rows >= ROWS {
            return Err("linked event table too large".into());
        }
        self.rows += 1;
        writeln!(self.stream, "{args}")
            .map_err(|_| format!("expected linked event {}", self.rows))?;
        Ok(self.rows)
    }

    fn root(
        &mut self,
        k: &mut Kernel,
        graph: &evidence::Graph,
        globals: &Globals,
        slot: usize,
        ty: Id,
        term: Id,
    ) -> Result<(), String> {
        let goal = graph.index(ty).ok_or("missing linked goal")? + 1;
        let body = graph.index(term).ok_or("missing linked body")? + 1;
        bounded(k, term, globals)?;
        let mark = k.mark();
        let (flow, _) = self.occurrence(k, globals, term, Some(ty), &mut vec![])?;
        k.discard_failed(mark);
        self.row(k, format_args!("root {slot} {goal} {body} {flow}"))?;
        Ok(())
    }

    // A shared lambda can have different grades and a shared decide
    // can have different expected comparisons. Revisit every occurrence
    // under its actual checked spine.
    fn occurrence(
        &mut self,
        k: &mut Kernel,
        globals: &Globals,
        term: Id,
        expected: Option<Id>,
        locals: &mut Vec<(Qty, Id)>,
    ) -> Result<(usize, Id), String> {
        k.tick()?;
        match k.node(term) {
            Node::Const => Ok((self.row(k, format_args!("skip"))?, k.constant_type(term))),
            Node::Num(_) => Ok((self.row(k, format_args!("skip"))?, NAT)),
            Node::Decide => {
                let ty = expected.ok_or("decide needs a checked comparison")?;
                checked_decision(k, globals, ty)?;
                Ok((self.row(k, format_args!("skip"))?, ty))
            }
            Node::Var(i) => {
                let (&(q, ty), inner) = lookup(locals, i)?;
                let row = match q {
                    Qty::Zero => self.row(k, format_args!("blocked"))?,
                    Qty::Many => self.row(k, format_args!("skip"))?,
                    Qty::One => {
                        k.charge(inner.len());
                        let rank = inner.iter().filter(|(q, _)| *q == Qty::One).count();
                        self.row(k, format_args!("read {rank}"))?
                    }
                };
                Ok((
                    row,
                    if expected.is_some() {
                        ty
                    } else {
                        k.weaken(ty, i + 1)?
                    },
                ))
            }
            Node::Lam(_, body) => {
                let ty = expected.ok_or("lambda needs a checked product")?;
                let head = k.whnf(ty)?;
                let Node::Pi(q, dom, cod, _) = k.node(head) else {
                    return Err("expected a product in linked event".into());
                };
                locals.push((q, dom));
                let (child, _) = self.occurrence(k, globals, body, Some(cod), locals)?;
                locals.pop();
                let row = if q == Qty::One {
                    self.row(k, format_args!("bind 1 {child}"))?
                } else {
                    child
                };
                Ok((row, ty))
            }
            // The certificate check has already required equal usage
            // in the two branches. Both infer their types and visit
            // the same lexical context, even for a shared graph edge.
            Node::Pair(x, y) => {
                let (left, a) = self.occurrence(k, globals, x, None, locals)?;
                let (right, b) = self.occurrence(k, globals, y, None, locals)?;
                let ty = pair_type(k, a, b)?;
                let row = self.row(k, format_args!("alt {left} {right}"))?;
                Ok((row, ty))
            }
            Node::Proj(first, pair) => {
                let (row, ty) = self.occurrence(k, globals, pair, None, locals)?;
                let Node::With(a, b) = k.node(ty) else {
                    return Err("expected an additive pair in linked event".into());
                };
                // The graph retains the selector. The event still pays
                // for both branches of the operand.
                Ok((row, if first { a } else { b }))
            }
            Node::App(f, x) => {
                let (left, ty) = self.occurrence(k, globals, f, None, locals)?;
                let head = k.whnf(ty)?;
                let Node::Pi(q, dom, cod, _) = k.node(head) else {
                    return Err("expected an arrow in linked event".into());
                };
                let child = if q == Qty::Zero && dom == TYPE && matches!(k.node(x), Node::Pi(..)) {
                    self.row(k, format_args!("skip"))?
                } else {
                    self.occurrence(k, globals, x, Some(dom), locals)?.0
                };
                let right = if q == Qty::One {
                    child
                } else {
                    self.row(k, format_args!("arg {} {child}", grade(q)))?
                };
                let row = self.row(k, format_args!("seq {left} {right}"))?;
                Ok((
                    row,
                    match expected {
                        Some(t) => t,
                        None => k.subst(cod, x)?,
                    },
                ))
            }
            _ => Err("term outside linked LF event fragment".into()),
        }
    }
}

// Match source syntax before and after elaboration. An application can
// consume only a written product of its head, with the original visibility.
// Lambda parameters have no written domains and cannot supply such a head.
struct Surface<'a> {
    globals: &'a Globals,
    written: &'a HashSet<Id>,
    locals: Vec<Option<Id>>,
    left: &'a mut usize,
}

#[derive(Default)]
struct Pattern {
    names: HashSet<String>,
    arithmetic: bool,
    nested: bool,
    implicit: bool,
}

// The query parser preserves raw symbol names until the signature is
// complete. Resolve only the two primitive operators, never an alias.
fn operation(k: &Kernel, f: Id) -> Option<(NaturalOp, Id)> {
    let Node::App(op, x) = k.node(f) else {
        return None;
    };
    let Node::Symbol(_) = k.node(op) else {
        return None;
    };
    Some((k.natural_op(k.lookup(k.spelling(op)?).ok()?)?, x))
}

impl Surface<'_> {
    fn query_node(&mut self, k: &mut Kernel, depth: usize) -> Result<(), String> {
        if depth > MAX_CHECK_DEPTH || *self.left == 0 {
            return Err("linked query too large".into());
        }
        *self.left -= 1;
        k.tick()
    }

    // Evaluate the exact source tree before lowering. Every operation
    // and operand counts, even under multiplication by zero. A materialized
    // value cannot turn an opaque or computed definition into a literal.
    fn number(&mut self, k: &mut Kernel, t: Id, depth: usize) -> Result<Word, String> {
        self.query_node(k, depth)?;
        match k.node(t) {
            Node::Num(n) if natural(k, n) => Ok(n),
            Node::Symbol(_) => {
                let id = k.lookup(k.spelling(t).ok_or("missing linked arithmetic name")?)?;
                InputNat::read(k, self.globals, &[], id)
                    .and_then(|n| n.value(self.globals))
                    .ok_or_else(|| "expected a known natural in linked arithmetic".into())
            }
            Node::App(f, y) => {
                let (op, x) = operation(k, f).ok_or("expected add or mul in linked arithmetic")?;
                self.query_node(k, depth + 1)?;
                self.query_node(k, depth + 2)?;
                if self.written.contains(&t) || self.written.contains(&f) {
                    return Err("expected explicit linked arithmetic arguments".into());
                }
                let a = self.number(k, x, depth + 2)?;
                let b = self.number(k, y, depth + 1)?;
                k.calculate_natural(op, a, b)?
                    .ok_or_else(|| "linked arithmetic exceeds natural width".into())
            }
            _ => Err("expected a literal, natural name, add or mul".into()),
        }
    }

    // Preserve the canonical syntax comparison for ground queries.
    // A variable is allowed only in a whole argument position. Its value
    // will be supplied by the checked claim, never by surface inference.
    fn pattern(
        &mut self,
        k: &mut Kernel,
        t: Id,
        depth: usize,
        pattern: &mut Pattern,
    ) -> Result<Option<Id>, String> {
        if depth > 1 {
            if let Node::App(f, _) = k.node(t) {
                if operation(k, f).is_some() {
                    pattern.arithmetic = true;
                    let n = self.number(k, t, depth)?;
                    return Ok(Some(k.push(Node::Num(n))));
                }
                pattern.nested = true;
            }
            if matches!(k.node(t), Node::Num(n) if natural(k, n)) {
                self.query_node(k, depth)?;
                return Ok(Some(t));
            }
            if let Some(name) = hole(k, t) {
                pattern.names.insert(name.to_owned());
                // Bound the source vocabulary shared with the LF reader.
                // This counts "_" once. Each occurrence still binds afresh.
                if pattern.names.len() > QUERY_NAMES {
                    return Err("too many linked query variable names".into());
                }
                self.query_node(k, depth)?;
                return Ok(None);
            }
        }
        let (goal, ty, primitive) = self.spine(k, t, depth, pattern)?;
        if depth == 1
            && pattern.arithmetic
            && (primitive || pattern.implicit || pattern.nested || goal.is_none())
        {
            return Err("expected a ground explicit family for linked arithmetic".into());
        }
        // A primitive comparison can only be the entire checked goal.
        // Its two operands must already be fixed before lowering.
        if primitive
            && (depth != 1
                || goal
                    .and_then(|id| comparison(k, self.globals, &[], id))
                    .is_none())
        {
            return Err("expected a ground linked comparison query".into());
        }
        // The outer goal must be saturated. A prefix in an operand
        // keeps its residual function type. Certificate::query checks
        // that type at the actual domain and we compare the exact spine.
        if depth == 1 && matches!(k.node(ty), Node::Pi(..)) {
            return Err("expected a saturated linked query head".into());
        }
        Ok(goal)
    }

    fn spine(
        &mut self,
        k: &mut Kernel,
        t: Id,
        depth: usize,
        pattern: &mut Pattern,
    ) -> Result<(Option<Id>, Id, bool), String> {
        self.query_node(k, depth)?;
        match k.node(t) {
            Node::Symbol(_) => {
                let name = k.spelling(t).ok_or("expected linked query name")?;
                let id = k.lookup(name)?;
                let primitive = natural_comparison(k, id);
                if !primitive && !query_name(k, self.globals, id) {
                    return Err("expected a declared linked query name".into());
                }
                Ok((Some(id), k.constant_type(id), primitive))
            }
            Node::App(f, x) => {
                let (f, ty, primitive) = self.spine(k, f, depth + 1, pattern)?;
                let Node::Pi(_, _, rest, binder) = k.node(ty) else {
                    return Err("linked query exceeds written parameters".into());
                };
                if self.written.contains(&t) != (binder == Binder::Implicit) {
                    return Err("linked query argument visibility mismatch".into());
                }
                pattern.implicit |= binder == Binder::Implicit;
                let x = self.pattern(k, x, depth + 1, pattern)?;
                Ok((
                    f.zip(x).map(|(f, x)| k.push(Node::App(f, x))),
                    rest,
                    primitive,
                ))
            }
            _ => Err("expected an explicit linked query".into()),
        }
    }

    fn explicit(
        &mut self,
        k: &mut Kernel,
        raw: Id,
        ty: Id,
        depth: usize,
        operand: bool,
    ) -> Result<Option<Id>, String> {
        if depth > MAX_CHECK_DEPTH || *self.left == 0 {
            return Err("linked LF type too large".into());
        }
        *self.left -= 1;
        k.tick()?;
        match (k.node(raw), k.node(ty)) {
            (Node::Type, Node::Type) => Ok(None),
            (Node::Num(n), Node::Num(m)) if operand && n == m && natural(k, n) => Ok(None),
            (Node::Const, Node::Const) if raw == ty && self.globals.contains_key(&ty) => {
                Ok(Some(k.constant_type(ty)))
            }
            (Node::Var(i), Node::Var(j)) if i == j => Ok(*lookup(&self.locals, i)?.0),
            (Node::Pi(q, a, b, tag), Node::Pi(p, x, y, vis)) if q == p && tag == vis => {
                self.explicit(k, a, x, depth + 1, false)?;
                self.locals.push(Some(a));
                self.explicit(k, b, y, depth + 1, false)?;
                self.locals.pop();
                Ok(None)
            }
            (Node::Lam(_, b), Node::Lam(_, y)) if operand => {
                self.locals.push(None);
                self.explicit(k, b, y, depth + 1, true)?;
                self.locals.pop();
                Ok(None)
            }
            (Node::App(f, x), Node::App(g, y)) => {
                if let Some(cmp) = comparison(k, self.globals, &self.locals, ty) {
                    if depth + 2 > MAX_CHECK_DEPTH
                        || self.written.contains(&raw)
                        || self.written.contains(&f)
                        || comparison(k, self.globals, &self.locals, raw) != Some(cmp)
                    {
                        return Err("expected an explicit natural comparison".into());
                    }
                    operands(k, self.left)?;
                    return Ok(Some(TYPE));
                }
                let Some(head) = self.explicit(k, f, g, depth + 1, false)? else {
                    return Err("linked application needs an explicit function domain".into());
                };
                let Node::Pi(_, _, rest, binder) = k.node(head) else {
                    return Err("linked application exceeds written parameters".into());
                };
                if self.written.contains(&raw) != (binder == Binder::Implicit) {
                    return Err("linked argument visibility mismatch".into());
                }
                self.explicit(k, x, y, depth + 1, true)?;
                Ok(Some(rest))
            }
            _ => Err("expected explicit linked LF type".into()),
        }
    }
}

fn hole(k: &Kernel, t: Id) -> Option<&str> {
    if !matches!(k.node(t), Node::Symbol(_)) {
        return None;
    }
    k.spelling(t).filter(|s| *s == "_" || variable(s))
}

fn query_name(k: &Kernel, globals: &Globals, id: Id) -> bool {
    globals.contains_key(&id)
        && !matches!(
            k.spelling(id),
            Some("nat" | "int" | "void" | "of_nat" | "public")
        )
}

// Certificate::query already checks each repeated variable's instantiated
// domain and value by conversion. Here compare the rigid syntax literally
// and admit only user names, natural literals and their applications.
fn answer(
    k: &mut Kernel,
    raw: Id,
    goal: Id,
    globals: &Globals,
    mut required: HashSet<Id>,
) -> Result<(), String> {
    // The fixed goal has already matched its canonical syntax. Only
    // this outer operator may be a primitive during the name check.
    let primitive = comparison(k, globals, &[], goal).map(|cmp| cmp.0);
    let mut stack = vec![(Some(raw), goal)];
    let mut remaining = NODES;
    while let Some((expected, t)) = stack.pop() {
        k.tick()?;
        remaining = remaining
            .checked_sub(1)
            .ok_or("linked query answer too large")?;
        let fixed = expected.filter(|&i| hole(k, i).is_none());
        match k.node(t) {
            Node::Num(n) if natural(k, n) => {
                if fixed.is_some_and(|i| !matches!(k.node(i), Node::Num(m) if m == n)) {
                    return Err("linked query changed its written numeral".into());
                }
            }
            Node::Const if Some(t) == primitive || query_name(k, globals, t) => {
                if let Some(i) = fixed {
                    if !matches!(k.node(i), Node::Symbol(_)) || k.spelling(i) != k.spelling(t) {
                        return Err("linked query changed its written name".into());
                    }
                    required.remove(&t);
                }
            }
            Node::App(f, x) => {
                let parts = match fixed.map(|i| k.node(i)) {
                    Some(Node::App(g, y)) => (Some(g), Some(y)),
                    None => (None, None),
                    _ => return Err("linked query changed its written head".into()),
                };
                stack.extend([(parts.0, f), (parts.1, x)]);
            }
            _ => return Err("answer outside linked LF query fragment".into()),
        }
    }
    // write_query visits these declarations again after the answer.
    // Each must already have an address in the goal's own postorder.
    if !required.is_empty() {
        return Err("linked query dropped a scalar name".into());
    }
    Ok(())
}

// A shared subexpression contributes at every use, including syntax
// under an erased product which will yield just a single skip row.
fn bounded(k: &mut Kernel, term: Id, globals: &Globals) -> Result<(), String> {
    // A product written inside a proof (e.g. an erased type argument)
    // introduces the same lexical slots as a declaration. A lambda
    // shifts the indices without declaring a domain.
    let mut locals = Vec::new();
    let mut stack = vec![(term, false, 0)];
    let mut remaining = NODES;
    while let Some((i, under_product, depth)) = stack.pop() {
        locals.truncate(depth);
        k.tick()?;
        remaining = remaining.checked_sub(1).ok_or("linked LF term too large")?;
        match k.node(i) {
            Node::Lam(_, x) => {
                locals.push(None);
                stack.push((x, under_product, depth + 1));
            }
            Node::App(..) if comparison(k, globals, &locals, i).is_some() => {
                operands(k, &mut remaining)?
            }
            Node::App(f, x) => stack.extend([(f, under_product, depth), (x, under_product, depth)]),
            Node::Pi(_, f, x, _) => {
                locals.push(Some(f));
                stack.extend([(f, true, depth), (x, true, depth + 1)]);
            }
            // An erased product has one skip row. Its type syntax
            // cannot introduce proof-only alternatives or decisions.
            Node::Pair(x, y) if !under_product => {
                stack.extend([(x, false, depth), (y, false, depth)])
            }
            Node::Proj(_, x) if !under_product => stack.push((x, false, depth)),
            Node::Decide if !under_product => (),
            Node::Var(_) | Node::Type => (),
            // These proof primitives use ordinary linear application
            // rows. Keep them out of declaration and query name lookup.
            Node::Const if globals.contains_key(&i) || k.natural_op(i).is_some() => (),
            Node::Num(n) if natural(k, n) => (),
            _ => return Err("term outside linked LF event fragment".into()),
        }
    }
    Ok(())
}

// Read the written type of a binding, declaration or fixed check
// without implicit generalization or unwritten arguments.
fn explicit_type(
    k: &mut Kernel,
    parser: &mut Parser,
    globals: &Globals,
    left: &mut usize,
) -> Result<(Id, Id), String> {
    parser.expect(":")?;
    let raw = parser.expr(k)?;
    let ty = parser.elaborate(k, raw, None)?;
    Surface {
        globals,
        written: &parser.written,
        locals: Vec::new(),
        left,
    }
    .explicit(k, raw, ty, 1, false)?;
    Ok((raw, ty))
}

// A source definition contributes one checked signature entry, even
// when its body is absent from the reachable evidence graph.
fn natural_body(
    k: &mut Kernel,
    parser: &mut Parser,
    globals: &Globals,
    left: &mut usize,
) -> Result<Id, String> {
    *left = left
        .checked_sub(1)
        .ok_or("linked LF definition too large")?;
    k.tick()?;
    if !parser
        .tokens
        .get(parser.at + 1)
        .is_some_and(|t| t.ends_declaration())
    {
        return Err("expected one natural literal or name".into());
    }
    let body = parser.expr(k)?;
    if InputNat::read(k, globals, &[], body).is_none() {
        return Err("expected a natural literal or earlier natural name".into());
    }
    k.check_closed(body, NAT, true)?;
    Ok(body)
}

// Check the single written witness against this exact prefix.
// A fixed check introduces neither a declaration nor an evidence root.
fn fixed_check(
    k: &mut Kernel,
    parser: &mut Parser,
    globals: &Globals,
    left: &mut usize,
) -> Result<(), String> {
    *left = left.checked_sub(1).ok_or("linked LF check too large")?;
    k.tick()?;
    let first = parser.at;
    let proof = parser.expr(k)?;
    if parser.at != first + 1 {
        return Err("expected an earlier proof name or decide".into());
    }
    let (_, goal) = explicit_type(k, parser, globals, left)?;
    parser.expect(".")?;
    k.check_closed(goal, TYPE, false)?;
    let term = parser.elaborate(k, proof, Some(goal))?;
    match (k.node(proof), k.node(term)) {
        (Node::Const, Node::Const) if proof == term && query_name(k, globals, term) => (),
        (Node::Decide, Node::Decide) => checked_decision(k, globals, goal)?,
        _ => return Err("expected an explicit proof name or decide".into()),
    }
    k.check_closed(term, goal, true)
}

pub(super) fn run(
    modules: &Modules,
    mut parser: Parser,
    source: &str,
    dag: &str,
    events: Option<&str>,
    budget: usize,
) -> Result<String, String> {
    if source.len() > LIMIT
        || dag.len() > LIMIT
        || dag.lines().skip(1).enumerate().any(|(i, line)| {
            i >= 16384
                || line.starts_with("int ")
                || line.strip_prefix("num ").is_some_and(|s| !decimal(s))
        })
        || !dag.ends_with('\n')
        || parser.tokens.iter().any(|t| {
            // Only inspect complete lexer tokens. Grades 0 and 1 are
            // single characters and do not require a spelling check.
            t.public_marker
                || matches!(t.text.as_str(), "<" | ">" | "!=" | "<=" | ">=")
                || (t.text.len() > 1 && t.text.as_bytes()[0].is_ascii_digit() && !decimal(&t.text))
                || (t.text.starts_with('%')
                    && !matches!(t.text.as_str(), "%synth" | "%query" | "%check"))
        })
    {
        return Err("expected bounded explicit LF bindings or queries".into());
    }
    let body = dag
        .strip_prefix(evidence::HEADER)
        .ok_or("expected LF evidence graph")?;
    let mut k = Kernel::new(budget);
    k.natural_width = Some(NAT_BITS);
    modules.prepare(&mut parser, &mut k)?;
    let mut globals = Globals::new();
    for name in ["nat", "int", "void", "of_nat"] {
        globals.insert(k.lookup(name)?, None);
    }
    let mut proof = Certificate {
        input: Input::Explicit(evidence::Reader::new(body, &parser.scope)),
        graph: Some(evidence::Graph::new(&parser.scope)),
        total: 0,
    };
    let stream = match events {
        Some(text) if text.len() > 4194304 => return Err("linked event table too large".into()),
        Some(text) => Stream::Check(
            text.strip_prefix(HEADER)
                .ok_or("expected linked event table")?,
        ),
        None => Stream::Emit(HEADER.into()),
    };
    let mut tape = Tape { stream, rows: 0 };
    let mut left = NODES;
    let mut slot = 0usize;
    let mut checks = 0usize;
    let mut definitions = 0usize;
    let mut terminal = false;
    while !parser.peek().is_empty() {
        if slot + checks + parser.pending_search.len() >= 4097 {
            return Err("too many linked declarations".into());
        }
        if parser.peek() == "%query" {
            parser.declaration(&mut k, None)?;
            continue;
        }
        if parser.eat("%check") {
            if proof.total == 0 {
                return Err("linked LF checks require an earlier binding".into());
            }
            fixed_check(&mut k, &mut parser, &globals, &mut left)?;
            checks += 1;
            terminal = true;
            continue;
        }
        slot += 1;
        let line = parser.tokens[parser.at].line;
        let binding = parser.eat("%synth");
        terminal = binding;
        let name = parser.constant_name()?;
        let colon = parser.at;
        let (raw, ty) = explicit_type(&mut k, &mut parser, &globals, &mut left)?;
        let body = if parser.eat("=") {
            // Require the exact three tokens `: nat =` before the body.
            if binding || proof.total != 0 || raw != NAT || ty != NAT || parser.at != colon + 3 {
                return Err(
                    "expected an explicit natural definition before the first binding".into(),
                );
            }
            definitions += 1;
            Some(natural_body(&mut k, &mut parser, &globals, &mut left)?)
        } else {
            None
        };
        parser.expect(".")?;
        if binding {
            k.check_closed(ty, TYPE, false)?;
            let b = Binding {
                name: name.clone(),
                ty,
                request: Request::Synthesize { ty, written: raw },
                line,
            };
            let term = proof.assignment(&mut k, &name, ty, b.request)?;
            tape.root(
                &mut k,
                proof.graph.as_ref().unwrap(),
                &globals,
                slot,
                ty,
                term,
            )?;
            parser.finish(&mut k, &b, term, "replayed")?;
        } else {
            k.classify(ty)?;
            k.declare(&name, ty, body)?;
        }
        let id = k.lookup(&name)?;
        let value = if (binding || body.is_some()) && ty == NAT {
            k.tick()?;
            k.definition(id)
                .and_then(|t| InputNat::read(&k, &globals, &[], t))
                .and_then(|n| n.value(&globals))
        } else {
            None
        };
        globals.insert(id, value);
    }
    // Preserve the exclusion of equality and local definition syntax
    // elsewhere, including expressions simplified during parsing.
    if definitions != parser.tokens.iter().filter(|t| t.text == "=").count() {
        return Err("unexpected equality in linked LF source".into());
    }
    if parser.pending_search.is_empty() && (proof.total == 0 || !terminal) {
        return Err("expected linked LF bindings".into());
    }
    // As in whole-source replay, names in queries resolve after all
    // definitions have been installed, regardless of source position.
    let mut goals = Vec::new();
    for &(_, raw, _) in &parser.pending_search {
        let mut pattern = Pattern::default();
        let goal = Surface {
            globals: &globals,
            written: &parser.written,
            locals: Vec::new(),
            left: &mut left,
        }
        .pattern(&mut k, raw, 1, &mut pattern)?;
        goals.push((raw, goal, pattern.arithmetic));
    }
    parser.lower_search(&mut k)?;
    if goals.len() != parser.program.queries.len() {
        return Err("wrong linked query count".into());
    }
    for ((raw, expected, scheduled), q) in goals.into_iter().zip(&parser.program.queries) {
        if !q.typed(&k)
            || q.all
            || !q.public_positions().is_empty()
            || !q.inputs().is_empty()
            || q.setup.is_empty() == scheduled
        {
            return Err("expected an explicit typed linked query".into());
        }
        // A scheduled goal has a checked literal at each computation.
        // Other positions keep their written names. Certificate::query
        // reproduces the per-query setup and visits its original names
        // after both roots, before the final byte comparison.
        let mut required = HashSet::new();
        for id in q.constants() {
            k.tick()?;
            if !query_name(&k, &globals, id) {
                return Err("unsupported computed query operand".into());
            }
            if !scheduled {
                required.insert(id);
            }
        }
        let (goal, term) = proof.query(&mut k, q)?;
        let graph = proof.graph.as_mut().unwrap();
        if let Some(expected) = expected {
            if graph.index(goal) != Some(graph.root(&mut k, expected)?) {
                return Err("linked query changed its written goal".into());
            }
        }
        if expected.is_none() || !required.is_empty() {
            answer(&mut k, raw, goal, &globals, required)?;
        }
        // A terminal proof can pass ordinary replay at greater depth
        // than a binding. Require the binding limit before recursion.
        graph.root(&mut k, term)?;
        slot += 1;
        tape.root(&mut k, graph, &globals, slot, goal, term)?;
    }
    if proof.graph.unwrap().text != dag {
        return Err("noncanonical or mismatched linked LF graph".into());
    }
    match tape.stream {
        Stream::Emit(text) => Ok(text),
        Stream::Check("") => Ok(format!("verified {} linked events\n", tape.rows)),
        Stream::Check(_) => Err("extra linked event material".into()),
    }
}

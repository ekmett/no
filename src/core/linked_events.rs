//! Chronological usage occurrences for a self-contained sequence of
//! explicit synthesis bindings. The full LF checker establishes each
//! judgment before its definition is available to the next declaration.
use super::{evidence, grade, lookup, Id, Kernel, Modules, Node, Parser, Qty, Stream, TYPE};
use crate::lf::{Binder, MAX_CHECK_DEPTH, NAT};
use crate::lf_parse::{Binding, Certificate, Input, Request};
use std::collections::HashSet;
use std::fmt::{self, Write};

const HEADER: &str = "NO-EVENTS-3\n";
const LIMIT: usize = 262144;
const NODES: usize = 32768;
const ROWS: usize = 65536;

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

    // Revisit each occurrence, not just each syntax ID. The only types
    // needed here are the binder and application grades on the checked
    // spine. Conversion and linearity remain kernel obligations.
    fn occurrence(
        &mut self,
        k: &mut Kernel,
        term: Id,
        expected: Option<Id>,
        locals: &mut Vec<(Qty, Id)>,
    ) -> Result<(usize, Id), String> {
        k.tick()?;
        match k.node(term) {
            Node::Const => Ok((self.row(k, format_args!("skip"))?, k.constant_type(term))),
            Node::Num(_) => Ok((self.row(k, format_args!("skip"))?, NAT)),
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
                let (child, _) = self.occurrence(k, body, Some(cod), locals)?;
                locals.pop();
                let row = if q == Qty::One {
                    self.row(k, format_args!("bind 1 {child}"))?
                } else {
                    child
                };
                Ok((row, ty))
            }
            Node::App(f, x) => {
                let (left, ty) = self.occurrence(k, f, None, locals)?;
                let head = k.whnf(ty)?;
                let Node::Pi(q, dom, cod, _) = k.node(head) else {
                    return Err("expected an arrow in linked event".into());
                };
                let child = if q == Qty::Zero && dom == TYPE && matches!(k.node(x), Node::Pi(..)) {
                    self.row(k, format_args!("skip"))?
                } else {
                    self.occurrence(k, x, Some(dom), locals)?.0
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
    globals: &'a HashSet<Id>,
    written: &'a HashSet<Id>,
    locals: Vec<Option<Id>>,
    left: &'a mut usize,
}

impl Surface<'_> {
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
            (Node::Const, Node::Const) if raw == ty && self.globals.contains(&ty) => {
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

// A shared subexpression contributes at every use, including syntax
// under an erased product which will yield just a single skip row.
fn bounded(k: &mut Kernel, term: Id, globals: &HashSet<Id>) -> Result<(), String> {
    let mut stack = vec![term];
    let mut remaining = NODES;
    while let Some(i) = stack.pop() {
        k.tick()?;
        remaining = remaining.checked_sub(1).ok_or("linked LF term too large")?;
        match k.node(i) {
            Node::Lam(_, x) => stack.push(x),
            Node::App(f, x) | Node::Pi(_, f, x, _) => stack.extend([f, x]),
            Node::Var(_) | Node::Type => (),
            Node::Const if globals.contains(&i) => (),
            Node::Num(n) if !k.pool.negative(n) && k.pool.fits_bits(n, 256) => (),
            _ => return Err("term outside linked LF event fragment".into()),
        }
    }
    Ok(())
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
        || dag.lines().skip(1).count() > 16384
        || !dag.ends_with('\n')
        || parser.tokens.iter().any(|t| {
            t.public_marker || t.text == "=" || (t.text.starts_with('%') && t.text != "%synth")
        })
    {
        return Err("expected a bounded sequence of explicit LF bindings".into());
    }
    let body = dag
        .strip_prefix(evidence::HEADER)
        .ok_or("expected LF evidence graph")?;
    let mut k = Kernel::new(budget);
    modules.prepare(&mut parser, &mut k)?;
    let mut globals = HashSet::new();
    for name in ["nat", "int", "void", "of_nat"] {
        globals.insert(k.lookup(name)?);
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
    let mut last = false;
    while !parser.peek().is_empty() {
        slot += 1;
        if slot > 4097 {
            return Err("too many linked declarations".into());
        }
        let line = parser.tokens[parser.at].line;
        last = parser.eat("%synth");
        let name = parser.constant_name()?;
        parser.expect(":")?;
        // Use the written form, without signature() generalization.
        let raw = parser.expr(&mut k)?;
        parser.expect(".")?;
        let ty = parser.elaborate(&mut k, raw, None)?;
        Surface {
            globals: &globals,
            written: &parser.written,
            locals: Vec::new(),
            left: &mut left,
        }
        .explicit(&mut k, raw, ty, 1, false)?;
        if last {
            k.check_closed(ty, TYPE, false)?;
            let b = Binding {
                name: name.clone(),
                ty,
                request: Request::Synthesize(ty),
                line,
            };
            let term = proof.assignment(&mut k, &name, ty, b.request)?;
            let graph = proof.graph.as_ref().unwrap();
            let goal = graph.index(ty).ok_or("missing linked goal")? + 1;
            let body = graph.index(term).ok_or("missing linked body")? + 1;
            bounded(&mut k, term, &globals)?;
            let mark = k.mark();
            let (flow, _) = tape.occurrence(&mut k, term, Some(ty), &mut vec![])?;
            k.discard_failed(mark);
            tape.row(&mut k, format_args!("root {slot} {goal} {body} {flow}"))?;
            parser.finish(&mut k, &b, term, "replayed")?;
        } else {
            k.classify(ty)?;
            k.declare(&name, ty, None)?;
        }
        globals.insert(k.lookup(&name)?);
    }
    if proof.total < 2 || !last || proof.graph.unwrap().text != dag {
        return Err("noncanonical or mismatched linked LF graph".into());
    }
    match tape.stream {
        Stream::Emit(text) => Ok(text),
        Stream::Check("") => Ok(format!("verified {} linked events\n", tape.rows)),
        Stream::Check(_) => Err("extra linked event material".into()),
    }
}

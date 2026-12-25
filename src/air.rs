//! Deterministic lowering for a bounded existential fragment. The same
//! immutable factors supply the public statement and check candidate values.
use crate::frontend::Program;
use crate::number::{Pool, Word};
use crate::scalar::{Equation, Graph, Op, Relation, Sort, Source};
use crate::solver;
use std::fmt::Write;

pub enum Mode {
    Statement,
    Witness,
    Separator {
        arg: Option<usize>,
        case_file: Option<String>,
        cold: bool,
    },
}

// A case conditions an existing query. Coordinates refer to the original
// boundary, so the graph and the order of the emitted record never change.
fn pins(line: &str) -> Result<Vec<(usize, &str)>, String> {
    let mut values = Vec::new();
    for binding in line.split_whitespace() {
        let (arg, digits) = binding.split_once('=').ok_or("expected ARG=VALUE")?;
        if arg.is_empty() || !arg.bytes().all(|x| x.is_ascii_digit()) {
            return Err("expected decimal ARG=VALUE".into());
        }
        let index = arg
            .parse::<usize>()
            .ok()
            .and_then(|i| i.checked_sub(1))
            .ok_or("expected one-based case argument")?;
        values.push((index, digits));
    }
    if values.is_empty() {
        return Err("expected a nonempty case".into());
    }
    Ok(values)
}

impl Graph<'_> {
    fn validate(&self, p: &Pool, bits: usize) -> Result<(), String> {
        let mut private = false;
        for wire in self.wires() {
            if let Source::Constant(n) = wire.source {
                if p.negative(n) || !p.fits_bits(n, bits) {
                    return Err(format!("AIR constant outside {bits}-bit naturals"));
                }
            } else {
                private = true;
            }
        }
        for f in self.factors() {
            if f.relation.sort() == Sort::Int {
                return Err(format!(
                    "unsupported AIR operator: signed arithmetic at {}",
                    self.location(f.scope)
                ));
            }
        }
        if !private {
            return Err("expected at least one witness wire".into());
        }
        Ok(())
    }

    #[cfg(all(test, feature = "bench"))]
    pub(crate) fn checked_statement(&self, pool: &Pool, bits: usize) -> Result<String, String> {
        self.validate(pool, bits)?;
        Ok(self.statement(pool, bits))
    }

    fn statement(&self, pool: &Pool, bits: usize) -> String {
        let mut out = format!("NO-NAT-1 {bits}\n");
        let mut wires = self.wires().iter().enumerate().peekable();
        let declare = |out: &mut String, source| match source {
            Source::Constant(n) => writeln!(out, "k {}", pool.show(n)).unwrap(),
            _ => out.push_str("v\n"),
        };
        for f in self.factors() {
            while let Some((_, w)) = wires.next_if(|(i, _)| *i < f.declared) {
                declare(&mut out, w.source);
            }
            match f.relation {
                Relation::Domain(_, _) => (),
                Relation::Between([l, h, x]) => writeln!(out, "le {l} {x}\nle {x} {h}").unwrap(),
                Relation::Equal([x, y]) => writeln!(out, "eq {x} {y}").unwrap(),
                Relation::Different(_, [x, y]) => writeln!(out, "ne {x} {y}").unwrap(),
                Relation::Less(_, [x, y]) => writeln!(out, "lt {x} {y}").unwrap(),
                Relation::AtMost([x, y]) => writeln!(out, "le {x} {y}").unwrap(),
                Relation::Define(Equation {
                    op,
                    ports: [x, y, z],
                    ..
                }) => match op {
                    Op::Add => writeln!(out, "add {x} {y} {z}").unwrap(),
                    Op::Sub => writeln!(out, "add {z} {y} {x}").unwrap(),
                    Op::Mul => writeln!(out, "mul {x} {y} {z}").unwrap(),
                },
            }
        }
        for (_, w) in wires {
            declare(&mut out, w.source);
        }
        out
    }

    fn record(&self, p: &Pool, cells: &[Word], out: &mut String) {
        out.push_str("$values");
        for (w, &n) in self.wires().iter().zip(cells) {
            if !matches!(w.source, Source::Constant(_)) {
                write!(out, " {}", p.show(n)).unwrap();
            }
        }
        out.push('\n');
    }
}

pub fn compile(
    program: &Program,
    pool: &mut Pool,
    bits: usize,
    mode: Mode,
    mut budget: usize,
) -> Result<String, String> {
    if !(16..=512).contains(&bits) || bits % 16 != 0 {
        return Err("AIR width must be a multiple of 16 between 16 and 512".to_string());
    }
    if program.queries.len() != 1
        || program.queries[0].all && !matches!(mode, Mode::Separator { .. })
    {
        return Err("AIR expects one existential query".to_string());
    }
    let graph = Graph::lower(program, &program.queries[0], budget)?;
    graph.validate(pool, bits)?;
    match mode {
        Mode::Statement => Ok(graph.statement(pool, bits)),
        Mode::Witness => {
            let mut result = String::new();
            solver::assignments(&graph.query(), pool, &mut budget, |p, choices, _| {
                if let Some(cells) = graph.reconstruct(p, choices.iter().copied(), bits) {
                    graph.record(p, &cells, &mut result);
                    return Ok(std::ops::ControlFlow::Break(()));
                }
                Ok(std::ops::ControlFlow::Continue(()))
            })?;
            if result.is_empty() {
                Err("AIR witness: no_answer".into())
            } else {
                Ok(result)
            }
        }
        Mode::Separator {
            arg,
            case_file,
            cold,
        } => {
            let cases = case_file
                .map(|path| {
                    std::fs::read_to_string(&path).map_err(|_| format!("cannot read {path}"))
                })
                .transpose()?;
            // Publish the census atomically. Incomplete enumeration is an error.
            let mut result = String::new();
            let mut report = String::new();
            let cold = cold || cases.is_none();
            let batch = match cases.as_deref() {
                None => vec![Vec::new()],
                Some("") => return Err("expected at least one case".into()),
                Some(text) => text.lines().map(pins).collect::<Result<Vec<_>, _>>()?,
            };
            let mut plan = match arg {
                Some(index) => graph.separator(pool, bits, index, &mut budget)?,
                None => graph.automatic(pool, bits, &batch, &mut budget)?,
            };
            let method = if arg.is_none() {
                plan.description()
            } else {
                String::new()
            };
            for bindings in &batch {
                let start = result.len();
                let stats = plan.enumerate(bindings, cold, &mut budget, |p, cells| {
                    graph.record(p, cells, &mut result)
                })?;
                let method = if arg.is_none() && stats.is_direct() {
                    "direct "
                } else {
                    &method
                };
                writeln!(report, "{method}{stats}").unwrap();
                if result.len() == start {
                    result.push_str("no_answer\n");
                }
            }
            eprint!("{report}");
            Ok(result)
        }
    }
}

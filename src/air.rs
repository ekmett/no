//! Deterministic lowering for a bounded, existential fragment. Statement
//! generation does not enter the solver or depend on a chosen witness.
use crate::frontend::{Id, Program, Query, Term};
use crate::number::{Pool, Word};
use crate::solver;
use std::collections::HashMap;

struct Builder<'a> {
    program: &'a Program,
    pool: &'a Pool,
    nodes: Vec<Term>,
    goals: Vec<Id>,
    private: Vec<Id>,
    ids: HashMap<Id, usize>,
    constants: HashMap<Word, Id>,
    expressions: HashMap<(&'static str, Id, Id), Id>,
    statement: String,
    path: Vec<String>,
    bits: usize,
    fuel: usize,
}

impl Builder<'_> {
    fn push(&mut self, t: Term) -> Id {
        let i = self.nodes.len();
        self.nodes.push(t);
        i
    }

    fn wire(&mut self, value: Option<Word>) -> Result<Id, String> {
        if let Some(n) = value {
            if let Some(&id) = self.constants.get(&n) {
                return Ok(id);
            }
            if self.pool.negative(n) || !self.pool.fits_bits(n, self.bits) {
                return Err(format!("AIR constant outside {}-bit naturals", self.bits));
            }
        }
        let id = if let Some(n) = value {
            self.statement
                .push_str(&format!("k {}\n", self.pool.show(n)));
            let i = self.push(Term::Num(n));
            self.constants.insert(n, i);
            i
        } else {
            self.statement.push_str("v\n");
            let i = self.push(Term::Free);
            self.private.push(i);
            i
        };
        self.ids.insert(id, self.ids.len());
        Ok(id)
    }
    fn emit(&mut self, op: &str, args: &[Id]) {
        self.statement.push_str(op);
        for i in args {
            self.statement.push_str(&format!(" {}", self.ids[i]));
        }
        self.statement.push('\n');
    }
    fn constrain(&mut self, name: &str, values: &[Id]) -> Result<(), String> {
        match (name, values) {
            ("natural", [_]) => (),
            ("between" | "$between", [l, h, x]) => {
                self.emit("le", &[*l, *x]);
                self.emit("le", &[*x, *h]);
            }
            ("=", [_, _]) => self.emit("eq", values),
            ("!=" | "neq" | "ne", [_, _]) => self.emit("ne", values),
            ("<" | "lt", [_, _]) => self.emit("lt", values),
            ("<=", [_, _]) => self.emit("le", values),
            (">", [x, y]) => self.emit("lt", &[*y, *x]),
            (">=", [x, y]) => self.emit("le", &[*y, *x]),
            _ => return self.expand(name, values),
        }
        let i = self.push(Term::Call(name.to_string(), values.to_vec()));
        self.goals.push(i);
        Ok(())
    }
    fn expand(&mut self, name: &str, args: &[Id]) -> Result<(), String> {
        if self.path.len() >= 64 || self.path.iter().any(|n| n == name) {
            return Err(format!("recursive or deep AIR call to {}", name));
        }
        let mut matches = self
            .program
            .clauses
            .iter()
            .filter(|c| c.name == name && c.head.len() == args.len());
        let c = matches
            .next()
            .ok_or_else(|| format!("unsupported AIR goal {}/{}", name, args.len()))?;
        if matches.next().is_some() || c.constructor.as_deref().is_some_and(|n| n != "decide") {
            return Err(format!(
                "AIR needs one arithmetic definition or %rule for {}",
                name
            ));
        }
        self.path.push(name.to_string());
        let mut map = HashMap::new();
        for (&h, &x) in c.head.iter().zip(args) {
            if !matches!(c.nodes[h], Term::Free | Term::Num(_)) {
                return Err("AIR expects scalar head patterns".to_string());
            }
            if matches!(c.nodes[h], Term::Free) && !map.contains_key(&h) {
                map.insert(h, x);
            } else {
                let y = self.scalar(&c.nodes, h, &mut map)?;
                self.constrain("=", &[x, y])?;
            }
        }
        for &g in &c.body {
            self.goal(&c.nodes, g, &mut map)?;
        }
        self.path.pop();
        Ok(())
    }
    fn scalar(&mut self, nodes: &[Term], i: Id, map: &mut HashMap<Id, Id>) -> Result<Id, String> {
        if let Some(&j) = map.get(&i) {
            return Ok(j);
        }
        let v = match nodes[i] {
            Term::Free => self.wire(None)?,
            Term::Num(n) => self.wire(Some(n))?,
            _ => return Err("AIR requires scalar natural operands".to_string()),
        };
        map.insert(i, v);
        Ok(v)
    }
    fn goal(&mut self, nodes: &[Term], g: Id, map: &mut HashMap<Id, Id>) -> Result<(), String> {
        self.fuel = self
            .fuel
            .checked_sub(1)
            .ok_or("AIR expansion budget exhausted".to_string())?;
        match &nodes[g] {
            Term::Call(name, args) => {
                let mut values = Vec::new();
                for &a in args {
                    values.push(self.scalar(nodes, a, map)?);
                }
                self.constrain(name, &values)
            }
            Term::Define(v, expr) => {
                let Term::Call(name, args) = &nodes[*expr] else {
                    return Err("invalid AIR equation".to_string());
                };
                if args.len() != 2 {
                    return Err("expected binary AIR equation".to_string());
                }
                let x = self.scalar(nodes, args[0], map)?;
                let (op, gate, right) = match name.as_str() {
                    "+" => ("+", "add", args[1]),
                    "-" => ("-", "add", args[1]),
                    "*" => ("*", "mul", args[1]),
                    "**" if matches!(nodes[args[1]], Term::Num(n) if n.index_value() == Some(2)) => {
                        ("*", "mul", args[0])
                    }
                    _ => return Err(format!("unsupported AIR operator {}", name)),
                };
                // Inlining can identify operands that were distinct in local ANF.
                // Only a fresh temporary can be replaced. A result supplied by
                // the caller is a constraint, even when its RHS is shared.
                let fresh = !map.contains_key(v);
                if fresh {
                    let known = match nodes[right] {
                        Term::Num(n) => self.constants.get(&n),
                        _ => map.get(&right),
                    };
                    if let Some(&z) = known.and_then(|&y| self.expressions.get(&(op, x, y))) {
                        map.insert(*v, z);
                        return Ok(());
                    }
                }
                let z = self.scalar(nodes, *v, map)?;
                let y = self.scalar(nodes, right, map)?;
                if fresh {
                    self.expressions.insert((op, x, y), z);
                }
                let wires = if op == "-" { [z, y, x] } else { [x, y, z] };
                self.emit(gate, &wires);
                let rhs = self.push(Term::Call(op.to_string(), vec![x, y]));
                let eq = self.push(Term::Define(z, rhs));
                self.goals.push(eq);
                Ok(())
            }
            _ => Err("higher-order calls are outside the arithmetic AIR".to_string()),
        }
    }
}

pub fn compile(
    program: &Program,
    pool: &mut Pool,
    bits: usize,
    witness: bool,
    mut budget: usize,
) -> Result<String, String> {
    if !(16..=512).contains(&bits) || bits % 16 != 0 {
        return Err("AIR width must be a multiple of 16 between 16 and 512".to_string());
    }
    if program.queries.len() != 1 || program.queries[0].all {
        return Err("AIR expects one existential query".to_string());
    }
    let q = &program.queries[0];
    let mut b = Builder {
        program,
        pool,
        bits,
        fuel: budget,
        nodes: Vec::new(),
        goals: Vec::new(),
        ids: HashMap::new(),
        constants: HashMap::new(),
        expressions: HashMap::new(),
        path: Vec::new(),
        private: Vec::new(),
        statement: format!("NO-NAT-1 {}\n", bits),
    };
    let mut map = HashMap::new();
    for &g in &q.setup {
        b.goal(&q.nodes, g, &mut map)?;
    }
    b.goal(&q.nodes, q.root, &mut map)?;
    if b.private.is_empty() {
        return Err("expected at least one witness wire".to_string());
    }
    if !witness {
        return Ok(b.statement);
    }
    let root = b.nodes.len();
    b.nodes.push(Term::Call("$values".to_string(), b.private));
    let flat = Query {
        bindings: Vec::new(),
        nodes: b.nodes,
        setup: b.goals,
        root,
        all: false,
    };
    let answer = solver::solve(
        &Program::default(),
        &flat,
        pool,
        false,
        solver::Output::Search,
        &mut budget,
    )?;
    if !answer.starts_with("$values ") {
        return Err(format!("AIR witness: {}", answer.trim()));
    }
    for field in answer.split_whitespace().skip(1) {
        let value = pool.integer(field);
        if pool.negative(value) || !pool.fits_bits(value, bits) {
            return Err(format!("AIR witness exceeds {} bits", bits));
        }
    }
    Ok(answer)
}

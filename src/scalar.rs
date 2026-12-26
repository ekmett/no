//! A scalar factor's ports always name original coordinates. Solver
//! representatives and the order in which a witness becomes known are
//! deliberately absent. Each call instantiates its own binding environment.
mod cuts;
mod forms;
mod projection;
mod quotient;
pub(crate) use projection::RankedRuns;
mod separator;

use crate::anf::signed_arithmetic;
use crate::frontend::{builtin, Clause, Id, Program, Query, Term};
use crate::number::{zero, Pool, Word};
use std::collections::HashMap;

// Internal observation of a complete choice tuple, shared by scalar
// statement lowering and separator subqueries.
pub(crate) const VALUES: &str = "$values";

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
}

// Each set bit is an original or folded residue. The period is
// always a power of two and the two masks have at most 64 pairs.
#[inline]
fn products(x: u64, mut y: u64, period: u32) -> u64 {
    let mut out = 0;
    while y != 0 {
        let b = y.trailing_zeros();
        y &= y - 1;
        let mut xs = x;
        while xs != 0 {
            out |= 1u64 << ((b * xs.trailing_zeros()) & (period - 1));
            xs &= xs - 1;
        }
    }
    out
}

// Pull a result mask back through y = shift ± x modulo 64.
pub(crate) fn pull_residues(mask: u64, reflected: bool, shift: u32) -> u64 {
    if reflected {
        mask.reverse_bits().rotate_left(shift + 1)
    } else {
        mask.rotate_right(shift)
    }
}

impl Op {
    fn symbol(self, sort: Sort) -> &'static str {
        match (self, sort) {
            (Self::Add, Sort::Nat) => "+",
            (Self::Sub, Sort::Nat) => "-",
            (Self::Mul, Sort::Nat) => "*",
            (Self::Add, Sort::Int) => "int_add",
            (Self::Sub, Sort::Int) => "sub",
            (Self::Mul, Sort::Int) => "int_mul",
        }
    }

    pub(crate) fn wire_residues(self, x: u64, y: u64, same_wire: bool) -> u64 {
        if same_wire {
            self.linked_residues(x, y, false, 0)
        } else {
            self.residues(x, y)
        }
    }

    // y = shift ± x (mod 64). Pull the right mask back to the left
    // before visiting pairs. At most one right residue matches each bit.
    pub(crate) fn linked_residues(self, x: u64, y: u64, reflected: bool, shift: u32) -> u64 {
        let shift = shift & 63;
        let mut input = x & pull_residues(y, reflected, shift);
        if input == 0 {
            return 0;
        }
        match (self, reflected) {
            (Self::Add, true) => return 1u64.rotate_left(shift),
            (Self::Sub, false) => return 1u64.rotate_right(shift),
            _ => (),
        }
        let mut out = 0;
        while input != 0 {
            let r = input.trailing_zeros();
            input &= input - 1;
            let other = if reflected { shift + 64 - r } else { shift + r };
            let image = match self {
                Self::Add => r + other,
                Self::Sub => r.wrapping_sub(other),
                Self::Mul => r * other,
            };
            out |= 1u64.rotate_left(image);
        }
        out
    }

    fn residues(self, mut x: u64, mut y: u64) -> u64 {
        if self == Op::Mul {
            // One residue can stand for many values. This identity
            // applies to the mask only, never to the wire equation.
            const UNIT: u64 = 1 << 1;
            if x == UNIT {
                return y;
            }
            if y == UNIT {
                return x;
            }
            if x.count_ones() * y.count_ones() <= u64::BITS {
                return products(x, y, u64::BITS);
            }
            let mut period = u64::BITS;
            // Fold congruent classes until their rectangle fits the
            // pair budget. Two full 8-bit masks already fit.
            loop {
                period /= 2;
                let low = (1u64 << period) - 1;
                x = (x | x >> period) & low;
                y = (y | y >> period) & low;
                if x == low && y == low {
                    return u64::MAX;
                }
                if x.count_ones() * y.count_ones() <= u64::BITS {
                    break;
                }
            }
            let mut out = products(x, y, period);
            while period < u64::BITS {
                out |= out << period;
                period *= 2;
            }
            return out;
        }
        let mut out = 0;
        while y != 0 && out != u64::MAX {
            let b = y.trailing_zeros();
            y &= y - 1;
            out |= if self == Op::Add {
                x.rotate_left(b)
            } else {
                x.rotate_right(b)
            };
        }
        out
    }

    pub(crate) fn eval(self, p: &mut Pool, mut x: Word, y: Word) -> Word {
        match self {
            Self::Add => p.add(&mut x, y),
            Self::Sub => p.sub(&mut x, y),
            Self::Mul => p.mul(&mut x, y),
        }
        x
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Sort {
    Nat,
    Int,
}

// A single semantic equation view for immutable factors and delayed ANF
// equations. IDs belong to the caller; this view never chases aliases.
#[derive(Clone, Copy)]
pub struct Equation {
    pub op: Op,
    pub sort: Sort,
    pub ports: [Id; 3],
}

impl Equation {
    pub fn from_anf(nodes: &[Term], z: Id, rhs: Id) -> Option<Self> {
        let Term::Call(name, args) = &nodes[rhs] else {
            return None;
        };
        let [x, mut y] = args[..] else {
            return None;
        };
        let signed = signed_arithmetic(name, 2);
        let op = match signed.unwrap_or(name) {
            "+" => Op::Add,
            "-" => Op::Sub,
            "*" => Op::Mul,
            "**" if matches!(nodes[y],Term::Num(n) if n.index_value()==Some(2)) => {
                y = x;
                Op::Mul
            }
            _ => return None,
        };
        Some(Self {
            op,
            sort: if signed.is_some() {
                Sort::Int
            } else {
                Sort::Nat
            },
            ports: [x, y, z],
        })
    }
}

#[derive(Clone, Copy)]
pub enum Relation {
    Domain(Sort, [Id; 1]),
    Between([Id; 3]), // lower, upper, value
    Equal([Id; 2]),
    Different(Sort, [Id; 2]),
    Less(Sort, [Id; 2]),
    AtMost([Id; 2]),
    Define(Equation),
}

impl Relation {
    pub(crate) fn guard(name: &str, args: &[Id]) -> Option<Self> {
        Some(match (name, args) {
            (builtin::NATURAL, &[x]) => Relation::Domain(Sort::Nat, [x]),
            ("$integer", &[x]) => Relation::Domain(Sort::Int, [x]),
            ("int_lt", &[x, y]) => Relation::Less(Sort::Int, [x, y]),
            ("int_ne", &[x, y]) => Relation::Different(Sort::Int, [x, y]),
            (builtin::BETWEEN, &[l, h, x]) => Relation::Between([l, h, x]),
            ("=", &[x, y]) => Relation::Equal([x, y]),
            ("!=" | builtin::NEQ | "ne", &[x, y]) => Relation::Different(Sort::Nat, [x, y]),
            ("<" | "lt", &[x, y]) | (">", &[y, x]) => Relation::Less(Sort::Nat, [x, y]),
            ("<=", &[x, y]) | (">=", &[y, x]) => Relation::AtMost([x, y]),
            _ => return None,
        })
    }

    pub(crate) fn holds(self, pool: &mut Pool, [x, y, z]: [Word; 3]) -> bool {
        match self {
            Self::Domain(Sort::Nat, _) => !pool.negative(x),
            Self::Domain(Sort::Int, _) => true,
            Self::Equal(_) => x == y,
            Self::Different(_, _) => x != y,
            Self::Less(_, _) => pool.less(x, y),
            Self::AtMost(_) => !pool.less(y, x),
            Self::Between(_) => !pool.less(z, x) && !pool.less(y, z),
            Self::Define(eq) => eq.op.eval(pool, x, y) == z,
        }
    }

    pub fn sort(&self) -> Sort {
        match self {
            Self::Domain(s, _) | Self::Different(s, _) | Self::Less(s, _) => *s,
            Self::Define(eq) => eq.sort,
            _ => Sort::Nat,
        }
    }

    pub(crate) fn ports(&self) -> &[Id] {
        match self {
            Self::Domain(_, xs) => xs,
            Self::Between(xs) => xs,
            Self::Equal(xs) | Self::Different(_, xs) | Self::Less(_, xs) | Self::AtMost(xs) => xs,
            Self::Define(eq) => &eq.ports,
        }
    }

    fn goal(self, nodes: &mut Vec<Term>, mut address: impl FnMut(Id) -> Id) -> Term {
        let name = match self {
            Self::Domain(Sort::Nat, _) => builtin::NATURAL,
            Self::Domain(Sort::Int, _) => "$integer",
            Self::Between(_) => builtin::BETWEEN,
            Self::Equal(_) => "=",
            Self::Different(Sort::Nat, _) => "!=",
            Self::Different(Sort::Int, _) => "int_ne",
            Self::Less(Sort::Nat, _) => "<",
            Self::Less(Sort::Int, _) => "int_lt",
            Self::AtMost(_) => "<=",
            Self::Define(Equation {
                op,
                ports: [a, b, z],
                sort,
            }) => {
                let id = nodes.len();
                nodes.push(Term::Call(
                    op.symbol(sort).into(),
                    vec![address(a), address(b)],
                ));
                return Term::Define(address(z), id);
            }
        };
        Term::Call(
            name.into(),
            self.ports().iter().copied().map(address).collect(),
        )
    }
}

#[derive(Clone, Copy)]
pub enum Source {
    Constant(Word),
    Choice,
    // Exactly this factor may fill a missing value during reconstruction.
    Result(usize),
}

pub struct Wire {
    pub source: Source,
    incident: Vec<usize>,
}

pub struct Factor {
    pub relation: Relation,
    pub scope: usize,
    pub declared: usize,
}

struct Scope<'a> {
    caller: Option<usize>,
    clause: Option<&'a Clause>,
    locals: HashMap<Id, Id>,
}

#[derive(Default)]
pub struct Graph<'a> {
    wires: Vec<Wire>,
    factors: Vec<Factor>,
    scopes: Vec<Scope<'a>>,
    // Preserve source argument order and repetitions. Hidden choices
    // may change while the same observable tuple remains fixed.
    boundary: Vec<Id>,
}

fn spend(fuel: &mut usize, cost: usize) -> Result<(), String> {
    *fuel = fuel.checked_sub(cost).ok_or("separator budget exhausted")?;
    Ok(())
}

impl<'a> Graph<'a> {
    pub fn lower(program: &'a Program, query: &Query, fuel: usize) -> Result<Self, String> {
        if program.primitive_proofs(query).is_some() || program.incomplete_query(query) {
            return Err("AIR needs one arithmetic definition without extra rules".into());
        }
        let mut b = Builder {
            program,
            graph: Self::default(),
            literals: HashMap::new(),
            expressions: HashMap::new(),
            fuel,
        };
        let top = b.scope(None, None);
        let nodes = query.resolved_nodes();
        for &g in query.setup.iter().chain([&query.root]) {
            b.goal(top, &nodes, g)?;
        }
        // Keep the same lower bounds when solving the projected equations.
        // Natural wires already carry this condition in the emitted AIR.
        for slot in query.natural_inputs() {
            let id = b.scalar(top, &nodes, slot)?;
            b.factor(top, Relation::Domain(Sort::Nat, [id]));
        }
        let Term::Call(_, ports) = &nodes[query.root] else {
            return Err("expected scalar query".into());
        };
        for &port in ports {
            let wire = b
                .known(top, &nodes, port)
                .ok_or("missing scalar argument")?;
            b.graph.boundary.push(wire);
        }
        Ok(b.graph)
    }

    pub fn wires(&self) -> &[Wire] {
        &self.wires
    }
    pub fn factors(&self) -> &[Factor] {
        &self.factors
    }

    // Each edge in the call tree records the original clause and its
    // actual binding map. Sharing a wire never identifies two invocations.
    pub fn location(&self, mut scope: usize) -> String {
        let mut path = Vec::new();
        while let Some(parent) = self.scopes[scope].caller {
            let clause = self.scopes[scope].clause.unwrap();
            path.push(format!("{} at line {}", clause.label, clause.line));
            scope = parent;
        }
        path.push("%query".to_string());
        path.reverse();
        path.join(" -> ")
    }

    // Each original port occurs in the boundary; a repeated reference
    // denotes only one choice. Hidden choices follow in declaration order.
    fn choices(&self) -> Vec<Id> {
        let mut supplied = vec![false; self.wires.len()];
        self.boundary
            .iter()
            .copied()
            .chain(0..self.wires.len())
            .filter(|&i| {
                matches!(self.wires[i].source, Source::Choice)
                    && !std::mem::replace(&mut supplied[i], true)
            })
            .collect()
    }

    // Wire IDs are the initial prefix of the search heap, while term IDs
    // and pending-goal order are private to this one execution.
    pub fn query(&self) -> Query {
        let mut nodes = Vec::new();
        for wire in &self.wires {
            nodes.push(match wire.source {
                Source::Constant(k) => Term::Num(k),
                Source::Choice | Source::Result(_) => Term::Free,
            });
        }
        let mut setup = Vec::new();
        for f in &self.factors {
            let goal = f.relation.goal(&mut nodes, |wire| wire);
            setup.push(nodes.len());
            nodes.push(goal);
        }
        let root = nodes.len();
        nodes.push(Term::Call(VALUES.into(), self.choices()));
        Query::new(nodes, setup, root, false)
    }

    // For an assignment to the free choices, at most one full record
    // extends it. Wake only incident obligations. Both x ports of x*x must
    // be read even though x is registered as a dependency just once.
    pub fn reconstruct(
        &self,
        pool: &mut Pool,
        choices: impl IntoIterator<Item = (Id, Word)>,
        bits: usize,
    ) -> Option<Vec<Word>> {
        let valid = |p: &Pool, x: Word| !p.negative(x) && p.fits_bits(x, bits);
        let mut ready = Vec::new();
        let mut cells = vec![None; self.wires.len()];
        for (id, w) in self.wires.iter().enumerate() {
            if let Source::Constant(k) = w.source {
                if !valid(pool, k) {
                    return None;
                }
                cells[id] = Some(k);
                ready.push(id);
            }
        }
        for (id, n) in choices {
            if !matches!(self.wires.get(id)?.source, Source::Choice)
                || !valid(pool, n)
                || cells[id].replace(n).is_some()
            {
                return None;
            }
            ready.push(id);
        }
        let mut done = vec![false; self.factors.len()];
        while let Some(id) = ready.pop() {
            for &i in &self.wires[id].incident {
                if done[i] {
                    continue;
                }
                let f = self.factors[i].relation;
                let mut values = [zero(); 3];
                let mut missing = false;
                for (dst, &wire) in values.iter_mut().zip(f.ports()) {
                    if let Some(n) = cells[wire] {
                        *dst = n;
                    } else if !matches!(self.wires[wire].source, Source::Result(j) if i == j) {
                        missing = true;
                        break;
                    }
                }
                if missing {
                    continue;
                }
                if let Relation::Define(eq) = f {
                    let out = eq.ports[2];
                    if cells[out].is_none() {
                        let n = eq.op.eval(pool, values[0], values[1]);
                        if !valid(pool, n) {
                            return None;
                        }
                        cells[out] = Some(n);
                        ready.push(out);
                        done[i] = true;
                        continue;
                    }
                }
                if !f.holds(pool, values) {
                    return None;
                }
                done[i] = true;
            }
        }
        if !done.iter().all(|&x| x) {
            return None;
        }
        cells.into_iter().collect()
    }
}

struct Builder<'a> {
    program: &'a Program,
    graph: Graph<'a>,
    literals: HashMap<Word, Id>,
    expressions: HashMap<(Sort, Op, Id, Id), Id>,
    fuel: usize,
}

impl<'a> Builder<'a> {
    fn scope(&mut self, caller: Option<usize>, clause: Option<&'a Clause>) -> usize {
        let id = self.graph.scopes.len();
        self.graph.scopes.push(Scope {
            caller,
            clause,
            locals: HashMap::new(),
        });
        id
    }

    fn factor(&mut self, scope: usize, relation: Relation) {
        let i = self.graph.factors.len();
        let ports = relation.ports();
        for (n, &v) in ports.iter().enumerate() {
            if !ports[..n].contains(&v) {
                self.graph.wires[v].incident.push(i);
            }
        }
        self.graph.factors.push(Factor {
            relation,
            scope,
            declared: self.graph.wires.len(),
        });
    }

    fn known(&self, scope: usize, nodes: &[Term], i: Id) -> Option<Id> {
        match nodes[i] {
            Term::Num(n) => self.literals.get(&n).copied(),
            _ => self.graph.scopes[scope].locals.get(&i).copied(),
        }
    }

    fn scalar(&mut self, scope: usize, nodes: &[Term], i: Id) -> Result<Id, String> {
        if let Some(v) = self.known(scope, nodes, i) {
            return Ok(v);
        }
        let id = self.graph.wires.len();
        let source = match nodes[i] {
            Term::Free => Source::Choice,
            Term::Num(n) => {
                self.literals.insert(n, id);
                Source::Constant(n)
            }
            _ => return Err("AIR requires scalar natural operands".into()),
        };
        self.graph.wires.push(Wire {
            source,
            incident: Vec::new(),
        });
        self.graph.scopes[scope].locals.insert(i, id);
        Ok(id)
    }

    fn call(&mut self, parent: usize, name: &str, args: &[Id]) -> Result<(), String> {
        let Some(guard) = Relation::guard(name, args) else {
            return self.expand(parent, name, args);
        };
        self.factor(parent, guard);
        Ok(())
    }

    fn expand(&mut self, parent: usize, name: &str, args: &[Id]) -> Result<(), String> {
        let mut ancestor = parent;
        for depth in 0.. {
            let here = &self.graph.scopes[ancestor];
            if depth >= 64 || here.clause.is_some_and(|c| c.name == name) {
                return Err(format!("recursive or deep AIR call to {}", name));
            }
            if let Some(caller) = here.caller {
                ancestor = caller;
            } else {
                break;
            }
        }
        let mut matching = self
            .program
            .clauses
            .iter()
            .filter(|c| c.name == name && c.head.len() == args.len());
        let clause = matching
            .next()
            .ok_or_else(|| format!("unsupported AIR goal {}/{}", name, args.len()))?;
        if clause.constructor.is_some() && self.program.incomplete_family(name)
            || self.program.shared_decision(name)
            || matching.next().is_some()
            || clause.constructor.as_deref().is_some_and(|n| n != "decide")
        {
            return Err(format!(
                "AIR needs one arithmetic definition or %rule for {}",
                name
            ));
        }
        let scope = self.scope(Some(parent), Some(clause));
        for (&h, &v) in clause.head.iter().zip(args) {
            if matches!(clause.nodes[h], Term::Free)
                && !self.graph.scopes[scope].locals.contains_key(&h)
            {
                self.graph.scopes[scope].locals.insert(h, v);
            } else {
                let bound = self.scalar(scope, &clause.nodes, h)?;
                self.factor(scope, Relation::Equal([v, bound]));
            }
        }
        // A checked decision may ignore a data argument. Its free
        // input is not a scalar wire, even if the body uses only numbers.
        // Check the original slots before caller aliases can merge them.
        let mut domains = clause
            .constructor
            .as_ref()
            .map(|_| std::collections::HashSet::new());
        for &g in &clause.body {
            self.goal(scope, &clause.nodes, g)?;
            if let (Some(seen), Term::Call(op, xs)) = (&mut domains, &clause.nodes[g]) {
                if let Some(Relation::Domain(_, [slot])) = Relation::guard(op, xs) {
                    seen.insert(slot);
                }
            }
        }
        if domains.is_some_and(|seen| clause.head.iter().any(|slot| !seen.contains(slot))) {
            return Err(format!("AIR needs scalar arguments for {name}"));
        }
        Ok(())
    }

    fn goal(&mut self, scope: usize, nodes: &[Term], g: Id) -> Result<(), String> {
        self.fuel = self
            .fuel
            .checked_sub(1)
            .ok_or("AIR expansion budget exhausted")?;
        match &nodes[g] {
            Term::Call(name, args) => {
                let values = args
                    .iter()
                    .map(|&i| self.scalar(scope, nodes, i))
                    .collect::<Result<Vec<_>, _>>()?;
                self.call(scope, name, &values)
            }
            Term::Define(z, rhs) => {
                let mut equation = Equation::from_anf(nodes, *z, *rhs).ok_or_else(|| {
                    format!("unsupported AIR operator at {}", self.graph.location(scope))
                })?;
                let [x, y, _] = equation.ports;
                let x = self.scalar(scope, nodes, x)?;
                // Only a fresh ANF destination may be replaced by a shared
                // result. A pre-bound variable contributes an obligation.
                let fresh = self.known(scope, nodes, *z).is_none();
                if fresh {
                    if let Some(old) = self
                        .known(scope, nodes, y)
                        .and_then(|y| self.expressions.get(&(equation.sort, equation.op, x, y)))
                    {
                        self.graph.scopes[scope].locals.insert(*z, *old);
                        return Ok(());
                    }
                }
                let out = self.scalar(scope, nodes, *z)?;
                let y = self.scalar(scope, nodes, y)?;
                equation.ports = [x, y, out];
                if fresh {
                    self.expressions
                        .insert((equation.sort, equation.op, x, y), out);
                    self.graph.wires[out].source = Source::Result(self.graph.factors.len());
                }
                self.factor(scope, Relation::Define(equation));
                Ok(())
            }
            _ => Err("higher-order calls are outside the arithmetic AIR".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{discovery, lf::Kernel};

    fn with_graph(source: &str, run: impl FnOnce(&Graph, &mut Pool)) {
        let mut kernel = Kernel::new(100_000);
        let mut parser = discovery::parser(source).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        run(&graph, &mut kernel.pool().clone())
    }

    #[test]
    fn first_row_transfers_the_lower_bound_to_the_observed_wire() {
        // Y has a wide window until the comparison transfers X's
        // lower endpoint. The only answer fits a 16-bit statement.
        let mut source = String::from("values : nat -> nat -> type = x y => ");
        for n in 59_970..=60_000 {
            source.push_str(&format!("lt {n} x & "));
        }
        source.push_str("lt x y & lt y 60003\n%query values X Y");
        with_graph(&source, |graph, pool| {
            let mut found = None;
            let mut budget = crate::DEFAULT_STEPS;
            crate::solver::first_assignment(&graph.query(), pool, &mut budget, |p, row| {
                found = graph.reconstruct(p, row.iter().copied(), 16);
                found.is_some()
            })
            .unwrap();
            let cells = found.unwrap();
            let answer = graph
                .boundary
                .iter()
                .map(|&i| pool.show(cells[i]))
                .collect::<Vec<_>>();
            assert_eq!(answer, ["60001", "60002"]);
        });
    }

    #[test]
    fn fresh_results_start_at_their_original_writer() {
        // The first call can allocate the output before the literal.
        // The second can share the expression. The final call binds both
        // head positions to one wire before its definition is visited.
        for arg in ["_", "(K*K)"] {
            let source = format!(
                "%rule shift : X+1=Y -> next X Y\n\
                %rule fixed : square X (X*X)\n\
                %rule all : next X Y -> next X Z -> square X X -> triple X Y Z\n\
                %query triple {arg} _ _"
            );
            with_graph(&source, |g, pool| {
                let mut addition = false;
                let mut square = false;
                for (id, wire) in g.wires.iter().enumerate() {
                    let Source::Result(k) = wire.source else {
                        continue;
                    };
                    let Relation::Define(eq) = g.factors[k].relation else {
                        panic!("expected a defining occurrence")
                    };
                    let [x, y, z] = eq.ports;
                    addition |= eq.op == Op::Add;
                    square |= eq.op == Op::Mul && x == y;
                    assert_eq!(z, id);
                    assert!(![x, y].contains(&id));
                    assert_eq!(wire.incident.first(), Some(&k));
                    assert_eq!(
                        g.factors
                            .iter()
                            .position(|f| f.relation.ports().contains(&id)),
                        Some(k)
                    );
                }
                assert!(addition);
                if arg != "_" {
                    assert!(square);
                }
                // X*X=X remains a check even if X already has a writer.
                let input = g.boundary[0];
                assert!(g.factors.iter().enumerate().any(|(k, factor)| {
                    matches!(factor.relation, Relation::Define(eq)
                        if eq.op == Op::Mul && eq.ports == [input; 3])
                        && !matches!(g.wires[input].source, Source::Result(j) if j == k)
                }));
                let choices = g.choices();
                // Both named results must agree with X+1. Supplying the
                // right sum alone cannot bypass the pre-bound square.
                for n in 0..=2 {
                    let x = if arg == "_" { n } else { n * n };
                    let values = choices.iter().map(|&id| {
                        let y = if g.boundary[1..].contains(&id) {
                            x + 1
                        } else {
                            n
                        };
                        (id, Word::small(y))
                    });
                    assert_eq!(g.reconstruct(pool, values, 16).is_some(), x * x == x);
                }
            });
        }
    }

    #[test]
    fn linked_masks_pair_only_supported_endpoints() {
        let masks = [0, 1, 1 << 63, 0x55aa_55aa_55aa_55aa, !0x8000_0081, u64::MAX];
        for x in masks {
            for y in masks {
                for shift in 0..64 {
                    for flip in [false, true] {
                        for op in [Op::Add, Op::Sub, Op::Mul] {
                            let mut expected = 0;
                            for a in 0i32..64 {
                                let b = (shift as i32 + if flip { -a } else { a }).rem_euclid(64);
                                if x & (1 << a) != 0 && y & (1 << b) != 0 {
                                    let result = match op {
                                        Op::Add => a + b,
                                        Op::Sub => a - b,
                                        Op::Mul => a * b,
                                    };
                                    expected |= 1u64 << result.rem_euclid(64);
                                }
                            }
                            assert_eq!(op.linked_residues(x, y, flip, shift), expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn narrowing_residue_inputs_only_removes_product_bits() {
        fn exact(x: u64, y: u64) -> u64 {
            let mut z = 0;
            for a in 0..64 {
                for b in 0..64 {
                    if x & (1 << a) != 0 && y & (1 << b) != 0 {
                        z |= 1u64.rotate_left(a * b);
                    }
                }
            }
            z
        }
        let masks = [
            0u64,
            1,
            2,
            1 << 63,
            0xff,
            0x1ff,
            0xaaaa_aaaa_aaaa_aaaa,
            0x1111_1111_1111_1111,
            0x72f8_918a_e9f1_0dd7,
            u64::MAX,
        ];
        for x in masks {
            assert_eq!(Op::Mul.residues(x, 2), x);
            assert_eq!(Op::Mul.residues(2, x), x);
            for y in masks {
                for shift in [0, 1, 9, 32, 63] {
                    let y = y.rotate_left(shift);
                    let actual = Op::Mul.residues(x, y);
                    let wanted = exact(x, y);
                    assert_eq!(wanted & !actual, 0);
                    assert_eq!(actual, Op::Mul.residues(y, x));
                    if x.count_ones() * y.count_ones() <= 64 {
                        assert_eq!(actual, wanted);
                    }
                    for less in [0x9fa3_8005_2baf_c252, 0x5555_5555_5555_5555] {
                        assert_eq!(Op::Mul.residues(x & less, y) & !actual, 0);
                    }
                }
            }
        }
    }

    #[test]
    fn private_choices_survive_same_result_and_reordered_assignment() {
        // Each call may choose 0 or 1 independently; both choices give 0.
        // Equating the outputs alone must preserve all four derivations.
        with_graph(
            "%rule choose : between 0 1 X -> X*0 = Z -> pick Z\n\
            %rule both : pick A -> pick A -> pair A\n\
            %query pair 0",
            |g, p| {
                let inputs = g.choices();
                let [a, b] = inputs[..] else {
                    panic!("each call needs one independent input")
                };
                for x in [zero(), Word::small(1)] {
                    for y in [zero(), Word::small(1)] {
                        let actual = g.reconstruct(p, [(a, x), (b, y)], 16).unwrap();
                        assert!(actual[a] == x && actual[b] == y);
                        assert!(g.boundary.iter().all(|&port| actual[port] == zero()));
                        assert!(g.reconstruct(p, [(b, y), (a, x)], 16).unwrap() == actual);
                        assert!(g.reconstruct(p, [(a, x), (a, y)], 16).is_none());
                    }
                }
                assert!(g
                    .reconstruct(p, [(a, zero()), (b, Word::small(2))], 16)
                    .is_none());
            },
        );
    }

    #[test]
    fn separator_records_roundtrip_through_the_original_choices() {
        // The cut may itself be a computed result. S-I is a reversed
        // add gate in the natural record. Multiple hidden I share one S.
        for (argument, count) in [("_", 10), ("(K*K)", 3)] {
            let source = format!(
                "%rule split : between 0 3 S -> between 0 3 I -> S-I<4 ->
                  I+I<9 -> S*S<10 -> pair S\n\
                %query pair {argument}"
            );
            with_graph(&source, |g, p| {
                let mut rows = Vec::new();
                g.separator(p, 16, 0, &mut 100_000)
                    .unwrap()
                    .enumerate(&[], false, &mut 100_000, |_, row| rows.push(row.to_vec()))
                    .unwrap();
                assert_eq!(rows.len(), count);
                let columns = g.choices();
                let mut keys = std::collections::HashSet::new();
                let mut stored = std::collections::HashSet::new();
                for row in rows {
                    keys.insert(row[g.boundary[0]]);
                    let choices: Vec<_> = columns.iter().rev().map(|&id| (id, row[id])).collect();
                    assert!(g.reconstruct(p, choices.iter().copied(), 16) == Some(row));
                    assert!(stored.insert(choices));
                }
                assert!(keys.len() < stored.len());
            });
        }
    }

    #[test]
    fn a_shared_square_still_checks_its_destination_and_width() {
        with_graph(
            "%rule step : (X*X)+(X*X)=Y -> square X Y\n%query square _ _",
            |g, p| {
                let choices = g.choices();
                let [x, y] = choices[..] else {
                    panic!("input and named result are supplied")
                };
                for i in 0..=255 {
                    let expected = 2 * i * i;
                    let valid = |p: &mut Pool, k| {
                        g.reconstruct(p, [(x, Word::small(i)), (y, Word::small(k))], 16)
                            .is_some()
                    };
                    assert_eq!(valid(p, expected), expected < 65536);
                    assert!(!valid(p, expected ^ 1));
                }
            },
        );
    }
}

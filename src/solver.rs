#[path = "checkpoint.rs"]
mod checkpoint;
#[path = "db.rs"]
mod db;
#[path = "integer_domain.rs"]
mod integer_domain;
#[path = "residues.rs"]
mod residues;
use crate::anf::{arithmetic, signed_arithmetic};
use crate::decoder::Decoder;
use crate::frontend::{Clause, Id, Program, Query, Term};
use crate::lf::{Binder, Kernel};
use crate::number::{one, zero, Pool, Word};
pub use checkpoint::Cache;
use checkpoint::Choice;
use integer_domain::IntegerDomain;
use std::collections::HashMap;

#[derive(Clone, Copy)]
enum Goal {
    Run(Id),
    Equal(Id, Id),
}

#[derive(Clone)]
struct State {
    heap: Vec<Term>,
    goals: Vec<Goal>,
    delayed: Vec<Goal>,
    changed: bool,
    calls: Vec<(usize, Id)>,
    proofs: Vec<Instance>,
    reconstruct: bool,
}

#[derive(Clone)]
struct Instance {
    goal: Id,
    name: String,
    args: Vec<(Id, Binder)>,
}

enum Step {
    Choose(Choice),
    Done,
    Wait,
    Fail,
    Fork(Vec<State>),
    Enumerate(Id, Candidates, Option<(Id, Vec<Id>)>),
    Error(String),
}
enum List {
    Ready(Vec<Id>),
    Open,
    Invalid,
}

// Both the DFS stack and the decoder select by the same ordered index.
// Don't intern a large integer for every offset when only one is visited.
enum Candidates {
    Offsets(Word, Vec<usize>),
    Roots(Vec<Word>),
}
impl Candidates {
    fn len(&self) -> usize {
        match self {
            Self::Offsets(_, xs) => xs.len(),
            Self::Roots(xs) => xs.len(),
        }
    }
    fn value(&self, i: usize, p: &mut Pool) -> Word {
        match self {
            Self::Offsets(base, xs) => {
                let mut n = Word::small(xs[i]);
                p.add(&mut n, *base);
                n
            }
            Self::Roots(xs) => xs[i],
        }
    }
    fn cost(&self) -> usize {
        let words = size_of::<Word>() / size_of::<usize>();
        match self {
            Self::Offsets(_, xs) => words + xs.len(),
            Self::Roots(xs) => words * xs.len(),
        }
    }
}

fn scalar_op(s: &str) -> &str {
    match s {
        "$between" => "between",
        "lt" | "int_lt" => "<",
        "ne" | "int_ne" => "!=",
        _ => s,
    }
}

fn op(p: &mut Pool, name: &str, mut a: Word, b: Word) -> Option<Word> {
    match name {
        "+" => p.add(&mut a, b),
        "-" => p.sub(&mut a, b),
        "*" => p.mul(&mut a, b),
        "/" => a = p.divide(a, b)?.0,
        "%" => a = p.divide(a, b)?.1,
        "=" => {
            p.sub(&mut a, b);
            let t = a;
            p.mul(&mut a, t);
        }
        "**" => {
            let mut n = b.index_value()?;
            if n > 1_000_000 {
                return None;
            }
            let mut v = one();
            while n > 0 {
                if n & 1 == 1 {
                    p.mul(&mut v, a);
                }
                n >>= 1;
                if n > 0 {
                    let t = a;
                    p.mul(&mut a, t);
                }
            }
            a = v;
        }
        _ => return None,
    }
    Some(a)
}

impl State {
    fn push(&mut self, t: Term) -> Id {
        let i = self.heap.len();
        self.heap.push(t);
        i
    }
    fn get(&self, mut i: Id) -> Id {
        while let Term::Link(j) = self.heap[i] {
            i = j;
        }
        i
    }
    fn free(&self, i: Id) -> bool {
        matches!(self.heap[self.get(i)], Term::Free)
    }
    fn occurs(&self, x: Id, i: Id) -> bool {
        let mut stack = vec![i];
        while let Some(j) = stack.pop() {
            let k = self.get(j);
            if k == x {
                return true;
            }
            match &self.heap[k] {
                Term::Cons(h, t) => {
                    stack.push(*h);
                    stack.push(*t);
                }
                Term::Call(_, args) => stack.extend_from_slice(args),
                Term::Apply(f, args) => {
                    stack.push(*f);
                    stack.extend_from_slice(args);
                }
                _ => (),
            }
        }
        false
    }
    fn num(&self, i: Id, p: &mut Pool) -> Option<Word> {
        match &self.heap[self.get(i)] {
            Term::Num(n) => Some(*n),
            Term::Call(f, a) if f == "reify" && a.len() == 1 => self.num(a[0], p),
            Term::Call(f, a) if a.len() == 2 => {
                let f = arithmetic(f, a.len())?;
                let x = self.num(a[0], p);
                let y = self.num(a[1], p);
                if f == "*"
                    && ((x == Some(zero()) && self.free(a[1]))
                        || (y == Some(zero()) && self.free(a[0])))
                {
                    return Some(zero());
                }
                op(p, f, x?, y?)
            }
            _ => None,
        }
    }
    fn index(&self, i: Id, p: &mut Pool) -> Option<usize> {
        self.num(i, p)?.index_value()
    }
    fn list(&self, i: Id) -> List {
        let mut v = Vec::new();
        let mut j = i;
        loop {
            match self.heap[self.get(j)] {
                Term::Free => return List::Open,
                Term::Nil => return List::Ready(v),
                Term::Cons(h, t) => {
                    v.push(h);
                    j = t;
                }
                _ => return List::Invalid,
            }
        }
    }
    fn cons(&mut self, mut v: Vec<Id>) -> Id {
        let mut t = self.push(Term::Nil);
        while let Some(h) = v.pop() {
            t = self.push(Term::Cons(h, t));
        }
        t
    }
    fn assign(&mut self, id: Id, w: Word) {
        let i = self.push(Term::Num(w));
        self.goals.push(Goal::Equal(id, i));
    }
    fn assign_choice(&mut self, id: Id, value: Word, lookup: Option<&(Id, Vec<Id>)>) {
        self.assign(id, value);
        if let Some((cell, xs)) = lookup {
            // Only nth generates a lookup, with indices in 1..=xs.len().
            let index = value.index_value().unwrap();
            self.goals.push(Goal::Equal(*cell, xs[index - 1]));
        }
    }
    fn bind(&mut self, x: Id, t: Id) -> Step {
        if self.occurs(x, t) {
            return Step::Fail;
        }
        self.heap[x] = Term::Link(t);
        self.changed = true;
        Step::Done
    }
    fn equal(&mut self, i: Id, j: Id, p: &mut Pool) -> Step {
        let a = self.get(i);
        let b = self.get(j);
        if a == b {
            return Step::Done;
        }
        let left = self.num(a, p);
        let right = self.num(b, p);
        for (id, n) in [(a, left), (b, right)] {
            if n.is_none() {
                if let Term::Call(f, args) = &self.heap[id] {
                    if (f == "/" || f == "%")
                        && args.len() == 2
                        && self.num(args[1], p).map(|v| v.same(zero())) == Some(true)
                    {
                        return Step::Fail;
                    }
                }
            }
        }
        if let (Some(x), Some(y)) = (left, right) {
            return if x.same(y) { Step::Done } else { Step::Fail };
        }
        if self.free(a) || self.free(b) {
            let (v, t, w) = if self.free(a) {
                (a, b, right)
            } else {
                (b, a, left)
            };
            if let Some(n) = w {
                self.heap[v] = Term::Num(n);
                self.changed = true;
                return Step::Done;
            }
            if let Term::Call(f, args) = &self.heap[t] {
                if arithmetic(f, args.len()).is_some() {
                    return Step::Wait;
                }
            }
            return self.bind(v, t);
        }
        if let Some(n) = left {
            return self.invert(b, n, p);
        }
        if let Some(n) = right {
            return self.invert(a, n, p);
        }
        match (&self.heap[a], &self.heap[b]) {
            (Term::Nil, Term::Nil) => Step::Done,
            (Term::Cons(x, xs), Term::Cons(y, ys)) => {
                self.goals.push(Goal::Equal(*xs, *ys));
                self.goals.push(Goal::Equal(*x, *y));
                Step::Done
            }
            (Term::Call(f, xs), Term::Call(g, ys)) => {
                if arithmetic(f, xs.len()).is_some() || arithmetic(g, ys.len()).is_some() {
                    return Step::Wait;
                }
                if f != g || xs.len() != ys.len() {
                    return Step::Fail;
                }
                for k in 0..xs.len() {
                    self.goals.push(Goal::Equal(xs[k], ys[k]));
                }
                Step::Done
            }
            _ => Step::Fail,
        }
    }
    fn invert(&mut self, id: Id, target: Word, p: &mut Pool) -> Step {
        let Term::Call(f, a) = &self.heap[id] else {
            return Step::Fail;
        };
        let Some(f) = arithmetic(f, a.len()) else {
            return Step::Fail;
        };
        if a.len() != 2 {
            return Step::Wait;
        }
        if self.get(a[0]) == self.get(a[1]) && self.free(a[0]) {
            let x = a[0];
            if f == "+" {
                let (q, r) = p.divide(target, Word::small(2)).unwrap();
                if !r.same(zero()) {
                    return Step::Fail;
                }
                self.assign(x, q);
                return Step::Done;
            } else if f == "-" {
                return if target.same(zero()) {
                    Step::Done
                } else {
                    Step::Fail
                };
            }
        }
        let l = self.num(a[0], p);
        let r = self.num(a[1], p);
        let (unknown, known, first) = match (l, r) {
            (None, Some(n)) => (a[0], n, true),
            (Some(n), None) => (a[1], n, false),
            (Some(_), Some(_)) => return Step::Fail,
            _ => return Step::Wait,
        };
        let mut value = target;
        match f {
            "+" => p.sub(&mut value, known),
            "-" if first => p.add(&mut value, known),
            "-" => {
                value = known;
                p.sub(&mut value, target);
            }
            "*" if known.same(zero()) => {
                return if target.same(zero()) {
                    Step::Done
                } else {
                    Step::Fail
                }
            }
            "*" => {
                let (q, m) = p.divide(value, known).unwrap();
                if !m.same(zero()) {
                    return Step::Fail;
                }
                value = q;
            }
            _ => return Step::Wait,
        }
        self.assign(unknown, value);
        Step::Done
    }
    fn shape(&mut self, dims: &[usize]) -> Id {
        if dims.is_empty() {
            return self.push(Term::Free);
        }
        let mut v = Vec::new();
        for _ in 0..dims[0] {
            v.push(self.shape(&dims[1..]));
        }
        self.cons(v)
    }
    fn transpose(&mut self, a: &[Id], block: usize) -> Step {
        let mut rows = Vec::new();
        let mut n = 0;
        let List::Ready(xs) = self.list(a[0]) else {
            return Step::Wait;
        };
        for x in xs {
            let List::Ready(row) = self.list(x) else {
                return Step::Wait;
            };
            if !rows.is_empty() && row.len() != n {
                return Step::Fail;
            }
            n = row.len();
            rows.push(row);
        }
        let mut groups = Vec::new();
        if block == 0 {
            for col in 0..n {
                let mut v = Vec::new();
                for row in &rows {
                    v.push(row[col]);
                }
                groups.push(self.cons(v));
            }
        } else {
            if block.checked_mul(block) != Some(n) || n != rows.len() {
                return Step::Fail;
            }
            for g in 0..n {
                let mut v = Vec::new();
                for k in 0..n {
                    v.push(rows[g / block * block + k / block][g % block * block + k % block]);
                }
                groups.push(self.cons(v));
            }
        }
        let out = self.cons(groups);
        self.goals.push(Goal::Equal(a[1], out));
        Step::Done
    }
    fn aggregate(&mut self, args: &[Id], permutation: bool, p: &mut Pool) -> Step {
        let idx = if permutation { 1 } else { 0 };
        let cells = match self.list(args[idx]) {
            List::Invalid => return Step::Fail,
            List::Open => return Step::Wait,
            List::Ready(xs) => xs,
        };
        if permutation {
            let n = Word::small(cells.len());
            if let Some(size) = self.num(args[0], p) {
                if !size.same(n) {
                    return Step::Fail;
                }
            } else {
                self.assign(args[0], n);
                return Step::Wait;
            }
        }
        self.cells(&cells, permutation, p)
    }
    fn cells(&self, cells: &[Id], permutation: bool, p: &mut Pool) -> Step {
        let mut seen = Vec::new();
        let mut vars = Vec::new();
        for &x in cells {
            let id = self.get(x);
            if let Some(n) = self.num(id, p) {
                if permutation
                    && (p.negative(n) || n.same(zero()) || p.less(Word::small(cells.len()), n))
                {
                    return Step::Fail;
                }
                for &v in &seen {
                    if n.same(v) {
                        return Step::Fail;
                    }
                }
                seen.push(n);
            } else if self.free(id) {
                if vars.contains(&id) {
                    return Step::Fail;
                }
                vars.push(id);
            } else {
                return Step::Wait;
            }
        }
        if vars.is_empty() {
            Step::Done
        } else {
            Step::Wait
        }
    }

    fn primitive(&mut self, f: &str, a: &[Id], p: &mut Pool) -> Option<Step> {
        let f = scalar_op(f);
        let ok = |holds: bool| if holds { Step::Done } else { Step::Fail };
        match (f, a.len()) {
            ("=", 2) => Some(self.equal(a[0], a[1], p)),
            ("natural" | "$integer", 1) => Some(match self.num(a[0], p) {
                Some(x) => ok(f == "$integer" || !p.negative(x)),
                None if matches!(self.heap[self.get(a[0])], Term::Nil | Term::Cons(_, _)) => {
                    Step::Fail
                }
                None => Step::Wait,
            }),
            ("label", 1) => Some(if self.num(a[0], p).is_some() {
                Step::Done
            } else {
                Step::Wait
            }),
            ("<" | "<=" | ">" | ">=" | "!=" | "neq", 2) => {
                if self.get(a[0]) == self.get(a[1]) {
                    return Some(ok(f == "<=" || f == ">="));
                }
                let (Some(x), Some(y)) = (self.num(a[0], p), self.num(a[1], p)) else {
                    return Some(Step::Wait);
                };
                Some(ok(match f {
                    "<" => p.less(x, y),
                    ">" => p.less(y, x),
                    "<=" => !p.less(y, x),
                    ">=" => !p.less(x, y),
                    _ => !x.same(y),
                }))
            }
            ("between", 3) => {
                let (Some(l), Some(h), Some(x)) =
                    (self.num(a[0], p), self.num(a[1], p), self.num(a[2], p))
                else {
                    return Some(Step::Wait);
                };
                Some(ok(!p.less(x, l) && !p.less(h, x)))
            }
            ("mod", 3) => {
                let (Some(x), Some(m)) = (self.num(a[0], p), self.num(a[1], p)) else {
                    return Some(Step::Wait);
                };
                if p.negative(x) || p.negative(m) || m.same(zero()) {
                    return Some(Step::Fail);
                }
                let (_, r) = p.divide(x, m).unwrap();
                self.assign(a[2], r);
                Some(Step::Done)
            }
            ("all_distinct", 1) => Some(self.aggregate(a, false, p)),
            ("permutation", 2) => Some(self.aggregate(a, true, p)),
            ("column", 2) => Some(self.transpose(a, 0)),
            ("boxes", 3) => {
                let Some(b) = self.index(a[0], p) else {
                    return Some(Step::Wait);
                };
                if b == 0 {
                    return Some(Step::Fail);
                }
                Some(self.transpose(&a[1..], b))
            }
            ("length", 2) => match self.list(a[0]) {
                List::Ready(xs) => {
                    self.assign(a[1], Word::small(xs.len()));
                    Some(Step::Done)
                }
                List::Invalid => Some(Step::Fail),
                List::Open => {
                    let Some(n) = self.index(a[1], p) else {
                        return Some(Step::Wait);
                    };
                    if n > 100_000 {
                        return Some(Step::Error("length limit".to_string()));
                    }
                    let xs = self.shape(&[n]);
                    Some(self.equal(a[0], xs, p))
                }
            },
            ("array", 2) => {
                let List::Ready(xs) = self.list(a[0]) else {
                    return Some(Step::Wait);
                };
                let mut dims = Vec::new();
                let mut total = 1usize;
                let mut power = 1usize;
                // A declared shape can be inferred from a supplied rectangular
                // value. The generated skeleton still checks every row.
                let mut sample = Some(a[1]);
                for x in xs {
                    let mut width = None;
                    if let Some(parent) = sample {
                        match self.list(parent) {
                            List::Ready(row) => {
                                width = Some(row.len());
                                sample = row.first().copied();
                            }
                            List::Invalid => return Some(Step::Fail),
                            List::Open => sample = None,
                        }
                    }
                    let n = if let Some(word) = self.num(x, p) {
                        let Some(k) = word.index_value() else {
                            return Some(Step::Fail);
                        };
                        k
                    } else if let Some(k) = width {
                        self.assign(x, Word::small(k));
                        k
                    } else {
                        return Some(Step::Wait);
                    };
                    if dims.len() >= 64 || n > 100_000 || n > 0 && power > 100_000 / n {
                        return Some(Step::Error("array size limit".to_string()));
                    }
                    power *= n;
                    total += power;
                    if total > 100_001 {
                        return Some(Step::Error("array size limit".to_string()));
                    }
                    dims.push(n);
                }
                let start = self.heap.len();
                let value = self.shape(&dims);
                let end = self.heap.len();
                for i in start..end {
                    if self.free(i) {
                        let test = self.push(Term::Call("natural".to_string(), vec![i]));
                        self.goals.push(Goal::Run(test));
                    }
                }
                self.goals.push(Goal::Equal(value, a[1]));
                Some(Step::Done)
            }
            ("nth", 3) => {
                let xs = match self.list(a[1]) {
                    List::Ready(v) => v,
                    List::Open => return Some(Step::Wait),
                    List::Invalid => return Some(Step::Fail),
                };
                if let Some(i) = self.num(a[0], p) {
                    let Some(n) = i.index_value() else {
                        return Some(Step::Fail);
                    };
                    if n == 0 || n > xs.len() {
                        return Some(Step::Fail);
                    }
                    return Some(self.equal(a[2], xs[n - 1], p));
                }
                let indices = Candidates::Offsets(zero(), (1..=xs.len()).collect());
                Some(Step::Enumerate(a[0], indices, Some((a[2], xs))))
            }
            _ => None,
        }
    }
    fn call(&mut self, id: Id, program: &Program, p: &mut Pool, decoded: bool) -> Step {
        let (name, args) = match self.heap[self.get(id)].clone() {
            Term::Define(v, expr) => return self.equal(v, expr, p),
            Term::Call(f, a) => (f, a),
            Term::Apply(var, suffix) => match self.heap[self.get(var)].clone() {
                Term::Call(f, mut prefix) => {
                    prefix.extend(suffix);
                    // Suspended callback constraints must be visible to propagation.
                    self.heap[id] = Term::Call(f.clone(), prefix.clone());
                    (f, prefix)
                }
                Term::Free => return Step::Wait,
                _ => return Step::Fail,
            },
            _ => return Step::Error("expected a relation or an equation".to_string()),
        };
        if name == "$values" {
            for &v in &args {
                if let Some(n) = self.num(v, p) {
                    if p.negative(n) {
                        return Step::Fail;
                    }
                } else {
                    return Step::Wait;
                }
            }
            return Step::Done;
        }
        if program.fused(&name, args.len()) {
            return self.cells(&args, true, p);
        }
        if !program.shadowed.contains(&name) {
            if let Some(out) = self.primitive(&name, &args, p) {
                return out;
            }
        }
        if args.len() == 2 {
            if let Some(index) = self.index(args[0], p) {
                if let Some((v, line)) = crate::recurrence::accelerated(program, &name, index, p) {
                    self.calls.push((line, id));
                    self.assign(args[1], v);
                    return Step::Done;
                }
            }
        }
        let mut found = false;
        let mut alternatives = Vec::new();
        for (rule, clause) in program.clauses.iter().enumerate() {
            if clause.name != name || args.len() != clause.head.len() {
                continue;
            }
            found = true;
            // Index closed head arguments before allocating the local frame.
            let mut fits = true;
            for (j, &h) in clause.head.iter().enumerate() {
                let v = self.get(args[j]);
                match (&clause.nodes[h], &self.heap[v]) {
                    (Term::Num(x), Term::Num(y)) if !x.same(*y) => fits = false,
                    (Term::Cons(_, _), Term::Nil)
                    | (Term::Nil, Term::Cons(_, _))
                    | (Term::Num(_), Term::Nil | Term::Cons(_, _))
                    | (Term::Nil | Term::Cons(_, _), Term::Num(_)) => fits = false,
                    _ => (),
                }
            }
            if fits {
                alternatives.push(rule);
            }
        }
        if !found {
            return Step::Error(format!("undefined relation {}/{}", name, args.len()));
        }
        if alternatives.is_empty() {
            return Step::Fail;
        }
        if alternatives.len() == 1 {
            self.enter(&program.clauses[alternatives[0]], &args, id);
            return Step::Done;
        }
        if decoded {
            return Step::Choose(Choice::Clause {
                goal: id,
                args,
                rules: alternatives,
            });
        }
        let mut forks = Vec::new();
        for clause in alternatives {
            let mut s = self.clone();
            s.enter(&program.clauses[clause], &args, id);
            forks.push(s);
        }
        Step::Fork(forks)
    }
    fn enter(&mut self, c: &Clause, args: &[Id], id: Id) {
        let off = self.heap.len();
        self.calls.push((c.line, id));
        if self.reconstruct {
            if let Some(name) = &c.constructor {
                self.proofs.push(Instance {
                    goal: id,
                    name: name.clone(),
                    args: c.spine.iter().map(|&(x, proof)| (x + off, proof)).collect(),
                });
            }
        }
        for t in &c.nodes {
            self.heap.push(t.shift(off));
        }
        for &g in c.body.iter().rev() {
            self.goals.push(Goal::Run(g + off));
        }
        for j in (0..args.len()).rev() {
            self.goals.push(Goal::Equal(c.head[j] + off, args[j]));
        }
    }

    // Only identifier-headed applications and numeric literals cross
    // this boundary. A solution can never supply an LF declaration.
    fn lf_term(&self, id: Id, p: &mut Pool, depth: usize) -> Result<String, String> {
        if depth > 128 {
            return Err("certificate too deep".to_string());
        }
        if let Some(n) = self.num(id, p) {
            return Ok(p.show(n));
        }
        if self.reconstruct && matches!(self.heap[self.get(id)], Term::Nil | Term::Cons(_, _)) {
            let List::Ready(items) = self.list(id) else {
                return Err("certificate expects a closed list".to_string());
            };
            let mut parts = Vec::new();
            for item in items {
                parts.push(self.lf_term(item, p, depth + 1)?);
            }
            return Ok(format!("[{}]", parts.join(", ")));
        }
        let Term::Call(f, args) = &self.heap[self.get(id)] else {
            return Err("certificate expects a ground LF application".to_string());
        };
        if !f.split("::").all(|x| {
            !x.is_empty()
                && x.bytes()
                    .all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == 39)
        }) {
            return Err("invalid LF constructor".to_string());
        }
        if args.is_empty() {
            return Ok(f.clone());
        }
        if f == "offer" && args.len() == 2 {
            let left = self.lf_term(args[0], p, depth + 1)?;
            let right = self.lf_term(args[1], p, depth + 1)?;
            return Ok(format!("<{}, {}>", left, right));
        }
        let mut out = format!("({}", f);
        for &arg in args {
            out.push(' ');
            out.push_str(&self.lf_term(arg, p, depth + 1)?);
        }
        out.push(')');
        Ok(out)
    }
    fn evidence(
        &self,
        id: Id,
        p: &mut Pool,
        depth: usize,
        prog: &Program,
    ) -> Result<String, String> {
        if depth > 128 {
            return Err("derivation too deep".to_string());
        }
        if let Term::Call(name, args) = &self.heap[id] {
            if prog.fused(name, args.len())
                || matches!(name.as_str(), "lt" | "ne" | "int_lt" | "int_ne")
            {
                return Ok("decide".to_string());
            }
        }
        let instance = self
            .proofs
            .iter()
            .find(|u| u.goal == id)
            .ok_or("proof requires a typed LF constructor for every premise".to_string())?;
        if instance.args.is_empty() {
            return Ok(instance.name.clone());
        }
        let mut s = format!("({}", instance.name);
        for &(arg, binder) in &instance.args {
            let a = if binder == Binder::Arrow {
                self.evidence(arg, p, depth + 1, prog)?
            } else {
                self.lf_term(arg, p, depth + 1)?
            };
            s.push(' ');
            if binder == Binder::Implicit {
                s.push('{');
            }
            s.push_str(&a);
            if binder == Binder::Implicit {
                s.push('}');
            }
        }
        s.push(')');
        Ok(s)
    }
    fn certificate(&self, root: Id, p: &mut Pool) -> Result<String, String> {
        let Term::Call(_, args) = &self.heap[self.get(root)] else {
            return Err("certificate requires a query call".to_string());
        };
        if args.len() < 2 {
            return Err("expected final goal and evidence arguments".to_string());
        }
        let goal = self.lf_term(args[args.len() - 2], p, 0)?;
        let proof = self.lf_term(args[args.len() - 1], p, 0)?;
        Ok(format!("%check {} : {}.\n", proof, goal))
    }
    fn answer(&self, query: &Query, p: &mut Pool) -> Option<String> {
        // Nested equality reifies to the squared difference. At the
        // query root it is a constraint, so report the solution.
        if let Term::Call(op, args) = &query.nodes[query.root] {
            if op == "=" && args.len() == 2 {
                let left = self.render(args[0], p, 0)?;
                let right = self.render(args[1], p, 0)?;
                if query.bindings.is_empty() {
                    return Some(format!("{} = {}", left, right));
                }
                let mut parts = Vec::new();
                for (name, id) in &query.bindings {
                    parts.push(format!("{} = {}", name, self.render(*id, p, 0)?));
                }
                return Some(parts.join(", "));
            }
        }
        self.render(query.root, p, 0)
    }
    fn render(&self, id: Id, p: &mut Pool, depth: usize) -> Option<String> {
        if depth > 128 {
            return None;
        }
        if let Some(w) = self.num(id, p) {
            return Some(p.show(w));
        }
        match &self.heap[self.get(id)] {
            Term::Nil | Term::Cons(_, _) => {
                let List::Ready(xs) = self.list(id) else {
                    return None;
                };
                let mut out = String::from("[");
                for (i, v) in xs.into_iter().enumerate() {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&self.render(v, p, depth + 1)?);
                }
                out.push(']');
                Some(out)
            }
            Term::Call(f, args) if arithmetic(f, args.len()).is_none() => {
                let mut s = f.clone();
                for &j in args {
                    let a = self.render(j, p, depth + 1)?;
                    s.push(' ');
                    if matches!(&self.heap[self.get(j)],Term::Call(_,xs) if !xs.is_empty())
                        || a.starts_with('-')
                    {
                        s.push('(');
                        s.push_str(&a);
                        s.push(')');
                    } else {
                        s.push_str(&a);
                    }
                }
                Some(s)
            }
            _ => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Domain {
    // A computed value may be negative. An upper bound alone does
    // not give it a finite natural domain.
    low: Option<usize>,
    high: usize,
    excluded: Vec<usize>,
}
impl Domain {
    fn lower(&mut self, n: usize) {
        self.low = Some(self.low.unwrap_or(0).max(n));
    }
    fn allows(&self, n: usize) -> bool {
        self.low.unwrap_or(0) <= n && n <= self.high && !self.excluded.contains(&n)
    }
}

impl State {
    // A discarded numeric result (for instance 0 * (u + 1)) must not
    // turn a closed answer into "unresolved". A list of total definitions
    // can always be satisfied if each output is fresh even after aliasing.
    // Render still requires the query itself to be ground.
    fn only_unused_definitions(&self) -> bool {
        let mut seen = vec![false; self.heap.len()];
        for job in &self.delayed {
            let Goal::Run(i) = *job else {
                return false;
            };
            let Term::Define(output, rhs) = self.heap[i] else {
                return false;
            };
            let Term::Call(op, args) = &self.heap[rhs] else {
                return false;
            };
            if args.len() != 2 || !matches!(arithmetic(op, args.len()), Some("+" | "-" | "*" | "="))
            {
                return false;
            }
            for &a in args {
                let id = self.get(a);
                if !matches!(self.heap[id], Term::Free | Term::Num(_)) {
                    return false;
                }
                seen[id] = true;
            }
            let id = self.get(output);
            if !self.free(id) || seen[id] {
                return false;
            }
            seen[id] = true;
        }
        true
    }

    // Collect finite domains after deterministic goals reach a fixed point.
    // A permutation is a complete all-different group over 1..n.
    fn choose(
        &mut self,
        p: &mut Pool,
        prog: &Program,
        decoded: bool,
        mut db: Option<&mut db::Db>,
    ) -> Step {
        let mut bounds = vec![
            Domain {
                low: Some(0),
                high: usize::MAX,
                excluded: Vec::new()
            };
            self.heap.len()
        ];
        // Give finite input domains priority over inverting a square.
        // Otherwise taking only the principal root of (x-5)^2 loses x=2.
        let mut square = None;
        let mut check_residues = false;
        // Discover the sort before collecting bounds. A signed value has no
        // implicit lower endpoint, even when an upper bound appears first.
        // Use the same representative throughout, including aliased inputs.
        let mut integers = HashMap::<Id, IntegerDomain>::new();
        for job in &self.delayed {
            let Goal::Run(i) = *job else {
                continue;
            };
            if let Term::Call(name, args) = &self.heap[self.get(i)] {
                if matches!(name.as_str(), "$integer" | "int_lt" | "int_ne") {
                    for &x in args {
                        if self.free(x) {
                            integers.entry(self.get(x)).or_default();
                        }
                    }
                }
                continue;
            }
            let Term::Define(v, expr) = self.heap[i] else {
                continue;
            };
            bounds[self.get(v)].low = None;
            let Term::Call(f, a) = &self.heap[expr] else {
                continue;
            };
            check_residues |= !decoded && matches!(f.as_str(), "+" | "*");
            let op = arithmetic(f, a.len());
            if signed_arithmetic(f, a.len()).is_some() {
                for &x in a.iter().chain(std::iter::once(&v)) {
                    if self.free(x) {
                        integers.entry(self.get(x)).or_default();
                    }
                }
            }
            if a.len() == 2
                && self.free(a[0])
                && ((op == Some("*") && self.get(a[0]) == self.get(a[1]))
                    || (f == "**" && self.index(a[1], p) == Some(2)))
            {
                if let Some(target) = self.num(v, p) {
                    square = Some((self.get(a[0]), target));
                }
            }
        }
        for &id in integers.keys() {
            bounds[id].low = None;
        }
        let mut groups = Vec::new();
        let mut intervals = Vec::new();
        for job in &self.delayed {
            let Goal::Run(i) = *job else {
                continue;
            };
            let Term::Call(name, a) = &self.heap[self.get(i)] else {
                continue;
            };
            let name = if prog.fused(name, a.len()) {
                "$cells"
            } else {
                scalar_op(name)
            };
            match name {
                "natural" => bounds[self.get(a[0])].lower(0),
                "between" => {
                    let (Some(l), Some(h)) = (self.num(a[0], p), self.num(a[1], p)) else {
                        continue;
                    };
                    let id = self.get(a[2]);
                    if let Some(integer) = integers.get_mut(&id) {
                        integer.lower(p, l);
                        integer.upper(p, h);
                        continue;
                    }
                    let (Some(l), Some(h)) = (l.index_value(), h.index_value()) else {
                        continue;
                    };
                    let d = &mut bounds[id];
                    d.lower(l);
                    d.high = d.high.min(h);
                    if check_residues && self.free(id) {
                        intervals.push(id);
                    }
                }
                ">" | "<" | ">=" | "<=" | "!=" | "neq" => {
                    let (v, n, rev) = if self.free(a[0]) {
                        (a[0], a[1], false)
                    } else {
                        (a[1], a[0], true)
                    };
                    let Some(endpoint) = self.num(n, p) else {
                        continue;
                    };
                    if let Some(integer) = integers.get_mut(&self.get(v)) {
                        integer.compare(p, name, rev, endpoint);
                        continue;
                    }
                    let Some(b) = endpoint.index_value() else {
                        continue;
                    };
                    let d = &mut bounds[self.get(v)];
                    let strict = name == "<" || name == ">";
                    if name == "!=" || name == "neq" {
                        d.excluded.push(b);
                    } else if (name == "<" || name == "<=") != rev {
                        if strict && b == 0 {
                            if d.low.is_some() {
                                return Step::Fail;
                            }
                            continue;
                        }
                        d.high = d.high.min(b - if strict { 1 } else { 0 });
                    } else {
                        d.lower(b.saturating_add(if strict { 1 } else { 0 }));
                    }
                }
                "all_distinct" | "permutation" | "$cells" => {
                    let perm = name != "all_distinct";
                    let xs = if name == "$cells" {
                        a.clone()
                    } else {
                        let List::Ready(xs) = self.list(a[if perm { 1 } else { 0 }]) else {
                            continue;
                        };
                        xs
                    };
                    let mut free = Vec::new();
                    let mut used = Vec::new();
                    for &id in &xs {
                        if self.free(id) {
                            free.push(self.get(id));
                        } else if let Some(v) = self.index(id, p) {
                            used.push(v);
                        }
                    }
                    for &id in &free {
                        let d = &mut bounds[id];
                        if perm {
                            d.lower(1);
                            d.high = d.high.min(xs.len());
                        }
                        d.excluded.extend_from_slice(&used);
                    }
                    if perm && used.len() + free.len() == xs.len() {
                        groups.push((i, free, used, xs.len()));
                    }
                }
                _ => (),
            }
        }
        for (&id, d) in &mut integers {
            d.intersect(p, &bounds[id]);
            if d.empty(p) {
                return Step::Fail;
            }
        }
        if let Some((id, target)) = square {
            if let Some(d) = integers.get(&id) {
                let Some(root) = p.square_root(target) else {
                    return Step::Fail;
                };
                let mut negative = zero();
                p.sub(&mut negative, root);
                let mut roots = Vec::new();
                if negative != root && d.allows(p, negative) {
                    roots.push(negative);
                }
                if d.allows(p, root) {
                    roots.push(root);
                }
                return Step::Enumerate(id, Candidates::Roots(roots), None);
            }
        }
        // Hidden singles are forced by the coverage half of permutation.
        if let Some(db) = db.as_deref_mut() {
            db.advance();
        }
        for (goal, free, used, n) in &groups {
            if let Some(db) = db.as_deref_mut().filter(|_| (1..=64).contains(n)) {
                match db.support(*goal, free, used, *n, &bounds) {
                    db::Support::Stable => continue,
                    db::Support::Missing => return Step::Fail,
                    db::Support::Forced(id, v) => {
                        self.assign(id, Word::small(v));
                        return Step::Done;
                    }
                }
            }
            for v in 1..=*n {
                if used.contains(&v) {
                    continue;
                }
                let mut possible = 0;
                let mut at = 0;
                for &id in free {
                    if bounds[id].allows(v) {
                        at = id;
                        possible += 1;
                    }
                }
                if possible == 0 {
                    return Step::Fail;
                }
                if possible == 1 {
                    self.assign(at, Word::small(v));
                    return Step::Done;
                }
            }
        }
        let mut best = usize::MAX;
        let mut candidates = Vec::new();
        let mut base = zero();
        for (i, d) in bounds.iter().enumerate() {
            if !matches!(self.heap[i], Term::Free) {
                continue;
            }
            let translated;
            let (origin, d) = if let Some(integer) = integers.get(&i) {
                let Some((origin, offsets)) = integer.offsets(p) else {
                    continue;
                };
                translated = offsets;
                (origin, &translated)
            } else {
                (zero(), d)
            };
            let Some(low) = d.low else {
                continue;
            };
            if low > d.high {
                return Step::Fail;
            }
            if d.high == usize::MAX || d.high - low > 100_000 {
                continue;
            }
            let mut values = Vec::new();
            for v in low..=d.high {
                if d.allows(v) {
                    values.push(v);
                }
                if best != usize::MAX && values.len() >= candidates.len() {
                    break;
                }
            }
            if values.is_empty() {
                return Step::Fail;
            }
            if values.len() == 1 {
                let mut value = Word::small(values[0]);
                p.add(&mut value, origin);
                self.assign(i, value);
                return Step::Done;
            }
            if best == usize::MAX || values.len() < candidates.len() {
                best = i;
                candidates = values;
                base = origin;
            }
        }
        if let Some((id, target)) = square {
            if best == usize::MAX || bounds[self.get(id)].low.is_some() {
                let Some(root) = p.square_root(target) else {
                    return Step::Fail;
                };
                self.assign(id, root);
                return Step::Done;
            }
        }
        if best == usize::MAX {
            if self.only_unused_definitions() {
                self.delayed.clear();
                return Step::Done;
            }
            return Step::Wait;
        }
        // Only plain DFS may skip a subtree. Even a dead branch has a bit
        // address during decoding, including cold runs without a database.
        if !intervals.is_empty() && !self.residue_support(&bounds, &intervals) {
            return Step::Fail;
        }
        Step::Enumerate(best, Candidates::Offsets(base, candidates), None)
    }
}

pub enum Output<'a> {
    Search,
    Checked(&'a mut Kernel),
    Proof,
    Certify,
}

pub fn solve(
    prog: &Program,
    query: &Query,
    p: &mut Pool,
    witness: bool,
    output: Output<'_>,
    budget: &mut usize,
) -> Result<String, String> {
    drive(prog, query, p, witness, output, None, budget)
}

pub fn probe(
    prog: &Program,
    query: &Query,
    p: &mut Pool,
    d: &mut Decoder,
    cache: &mut Cache,
    budget: &mut usize,
    output: Output<'_>,
) -> Result<String, String> {
    drive(prog, query, p, false, output, Some((d, cache)), budget)
}
fn drive(
    prog: &Program,
    query: &Query,
    p: &mut Pool,
    witness: bool,
    mut output: Output<'_>,
    mut decoder: Option<(&mut Decoder, &mut Cache)>,
    budget: &mut usize,
) -> Result<String, String> {
    let certify = matches!(output, Output::Certify | Output::Proof);
    let reconstruct = matches!(output, Output::Checked(_) | Output::Proof);
    let resume = if let Some((d, cache)) = &mut decoder {
        let start = cache.start(prog, p, d);
        if d.pending != 0 {
            return Ok(String::new());
        }
        start
    } else {
        None
    };
    let initial = resume.unwrap_or_else(|| {
        let (heap, setup) = query.instantiate();
        let mut goals = vec![Goal::Run(query.root)];
        goals.extend(setup.into_iter().rev().map(Goal::Run));
        State {
            heap,
            goals,
            delayed: Vec::new(),
            changed: false,
            calls: Vec::new(),
            proofs: Vec::new(),
            reconstruct,
        }
    });
    // A suspended domain owns one snapshot. Branches are instantiated
    // on demand, so between(1,100000,x) doesn't copy the heap 100000 times.
    let mut stack = vec![(
        initial,
        None::<(Id, Candidates, usize, Option<(Id, Vec<Id>)>)>,
    )];
    let mut out = String::new();
    let mut unresolved = false;
    while let Some((mut s, choice)) = stack.pop() {
        if let Some((id, values, i, lookup)) = choice {
            let next = (i + 1 < values.len()).then(|| s.clone());
            s.assign_choice(id, values.value(i, p), lookup.as_ref());
            if let Some(next) = next {
                stack.push((next, Some((id, values, i + 1, lookup))));
            }
        }
        loop {
            if *budget == 0 || s.heap.len() > 2_000_000 || stack.len() > 10_000 {
                if certify && decoder.is_none() {
                    return Err("certificate search budget exhausted".to_string());
                }
                out.push_str("budget_exhausted\n");
                return Ok(out);
            }
            *budget -= 1;
            let job = s.goals.pop();
            let step = match job {
                Some(Goal::Run(id)) => s.call(id, prog, p, decoder.is_some()),
                Some(Goal::Equal(a, b)) => s.equal(a, b, p),
                None if !s.delayed.is_empty() => {
                    if s.changed {
                        s.changed = false;
                        while let Some(g) = s.delayed.pop() {
                            s.goals.push(g);
                        }
                        continue;
                    }
                    s.choose(
                        p,
                        prog,
                        decoder.is_some(),
                        decoder.as_mut().and_then(|(_, cache)| cache.db.as_mut()),
                    )
                }
                None => {
                    if let Some(answer) = s.answer(query, p) {
                        if reconstruct {
                            let proof = s.evidence(query.root, p, 0, prog)?;
                            let cert =
                                format!("%check {} : {}.\n", proof, s.lf_term(query.root, p, 0)?);
                            if let Output::Checked(k) = &mut output {
                                crate::lf_parse::check_answer(k, query, &cert)?;
                            } else {
                                return Ok(cert);
                            }
                        } else if certify {
                            return s.certificate(query.root, p);
                        }
                        out.push_str(&answer);
                        out.push('\n');
                        if witness {
                            for &(line, id) in &s.calls {
                                if line == 0 {
                                    continue;
                                }
                                if let Some(fact) = s.render(id, p, 0) {
                                    out.push_str(&format!("  line {}  {}\n", line, fact));
                                }
                            }
                        }
                        if !query.all {
                            return Ok(out);
                        }
                    } else {
                        unresolved = true;
                    }
                    break;
                }
            };
            match step {
                Step::Choose(choice) => {
                    let (d, cache) = decoder.as_mut().unwrap();
                    if !cache.choose(prog, p, d, &mut s, choice) {
                        return Ok(String::new());
                    }
                }
                Step::Done => (),
                Step::Fail => break,
                Step::Error(msg) => return Err(msg),
                Step::Wait => {
                    if let Some(g) = job {
                        s.delayed.push(g);
                    } else {
                        unresolved = true;
                        break;
                    }
                }
                Step::Enumerate(id, values, lookup) => {
                    if values.len() == 0 {
                        break;
                    }
                    if let Some((d, cache)) = &mut decoder {
                        if values.len() == 1 {
                            s.assign_choice(id, values.value(0, p), lookup.as_ref());
                        } else if !cache.choose(
                            prog,
                            p,
                            d,
                            &mut s,
                            Choice::Value {
                                wire: id,
                                values,
                                lookup,
                            },
                        ) {
                            return Ok(String::new());
                        }
                        continue;
                    }
                    stack.push((s, Some((id, values, 0, lookup))));
                    break;
                }
                Step::Fork(mut branches) => {
                    while let Some(child) = branches.pop() {
                        stack.push((child, None));
                    }
                    break;
                }
            }
        }
    }
    if certify && decoder.is_none() {
        return Err("no ground certificate found".to_string());
    }
    if unresolved {
        out.push_str("unresolved\n");
    } else if out.is_empty() {
        out.push_str("no_answer\n");
    }
    Ok(out)
}

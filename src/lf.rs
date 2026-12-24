//! Explicit LF checking. The private KIND classifier cannot occur in source.
//! Conversion unfolds only checked, nonrecursive definitions. The arena stores
//! terms before reduction so typing and resource checking see the original uses.
use crate::lf_parse::Parser;
use crate::number::{Pool, Word};
use crate::usage::{Qty, Tape, Use};
use std::collections::HashMap;

pub type Id = usize;
pub const KIND: Id = 0;
pub const TYPE: Id = 1;
const NAT: Id = 2;
const VOID: Id = 3;

#[derive(Clone, Copy)]
pub enum Node {
    Kind,
    Type,
    Const,
    Var(usize),
    Num(Word),
    Pi(Qty, Id, Id),
    Lam(usize, Id),
    App(Id, Id),
    With(Id, Id),
    Pair(Id, Id),
    Proj(bool, Id),
    Not(Id),
    Cut(Id, Id),
    Counter(Id, Id),
    Decide,
}
use Node::*;

pub struct Kernel {
    nodes: Vec<Node>,
    names: Vec<String>,
    globals: HashMap<String, Id>,
    decls: HashMap<Id, (Id, Option<Id>)>,
    context: Vec<Id>,
    tape: Tape,
    pub pool: Pool,
    fuel: usize,
    add: Id,
    mul: Id,
    lt: Id,
}
impl Kernel {
    fn new(fuel: usize) -> Self {
        let mut k = Self {
            nodes: vec![Kind, Type],
            names: Vec::new(),
            globals: HashMap::new(),
            decls: HashMap::new(),
            context: Vec::new(),
            tape: Tape::new(),
            pool: Pool::new(),
            fuel,
            add: 0,
            mul: 0,
            lt: 0,
        };
        k.declare("Nat", TYPE, None).unwrap();
        k.declare("Void", TYPE, None).unwrap();
        let unary = k.push(Pi(Qty::One, NAT, NAT));
        let binary = k.push(Pi(Qty::One, NAT, unary));
        k.add = k.declare("add", binary, None).unwrap();
        k.mul = k.declare("mul", binary, None).unwrap();
        let pred = k.push(Pi(Qty::Zero, NAT, TYPE));
        let relation = k.push(Pi(Qty::Zero, NAT, pred));
        k.lt = k.declare("LT", relation, None).unwrap();
        k
    }
    pub fn tick(&mut self) -> Result<(), String> {
        if self.fuel == 0 {
            return Err("LF step budget exhausted".to_string());
        }
        self.fuel -= 1;
        Ok(())
    }
    pub fn push(&mut self, n: Node) -> Id {
        let id = self.nodes.len();
        self.nodes.push(n);
        id
    }
    pub fn lambda(&mut self, name: String, body: Id) -> Id {
        let i = self.names.len();
        self.names.push(name);
        self.push(Lam(i, body))
    }
    pub fn lookup(&self, name: &str) -> Result<Id, String> {
        self.globals
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown LF name {}", name))
    }
    pub fn declare(&mut self, name: &str, ty: Id, value: Option<Id>) -> Result<Id, String> {
        if self.globals.contains_key(name) {
            return Err(format!("duplicate LF name {}", name));
        }
        let id = self.push(Const);
        self.globals.insert(name.to_string(), id);
        self.decls.insert(id, (ty, value));
        Ok(id)
    }

    // With a replacement, remove one binder and substitute at depth. With
    // none, weaken all free indices by 'by'. Closed constants stay shared.
    fn rewrite(&mut self, t: Id, depth: usize, repl: Option<Id>, by: usize) -> Result<Id, String> {
        if repl.is_none() && by == 0 {
            return Ok(t);
        }
        self.tick()?;
        let n = self.nodes[t];
        let new = match n {
            Var(i) if i >= depth => {
                if let Some(r) = repl {
                    if i == depth {
                        return self.rewrite(r, 0, None, depth);
                    }
                    Var(i - 1)
                } else {
                    Var(i + by)
                }
            }
            Pi(q, a, b) => Pi(
                q,
                self.rewrite(a, depth, repl, by)?,
                self.rewrite(b, depth + 1, repl, by)?,
            ),
            Lam(name, b) => Lam(name, self.rewrite(b, depth + 1, repl, by)?),
            App(f, a) => App(
                self.rewrite(f, depth, repl, by)?,
                self.rewrite(a, depth, repl, by)?,
            ),
            With(a, b) => With(
                self.rewrite(a, depth, repl, by)?,
                self.rewrite(b, depth, repl, by)?,
            ),
            Pair(a, b) => Pair(
                self.rewrite(a, depth, repl, by)?,
                self.rewrite(b, depth, repl, by)?,
            ),
            Counter(a, b) => Counter(
                self.rewrite(a, depth, repl, by)?,
                self.rewrite(b, depth, repl, by)?,
            ),
            Cut(a, b) => Cut(
                self.rewrite(a, depth, repl, by)?,
                self.rewrite(b, depth, repl, by)?,
            ),
            Not(a) => Not(self.rewrite(a, depth, repl, by)?),
            Proj(l, a) => Proj(l, self.rewrite(a, depth, repl, by)?),
            _ => return Ok(t),
        };
        Ok(self.push(new))
    }
    fn subst(&mut self, t: Id, a: Id) -> Result<Id, String> {
        self.rewrite(t, 0, Some(a), 0)
    }
    fn whnf(&mut self, mut t: Id) -> Result<Id, String> {
        loop {
            self.tick()?;
            match self.nodes[t] {
                Const => match self.decls[&t].1 {
                    Some(v) => t = v,
                    None => return Ok(t),
                },
                App(f, a) => {
                    let g = self.whnf(f)?;
                    if let Lam(_, b) = self.nodes[g] {
                        t = self.subst(b, a)?;
                        continue;
                    }
                    if let App(op, x) = self.nodes[g] {
                        if op == self.add || op == self.mul {
                            let i = self.whnf(x)?;
                            let j = self.whnf(a)?;
                            if let (Num(mut m), Num(n)) = (self.nodes[i], self.nodes[j]) {
                                if op == self.add {
                                    self.pool.add(&mut m, n);
                                } else {
                                    self.pool.mul(&mut m, n);
                                }
                                return Ok(self.push(Num(m)));
                            }
                        }
                    }
                    return Ok(if g == f { t } else { self.push(App(g, a)) });
                }
                Proj(l, a) => {
                    let p = self.whnf(a)?;
                    if let Pair(x, y) = self.nodes[p] {
                        t = if l { x } else { y };
                    } else {
                        return Ok(t);
                    }
                }
                Not(a) => {
                    let b = self.whnf(a)?;
                    if let Not(c) = self.nodes[b] {
                        t = c;
                    } else {
                        return Ok(t);
                    }
                }
                _ => return Ok(t),
            }
        }
    }
    fn equal(&mut self, a: Id, b: Id) -> Result<bool, String> {
        if a == b {
            return Ok(true);
        }
        let l = self.whnf(a)?;
        let r = self.whnf(b)?;
        if l == r {
            return Ok(true);
        }
        Ok(match (self.nodes[l], self.nodes[r]) {
            (Decide, Decide) => true,
            (Num(x), Num(y)) => x.same(y),
            (Var(x), Var(y)) => x == y,
            (Not(x), Not(y)) | (Lam(_, x), Lam(_, y)) => self.equal(x, y)?,
            (Proj(p, x), Proj(q, y)) => p == q && self.equal(x, y)?,
            (Pi(p, x, y), Pi(q, u, v)) => p == q && self.equal(x, u)? && self.equal(y, v)?,
            (App(x, y), App(u, v))
            | (With(x, y), With(u, v))
            | (Pair(x, y), Pair(u, v))
            | (Counter(x, y), Counter(u, v))
            | (Cut(x, y), Cut(u, v)) => self.equal(x, u)? && self.equal(y, v)?,
            _ => false,
        })
    }
    // Only closed natural comparisons are decidable here. A stuck
    // computation, missing derivation or failed search proves neither side.
    fn decide(&mut self, ty: Id) -> Result<bool, String> {
        let (head, negative) = match self.nodes[ty] {
            Not(a) => (self.whnf(a)?, true),
            _ => (ty, false),
        };
        if let App(f, y) = self.nodes[head] {
            if let App(op, x) = self.nodes[f] {
                if op == self.lt {
                    let a = self.whnf(x)?;
                    let b = self.whnf(y)?;
                    if let (Num(m), Num(n)) = (self.nodes[a], self.nodes[b]) {
                        return Ok(self.pool.less(m, n) != negative);
                    }
                }
            }
        }
        Err("decide requires a closed LT comparison or its refutation".to_string())
    }

    fn negative_product(&mut self, ty: Id) -> Result<(Qty, Id, Id), String> {
        if let Not(a) = self.nodes[ty] {
            let product = self.whnf(a)?;
            if let Pi(q, dom, cod) = self.nodes[product] {
                return Ok((q, dom, cod));
            }
        }
        Err("counter requires a negated dependent product".to_string())
    }

    // A small producer of candidate proofs. The parser submits its output
    // to the same checker as a hand-written term before declaring the name.
    pub fn find(&mut self, ty: Id, bound: usize) -> Result<Id, String> {
        let goal = self.whnf(ty)?;
        let (_, domain, body) = self.negative_product(goal)?;
        if !self.equal(domain, NAT)? {
            return Err("find expects a natural domain".to_string());
        }
        for i in 0..=bound {
            self.tick()?;
            let n = self.push(Num(Word::small(i)));
            let instance = self.subst(body, n)?;
            let target = self.push(Not(instance));
            let normal = self.whnf(target)?;
            if self.decide(normal)? {
                let d = self.push(Decide);
                return Ok(self.push(Counter(n, d)));
            }
        }
        Err(format!("unresolved: no counterexample through {}", bound))
    }

    pub fn classify(&mut self, t: Id) -> Result<Id, String> {
        let (a, _) = self.infer(t, false)?;
        let sort = self.whnf(a)?;
        if sort == TYPE || sort == KIND {
            Ok(sort)
        } else {
            Err("expected LF type or kind".to_string())
        }
    }
    pub fn check(&mut self, t: Id, a: Id, live: bool) -> Result<Use, String> {
        self.tick()?;
        let expected = self.whnf(a)?;
        match (self.nodes[t], self.nodes[expected]) {
            (Decide, _) => {
                if self.decide(expected)? {
                    Ok(0)
                } else {
                    Err("arithmetic evidence has the wrong polarity".to_string())
                }
            }
            (Counter(x, n), _) => {
                let (q, dom, cod) = self.negative_product(expected)?;
                let ux = self.check(x, dom, live && q != Qty::Zero)?;
                let instance = self.subst(cod, x)?;
                let negative = self.push(Not(instance));
                let un = self.check(n, negative, live)?;
                Ok(self.tape.app(un, q, ux))
            }
            (Lam(name, b), Pi(q, dom, cod)) => {
                self.context.push(dom);
                let body = self.check(b, cod, live)?;
                self.context.pop();
                if live {
                    self.tape
                        .bind(body, self.context.len(), q, &self.names[name])
                } else {
                    Ok(0)
                }
            }
            (Pair(x, y), With(left, right)) => {
                let i = self.check(x, left, live)?;
                let j = self.check(y, right, live)?;
                Ok(self.tape.alternatives(i, j, self.context.len()))
            }
            _ => {
                let (actual, u) = self.infer(t, live)?;
                if !self.equal(actual, expected)? {
                    return Err(format!(
                        "type mismatch: expected {}, inferred {}",
                        self.render(expected, 10),
                        self.render(actual, 10)
                    ));
                }
                Ok(u)
            }
        }
    }
    fn infer(&mut self, t: Id, live: bool) -> Result<(Id, Use), String> {
        self.tick()?;
        match self.nodes[t] {
            Counter(_, _) | Decide => Err("evidence requires an expected type".to_string()),
            Kind => Err("invalid kind".to_string()),
            Type => Ok((KIND, 0)),
            Const => Ok((self.decls[&t].0, 0)),
            Num(_) => Ok((NAT, 0)),
            Var(i) => {
                let level = self.context.len() - i - 1;
                let a = self.rewrite(self.context[level], 0, None, i + 1)?;
                Ok((a, if live { self.tape.var(level) } else { 0 }))
            }
            Pi(_, dom, cod) => {
                self.check(dom, TYPE, false)?;
                self.context.push(dom);
                let sort = self.classify(cod)?;
                self.context.pop();
                Ok((sort, 0))
            }
            App(f, x) => {
                let (fty, u) = self.infer(f, live)?;
                let ty = self.whnf(fty)?;
                if let Pi(q, dom, cod) = self.nodes[ty] {
                    let v = self.check(x, dom, live && q != Qty::Zero)?;
                    let result = self.subst(cod, x)?;
                    Ok((result, self.tape.app(u, q, v)))
                } else {
                    Err(format!(
                        "application expects a function, found {}",
                        self.render(ty, 6)
                    ))
                }
            }
            Lam(_, _) => Err("lambda requires an expected pi type".to_string()),
            With(a, b) => {
                self.check(a, TYPE, false)?;
                self.check(b, TYPE, false)?;
                Ok((TYPE, 0))
            }
            Pair(a, b) => {
                let (x, i) = self.infer(a, live)?;
                let (y, j) = self.infer(b, live)?;
                self.check(x, TYPE, false)?;
                self.check(y, TYPE, false)?;
                Ok((
                    self.push(With(x, y)),
                    self.tape.alternatives(i, j, self.context.len()),
                ))
            }
            Proj(l, a) => {
                let (ty, u) = self.infer(a, live)?;
                let p = self.whnf(ty)?;
                if let With(x, y) = self.nodes[p] {
                    Ok((if l { x } else { y }, u))
                } else {
                    Err("projection expects an additive pair".to_string())
                }
            }
            Not(a) => {
                self.check(a, TYPE, false)?;
                Ok((TYPE, 0))
            }
            Cut(a, b) => {
                let (ty, u) = self.infer(a, live)?;
                self.check(ty, TYPE, false)?;
                let dual = self.push(Not(ty));
                let v = self.check(b, dual, live)?;
                Ok((VOID, self.tape.app(u, Qty::One, v)))
            }
        }
    }
    pub fn render(&self, t: Id, d: usize) -> String {
        if d == 0 {
            return "...".to_string();
        }
        let sub = |i| self.render(i, d - 1);
        match self.nodes[t] {
            Decide => "decide".to_string(),
            Counter(x, n) => format!("counter {} {}", sub(x), sub(n)),
            Type => "type".to_string(),
            Kind => "kind".to_string(),
            Const => self
                .globals
                .iter()
                .find(|(_, i)| **i == t)
                .unwrap()
                .0
                .clone(),
            Num(n) => self.pool.show(n),
            Var(i) => format!("#{}", i),
            App(f, x) => format!("({} {})", sub(f), sub(x)),
            Pi(q, a, b) => format!("(pi ({} _ : {}). {})", q.name(), sub(a), sub(b)),
            Lam(_, b) => format!("(fn _ => {})", sub(b)),
            Not(a) => format!("Not {}", sub(a)),
            Pair(x, y) => format!("<{}, {}>", sub(x), sub(y)),
            With(x, y) => format!("({} & {})", sub(x), sub(y)),
            Proj(l, a) => format!("{} {}", if l { "fst" } else { "snd" }, sub(a)),
            Cut(x, y) => format!("cut {} {}", sub(x), sub(y)),
        }
    }
}

pub fn run(src: &str, fuel: usize) -> Result<(), String> {
    Parser::new(src)?.run(&mut Kernel::new(fuel), true)
}

pub fn certify(signature: &str, claims: &str, fuel: usize) -> Result<(), String> {
    let mut kernel = Kernel::new(fuel);
    Parser::new(signature)?.run(&mut kernel, false)?;
    Parser::new(claims)?.run(&mut kernel, false)
}

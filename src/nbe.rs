//! Normalization by evaluation, after Edward Kmett's IndicesAndLevels.hs.
//! https://gist.github.com/ekmett/2082a22e16a4f9b16e301784fb4de0d5
//! Syntax refers to indices. A rigid value remembers its level even as
//! closures extend the environment. Only quotation needs the reverse map.
use super::{Binder, Id, Kernel, Node, Qty};
use crate::number::Word;

type V = usize;
type Env = usize;
#[derive(Clone, Copy)]
enum Value {
    Lazy(Id, Env),
    LazyApp(V, V),
    Atom(Id),
    Nat(Word),
    Integer(Word),
    Decide,
    Rigid(usize),
    Lam(usize, Id, Env),
    Pi(Qty, V, Id, Env, Binder),
    App(V, V), // snoc spine, forced function and suspended argument
    With(V, V),
    Pair(V, V),
    Proj(bool, V),
    Inj(bool, V),
    Cases(V, V, V),
    Not(V),
    Counter(V, V),
    Unpack(V, V),
    Cut(V, V),
    // A commuting conversion creates a handler closing over its side
    // and, for a case split, the other endpoint of the cut.
    Arm(V, Option<V>, bool),
}

// Skew binary random-access list. Each cons allocates one node even
// when it combines the two leading trees. Index zero is the root.
// The empty forest stands for the identity substitution on open locals.
#[derive(Clone, Copy)]
struct Tree {
    size: usize,
    root: V,
    left: Env,
    right: Env,
    tail: Env,
}

type Step<T> = Result<T, String>;

struct Eval<'a> {
    k: &'a mut Kernel,
    base: usize,
    trees: Vec<Tree>,
    vals: Vec<Value>,
}

impl<'a> Eval<'a> {
    fn new(k: &'a mut Kernel, base: usize) -> Self {
        Self {
            k,
            base,
            trees: vec![Tree {
                size: 0,
                root: 0,
                left: 0,
                right: 0,
                tail: 0,
            }],
            vals: Vec::new(),
        }
    }
    fn cons(&mut self, root: V, left: Env) -> Env {
        let a = self.trees[left];
        let right = a.tail;
        let b = self.trees[right];
        let node = if left != 0 && a.size == b.size {
            Tree {
                size: 2 * a.size + 1,
                root,
                left,
                right,
                tail: b.tail,
            }
        } else {
            Tree {
                size: 1,
                root,
                left: 0,
                right: 0,
                tail: left,
            }
        };
        let id = self.trees.len();
        self.trees.push(node);
        id
    }
    fn lookup(&mut self, mut env: Env, mut i: usize) -> Step<V> {
        while env != 0 {
            let node = self.trees[env];
            if i >= node.size {
                i -= node.size;
                env = node.tail;
            } else if i == 0 {
                return Ok(node.root);
            } else {
                i -= 1;
                let half = node.size / 2;
                env = if i < half {
                    node.left
                } else {
                    i -= half;
                    node.right
                };
            }
        }
        let level = self
            .base
            .checked_sub(i + 1)
            .ok_or_else(|| "out of scope index in evaluation".to_string())?;
        Ok(self.alloc(Value::Rigid(level)))
    }
    fn alloc(&mut self, x: Value) -> V {
        let v = self.vals.len();
        self.vals.push(x);
        v
    }
    fn delay(&mut self, x: Id, e: Env) -> V {
        self.alloc(Value::Lazy(x, e))
    }
    fn force(&mut self, v: V) -> Step<Value> {
        match self.vals[v] {
            Value::Lazy(t, e) => self.vals[v] = self.eval(t, e)?,
            Value::LazyApp(f, x) => {
                self.k.tick()?;
                self.vals[v] = self.apply(f, x)?;
            }
            _ => (),
        }
        Ok(self.vals[v])
    }
    fn eval(&mut self, t: Id, e: Env) -> Step<Value> {
        self.k.tick()?;
        use Value::*;
        Ok(match self.k.node(t) {
            Node::Var(i) => {
                let v = self.lookup(e, i)?;
                self.force(v)?
            }
            Node::Const => match self.k.decls[&t].1 {
                Some(body) => self.eval(body, 0)?,
                None => Atom(t),
            },
            Node::Kind | Node::Type | Node::Symbol(_) => Atom(t),
            Node::Decide => Decide,
            Node::Num(n) => Nat(n),
            Node::Integer(n) => Integer(n),
            Node::Lam(n, b) => Lam(n, b, e),
            Node::Pi(q, a, b, vis) => Pi(q, self.delay(a, e), b, e, vis),
            Node::App(f, a) => {
                let g = self.delay(f, e);
                let x = self.delay(a, e);
                self.apply(g, x)?
            }
            Node::With(a, b) => With(self.delay(a, e), self.delay(b, e)),
            Node::Pair(a, b) => Pair(self.delay(a, e), self.delay(b, e)),
            Node::Unpack(s, h) => {
                let v = self.delay(s, e);
                let f = self.delay(h, e);
                if let Counter(x, n) = self.force(v)? {
                    let w = self.apply(f, x)?;
                    let g = self.alloc(w);
                    self.apply(g, n)?
                } else {
                    Unpack(v, f)
                }
            }
            Node::Counter(a, b) => Counter(self.delay(a, e), self.delay(b, e)),
            Node::Inj(l, x) => Inj(l, self.delay(x, e)),
            Node::Proj(l, p) => {
                let v = self.delay(p, e);
                match self.force(v)? {
                    Pair(a, b) => self.force(if l { a } else { b })?,
                    _ => Proj(l, v),
                }
            }
            Node::Cases(s, l, r) => {
                let v = self.delay(s, e);
                match self.force(v)? {
                    Inj(side, x) => {
                        let f = self.delay(if side { l } else { r }, e);
                        self.apply(f, x)?
                    }
                    _ => Cases(v, self.delay(l, e), self.delay(r, e)),
                }
            }
            Node::Not(a) => {
                let v = self.delay(a, e);
                match self.force(v)? {
                    Not(b) => self.force(b)?,
                    _ => Not(v),
                }
            }
            Node::Cut(a, b) => {
                let x = self.delay(a, e);
                let y = self.delay(b, e);
                self.cut(x, y, false)?
            }
        })
    }

    fn cut(&mut self, x: V, y: V, reverse: bool) -> Step<Value> {
        use Value::*;
        self.k.tick()?;
        let (a, b) = if reverse { (y, x) } else { (x, y) };
        let left = self.force(a)?;
        let right = self.force(b)?;
        for (side, other, v, rev) in [(left, right, b, false), (right, left, a, true)] {
            match side {
                Proj(l, s) => {
                    let n = self.alloc(Inj(l, v));
                    return self.cut(s, n, rev);
                }
                Pair(l, r) => {
                    if let Inj(p, w) = other {
                        return self.cut(if p { l } else { r }, w, rev);
                    }
                    return Ok(Cases(
                        v,
                        self.alloc(Arm(l, None, rev)),
                        self.alloc(Arm(r, None, rev)),
                    ));
                }
                Cases(s, l, r) => {
                    return Ok(Cases(
                        s,
                        self.alloc(Arm(l, Some(v), rev)),
                        self.alloc(Arm(r, Some(v), rev)),
                    ));
                }
                Counter(w, n) => {
                    let value = self.apply(v, w)?;
                    let t = self.alloc(value);
                    return self.cut(n, t, rev);
                }
                _ => (),
            }
        }
        Ok(Cut(a, b))
    }

    fn apply(&mut self, f: V, x: V) -> Step<Value> {
        use Value::*;
        match self.force(f)? {
            Arm(side, other, rev) => {
                if let Some(v) = other {
                    let value = self.apply(side, x)?;
                    let t = self.alloc(value);
                    return self.cut(t, v, rev);
                }
                return self.cut(side, x, rev);
            }
            Lam(_, b, e) => {
                let local = self.cons(x, e);
                return self.eval(b, local);
            }
            Atom(c) if c == self.k.of_nat => {
                if let Nat(n) = self.force(x)? {
                    return Ok(Integer(n));
                }
            }
            App(op, a) => {
                if let Atom(c) = self.vals[op] {
                    if self.k.integer_op(c) {
                        if let (Integer(m), Integer(n)) = (self.force(a)?, self.force(x)?) {
                            return Ok(Integer(self.k.calculate(c, m, n)));
                        }
                    }
                    if c == self.k.add || c == self.k.mul {
                        if let (Nat(mut m), Nat(n)) = (self.force(a)?, self.force(x)?) {
                            if c == self.k.add {
                                self.k.pool.add(&mut m, n);
                            } else {
                                self.k.pool.mul(&mut m, n);
                            }
                            return Ok(Nat(m));
                        }
                    }
                }
                if !self.k.eliminators.is_empty() {
                    if let Some(value) = self.case_step(op, a, x)? {
                        return Ok(value);
                    }
                }
                if let Some((lift, class)) = self.k.quotient {
                    // lift A R B f respects (classOf A R a) = f a
                    if let App(prefix, map) = self.vals[op] {
                        if self.head(prefix, 3) == Some(lift) {
                            if let App(ar, arg) = self.force(x)? {
                                if self.head(ar, 2) == Some(class) {
                                    return self.apply(map, arg);
                                }
                            }
                        }
                    }
                }
            }
            _ => (),
        }
        Ok(App(f, x))
    }
    fn case_step(&mut self, mut prefix: V, mut subject: V, mut h: V) -> Step<Option<Value>> {
        use Value::*;
        let mut arity = 0;
        let mut motive = None;
        while let App(f, arg) = self.vals[prefix] {
            motive = Some(arg);
            prefix = f;
            arity += 1;
        }
        let Atom(head) = self.vals[prefix] else {
            return Ok(None);
        };
        if self.k.eliminators.get(&head) != Some(&arity) {
            return Ok(None);
        }
        self.force(subject)?;
        let mut fields = Vec::new();
        while let App(f, x) = self.vals[subject] {
            fields.push(x);
            subject = f;
        }
        let Atom(c) = self.vals[subject] else {
            return Ok(None);
        };
        let Some(info) = self.k.constructors.get(&c) else {
            return Ok(None);
        };
        if !info.cases.contains(&head) || info.implicit.len() != fields.len() {
            return Ok(None);
        }
        let (pos, count) = (info.position, info.count);
        let recursive = (head == info.cases[2]).then(|| info.recursive.clone());
        let handlers = h;
        for step in 0..=pos {
            if step == count - 1 {
                break;
            }
            let left = step == pos;
            h = match self.force(h)? {
                Pair(a, b) => {
                    if left {
                        a
                    } else {
                        b
                    }
                }
                _ => self.alloc(Proj(left, h)),
            };
        }
        fields.reverse();
        for &x in &fields {
            let next = self.apply(h, x)?;
            h = self.alloc(next);
        }
        if let Some(children) = recursive {
            let mut env = 0;
            let mut bound = 0;
            for (i, indices) in children {
                while bound < i {
                    env = self.cons(fields[bound], env);
                    bound += 1;
                }
                // The head cannot reduce until every argument, including
                // the algebra, is present. Suspend that final application.
                let mut recur = self.alloc(App(prefix, motive.unwrap()));
                for idx in indices {
                    let arg = self.delay(idx, env);
                    recur = self.alloc(App(recur, arg));
                }
                let on_child = self.alloc(App(recur, fields[i]));
                let ih = self.alloc(LazyApp(on_child, handlers));
                let next = self.apply(h, ih)?;
                h = self.alloc(next);
            }
        }
        Ok(Some(self.force(h)?))
    }
    fn head(&self, mut f: V, arity: usize) -> Option<Id> {
        for _ in 0..arity {
            let Value::App(g, _) = self.vals[f] else {
                return None;
            };
            f = g;
        }
        if let Value::Atom(c) = self.vals[f] {
            Some(c)
        } else {
            None
        }
    }

    // Open both sides with the same fresh level. Eta comparison never
    // weakens or substitutes into the syntax of a neutral function.
    fn equal(&mut self, a: V, b: V, d: usize) -> Step<bool> {
        use Value::*;
        self.k.tick()?;
        if a == b {
            return Ok(true);
        }
        Ok(match (self.force(a)?, self.force(b)?) {
            (Atom(x), Atom(y)) | (Rigid(x), Rigid(y)) => x == y,
            (Nat(x), Nat(y)) | (Integer(x), Integer(y)) => x.same(y),
            (Decide, Decide) => true,
            (Lam(..) | Arm(..), _) | (_, Lam(..) | Arm(..)) => {
                let v = self.alloc(Rigid(d));
                let left = self.apply(a, v)?;
                let right = self.apply(b, v)?;
                let x = self.alloc(left);
                let y = self.alloc(right);
                self.equal(x, y, d + 1)?
            }
            (Pi(q, t, u, e, _), Pi(r, h, i, f, _)) => {
                if q != r || !self.equal(t, h, d)? {
                    return Ok(false);
                }
                let v = self.alloc(Rigid(d));
                let l = self.cons(v, e);
                let r = self.cons(v, f);
                let x = self.delay(u, l);
                let y = self.delay(i, r);
                self.equal(x, y, d + 1)?
            }
            (Not(x), Not(y)) => self.equal(x, y, d)?,
            (Proj(p, x), Proj(q, y)) | (Inj(p, x), Inj(q, y)) => p == q && self.equal(x, y, d)?,
            (App(x, y), App(u, v))
            | (Pair(x, y), Pair(u, v))
            | (With(x, y), With(u, v))
            | (Cut(x, y), Cut(u, v))
            | (Unpack(x, y), Unpack(u, v))
            | (Counter(x, y), Counter(u, v)) => self.equal(x, u, d)? && self.equal(y, v, d)?,
            (Cases(x, y, z), Cases(u, v, w)) => {
                self.equal(x, u, d)? && self.equal(y, v, d)? && self.equal(z, w, d)?
            }
            _ => false,
        })
    }
    fn under(&mut self, b: Id, e: Env, d: usize) -> Step<Id> {
        let fresh = self.alloc(Value::Rigid(d));
        let env = self.cons(fresh, e);
        let body = self.delay(b, env);
        self.quote(body, d + 1)
    }
    fn quote(&mut self, v: V, d: usize) -> Step<Id> {
        use Value::*;
        self.k.tick()?;
        let term = match self.force(v)? {
            Lazy(..) | LazyApp(..) => unreachable!(),
            Atom(i) => return Ok(i),
            Nat(x) => Node::Num(x),
            Integer(x) => Node::Integer(x),
            Decide => Node::Decide,
            Rigid(l) => Node::Var(
                d.checked_sub(l + 1)
                    .ok_or_else(|| "escaped level in quotation".to_string())?,
            ),
            Cut(a, b) => Node::Cut(self.quote(a, d)?, self.quote(b, d)?),
            Arm(..) => {
                let fresh = self.alloc(Rigid(d));
                let value = self.apply(v, fresh)?;
                let b = self.alloc(value);
                let n = self.k.remember_name("branch".to_string());
                Node::Lam(n, self.quote(b, d + 1)?)
            }
            Lam(n, b, e) => Node::Lam(n, self.under(b, e, d)?),
            Pi(q, t, b, e, vis) => Node::Pi(q, self.quote(t, d)?, self.under(b, e, d)?, vis),
            App(f, x) => Node::App(self.quote(f, d)?, self.quote(x, d)?),
            Pair(x, y) => Node::Pair(self.quote(x, d)?, self.quote(y, d)?),
            With(x, y) => Node::With(self.quote(x, d)?, self.quote(y, d)?),
            Unpack(x, y) => Node::Unpack(self.quote(x, d)?, self.quote(y, d)?),
            Counter(x, y) => Node::Counter(self.quote(x, d)?, self.quote(y, d)?),
            Cases(x, y, z) => Node::Cases(self.quote(x, d)?, self.quote(y, d)?, self.quote(z, d)?),
            Inj(p, x) => Node::Inj(p, self.quote(x, d)?),
            Proj(p, x) => Node::Proj(p, self.quote(x, d)?),
            Not(x) => Node::Not(self.quote(x, d)?),
        };
        Ok(self.k.push(term))
    }
}

pub(super) fn convert(k: &mut Kernel, a: Id, b: Id, depth: usize) -> Step<bool> {
    let mut ev = Eval::new(k, depth);
    let l = ev.delay(a, 0);
    let r = ev.delay(b, 0);
    ev.equal(l, r, depth)
}
pub(super) fn normal(k: &mut Kernel, t: Id, depth: usize) -> Step<Id> {
    let mut ev = Eval::new(k, depth);
    let v = ev.delay(t, 0);
    ev.quote(v, depth)
}

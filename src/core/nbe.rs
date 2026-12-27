//! Normalization by evaluation, after Edward Kmett's IndicesAndLevels.hs.
//! https://gist.github.com/ekmett/2082a22e16a4f9b16e301784fb4de0d5
//! Syntax refers to indices. A rigid value remembers its level even as
//! closures extend the environment. Only quotation needs the reverse map.
use super::{Annotations, Binder, Frame, Id, Kernel, Node, Qty, Readback};
use crate::number::Word;
use std::collections::{HashMap, HashSet};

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

impl Value {
    fn requires_expected_type(self) -> bool {
        use Value::*;
        matches!(
            self,
            Cases(..) | Unpack(..) | Lam(..) | Counter(..) | Inj(..) | Decide
        )
    }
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

// Only the diagnostic readback records types. Closing the type over the
// same environment as its operand preserves dependencies through beta.
#[derive(Default)]
struct Reify {
    input: HashMap<Id, Option<Id>>,
    definitions: HashSet<Id>,
    pending: Vec<(Id, Id)>,
    origins: HashMap<V, (Id, Env)>,
    output: HashMap<Id, Id>,
}

impl Reify {
    fn annotation(&mut self, k: &mut Kernel, v: V) -> Step<Option<(Id, Env)>> {
        let Some(&(t, e)) = self.origins.get(&v) else {
            return Ok(None);
        };
        // Only visit unfolded definitions once we need an ascription.
        // Their syntax was checked closed. Caller locals are in e alone.
        if !k.context.is_empty() {
            return Err("readback expected a closed declaration".into());
        }
        for (body, ty) in self.pending.drain(..) {
            k.judgment(body, ty, false, &mut Annotations::Record(&mut self.input))?;
        }
        Ok(self.input.get(&t).copied().flatten().map(|ty| (ty, e)))
    }
}

struct Eval<'a> {
    k: &'a mut Kernel,
    base: usize,
    trees: Vec<Tree>,
    vals: Vec<Value>,
    reify: Option<Box<Reify>>,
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
            reify: None,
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
            Value::Lazy(t, e) => {
                let value = self.eval(t, e)?;
                self.remember(v, value);
            }
            Value::LazyApp(f, x) => {
                self.k.tick()?;
                self.vals[v] = self.apply(f, x)?;
            }
            _ => (),
        }
        Ok(self.vals[v])
    }
    // A forced prefix may itself be a check-only value. Keep its
    // occurrence and environment for the same reasons as a whole term.
    fn remember(&mut self, v: V, value: Value) {
        if let Some(r) = &mut self.reify {
            if value.requires_expected_type() {
                let Value::Lazy(t, e) = self.vals[v] else {
                    unreachable!()
                };
                r.origins.insert(v, (t, e));
            }
        }
        self.vals[v] = value;
    }

    // An application immediately forces its function. Descend only
    // through those prefixes and leave all arguments suspended. A
    // computed function still uses the ordinary apply rule.
    fn spine(&mut self, mut f: Id, mut a: Id, e: Env) -> Step<Value> {
        let mut pending = Vec::new();
        let mut value = loop {
            let g = self.delay(f, e);
            let x = self.delay(a, e);
            let Node::App(head, arg) = self.k.node(f) else {
                break self.apply(g, x)?;
            };
            pending.push((g, x));
            self.k.tick()?;
            f = head;
            a = arg;
        };
        while let Some((g, x)) = pending.pop() {
            self.remember(g, value);
            value = self.apply(g, x)?;
        }
        Ok(value)
    }

    fn eval(&mut self, t: Id, e: Env) -> Step<Value> {
        self.k.tick()?;
        use Value::*;
        Ok(match self.k.node(t) {
            Node::Var(i) => {
                let v = self.lookup(e, i)?;
                self.force(v)?
            }
            Node::Const => match self.k.decl(t).body {
                Some(body) => {
                    if let Some(r) = &mut self.reify {
                        if r.definitions.insert(t) {
                            r.pending.push((body, self.k.constant_type(t)));
                        }
                    }
                    self.eval(body, 0)?
                }
                None => Atom(t),
            },
            Node::Kind | Node::Type | Node::Symbol(_) => Atom(t),
            Node::Decide => Decide,
            Node::Num(n) => Nat(n),
            Node::Integer(n) => Integer(n),
            Node::Lam(n, b) => Lam(n, b, e),
            Node::Pi(q, a, b, vis) => Pi(q, self.delay(a, e), b, e, vis),
            Node::App(f, a) => self.spine(f, a, e)?,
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

    // The heads of App and Proj have already been forced. Suspend the
    // original arguments in their counters under both additive arms.
    fn cut_cases(&mut self, mut side: Value, mut other: V, rev: bool) -> Step<Option<Value>> {
        use Value::*;
        let mut path = Vec::new();
        loop {
            self.k.tick()?;
            match side {
                App(f, x) => {
                    path.push(Frame::Argument(x));
                    side = self.vals[f];
                }
                Proj(l, p) => {
                    path.push(Frame::Projection(l));
                    side = self.vals[p];
                }
                Cases(s, l, r) => {
                    for frame in path {
                        other = self.alloc(match frame {
                            Frame::Argument(x) => Counter(x, other),
                            Frame::Projection(l) => Inj(l, other),
                        });
                    }
                    return Ok(Some(Cases(
                        s,
                        self.alloc(Arm(l, Some(other), rev)),
                        self.alloc(Arm(r, Some(other), rev)),
                    )));
                }
                _ => return Ok(None),
            }
        }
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
                App(..) | Cases(..) => {
                    if let Some(split) = self.cut_cases(side, v, rev)? {
                        return Ok(split);
                    }
                }
                Counter(w, n) => {
                    let value = self.apply(v, w)?;
                    let t = self.alloc(value);
                    return self.cut(n, t, rev);
                }
                Inj(..) if !matches!(other, Pair(..)) => {
                    // Consume the counter before resuming the cut. The
                    // projections stay under a neutral application.
                    let (mut offer, mut challenge) = (v, side);
                    while let Inj(l, n) = challenge {
                        self.k.tick()?;
                        offer = self.alloc(Proj(l, offer));
                        challenge = self.force(n)?;
                    }
                    if let Counter(w, n) = challenge {
                        let t = self.alloc(App(offer, w));
                        return self.cut(n, t, rev);
                    }
                    if let Some(split) = self.cut_cases(challenge, offer, rev)? {
                        return Ok(split);
                    }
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
                    if let Some(op) = self.k.natural_op(c) {
                        let left = self.force(a)?;
                        if self.k.natural_width.is_none() || matches!(left, Nat(_)) {
                            if let (Nat(m), Nat(n)) = (left, self.force(x)?) {
                                if let Some(result) = self.k.calculate_natural(op, m, n)? {
                                    return Ok(Nat(result));
                                }
                            }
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
        let Some(method) = self.k.case_method(head, c, fields.len()) else {
            return Ok(None);
        };
        let handlers = h;
        for left in method.route() {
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
        if let Some(children) = method.recursive {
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

    fn compare(&mut self, a: Id, b: Id) -> Step<bool> {
        let l = self.delay(a, 0);
        let r = self.delay(b, 0);
        self.equal(l, r, self.base)
    }

    // Compare heads before arguments. Each postponed comparison keeps
    // its own depth as the two sides can open binders along the way.
    fn equal(&mut self, a: V, b: V, d: usize) -> Step<bool> {
        use Value::*;
        let mut pending = Vec::new();
        let mut current = Some((a, b, d));
        while let Some((a, b, d)) = current {
            self.k.tick()?;
            // An open body may capture different arguments even at the
            // same depth. Only skip shared syntax when closed.
            let shared = match (self.vals[a], self.vals[b]) {
                (Lazy(x, _), Lazy(y, _)) => x == y && self.k.fixed_under(x, 0),
                _ => false,
            };
            if a == b || shared {
                current = pending.pop();
                continue;
            }
            current = match (self.force(a)?, self.force(b)?) {
                (Atom(x), Atom(y)) | (Rigid(x), Rigid(y)) if x == y => pending.pop(),
                (Nat(x), Nat(y)) | (Integer(x), Integer(y)) if x.same(y) => pending.pop(),
                (Decide, Decide) => pending.pop(),
                (Lam(..) | Arm(..), _) | (_, Lam(..) | Arm(..)) => {
                    let v = self.alloc(Rigid(d));
                    let left = self.apply(a, v)?;
                    let right = self.apply(b, v)?;
                    Some((self.alloc(left), self.alloc(right), d + 1))
                }
                (Pi(q, t, u, e, _), Pi(r, h, i, f, _)) => {
                    if q != r || !self.equal(t, h, d)? {
                        return Ok(false);
                    }
                    let v = self.alloc(Rigid(d));
                    let l = self.cons(v, e);
                    let r = self.cons(v, f);
                    Some((self.delay(u, l), self.delay(i, r), d + 1))
                }
                (Not(x), Not(y)) => Some((x, y, d)),
                (Proj(p, x), Proj(q, y)) | (Inj(p, x), Inj(q, y)) if p == q => Some((x, y, d)),
                (App(x, y), App(u, v))
                | (Pair(x, y), Pair(u, v))
                | (With(x, y), With(u, v))
                | (Cut(x, y), Cut(u, v))
                | (Unpack(x, y), Unpack(u, v))
                | (Counter(x, y), Counter(u, v)) => {
                    pending.push((y, v, d));
                    Some((x, u, d))
                }
                (Cases(x, y, z), Cases(u, v, w)) => {
                    pending.push((z, w, d));
                    pending.push((y, v, d));
                    Some((x, u, d))
                }
                _ => return Ok(false),
            };
        }
        Ok(true)
    }
    fn under(&mut self, b: Id, e: Env, d: usize) -> Step<Id> {
        let fresh = self.alloc(Value::Rigid(d));
        let env = self.cons(fresh, e);
        let body = self.delay(b, env);
        self.quote(body, d + 1)
    }
    // Reify at a synthesis boundary. Check-only values can emerge here
    // by unfolding a definition or instantiating a variable.
    fn quote_infer(&mut self, mut v: V, d: usize) -> Step<Id> {
        // Application prefixes are already forced. Charge their quotes
        // on descent, then reify the arguments in the original order.
        let mut pending = Vec::new();
        while let Value::App(f, x) = self.vals[v] {
            self.k.tick()?;
            pending.push((v, x));
            v = f;
        }
        let mut t = self.quote(v, d)?;
        loop {
            if let Some(r) = &mut self.reify {
                if let Some((ty, e)) = r.annotation(self.k, v)? {
                    let a = self.delay(ty, e);
                    let normal = self.quote(a, d)?;
                    self.reify.as_mut().unwrap().output.insert(t, normal);
                }
            }
            let Some((app, arg)) = pending.pop() else {
                return Ok(t);
            };
            let x = self.quote(arg, d)?;
            t = self.k.push(Node::App(t, x));
            v = app;
        }
    }
    // Cut-generated injections have no source occurrence to annotate.
    // If the payload has no cut step, quote projections on the right.
    // Evaluation then moves each one back before any other rule can fire.
    fn quote_cut(&mut self, a: V, b: V, d: usize) -> Step<Node> {
        use Value::*;
        let (mut x, mut y) = (a, b);
        while let Inj(l, payload) = self.force(x)? {
            x = payload;
            y = self.alloc(Proj(l, y));
        }
        // cut_cases already excluded a case-headed application.
        if x != a && !matches!(self.vals[x], Proj(..) | Pair(..) | Cases(..) | Counter(..)) {
            return Ok(Node::Cut(self.quote_infer(x, d)?, self.quote(y, d)?));
        }
        Ok(Node::Cut(self.quote_infer(a, d)?, self.quote(b, d)?))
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
            Cut(a, b) => self.quote_cut(a, b, d)?,
            Arm(..) => {
                let fresh = self.alloc(Rigid(d));
                let value = self.apply(v, fresh)?;
                let b = self.alloc(value);
                let n = self.k.remember_name("branch".to_string());
                Node::Lam(n, self.quote(b, d + 1)?)
            }
            Lam(n, b, e) => Node::Lam(n, self.under(b, e, d)?),
            Pi(q, t, b, e, vis) => Node::Pi(q, self.quote(t, d)?, self.under(b, e, d)?, vis),
            App(f, x) => Node::App(self.quote_infer(f, d)?, self.quote(x, d)?),
            Pair(x, y) => Node::Pair(self.quote(x, d)?, self.quote(y, d)?),
            With(x, y) => Node::With(self.quote(x, d)?, self.quote(y, d)?),
            Unpack(x, y) => Node::Unpack(self.quote_infer(x, d)?, self.quote(y, d)?),
            Counter(x, y) => Node::Counter(self.quote(x, d)?, self.quote(y, d)?),
            Cases(x, y, z) => Node::Cases(
                self.quote_infer(x, d)?,
                self.quote(y, d)?,
                self.quote(z, d)?,
            ),
            Inj(p, x) => Node::Inj(p, self.quote(x, d)?),
            Proj(p, x) => Node::Proj(p, self.quote_infer(x, d)?),
            Not(x) => Node::Not(self.quote(x, d)?),
        };
        Ok(self.k.push(term))
    }
}

// A conversion begins with a fresh value stack and the empty
// environment at index zero. Keep only that sentinel on return,
// including when the caller runs out of fuel.
#[derive(Default)]
pub(super) struct Scratch {
    trees: Vec<Tree>,
    vals: Vec<Value>,
}

impl Scratch {
    pub(super) fn convert(&mut self, k: &mut Kernel, a: Id, b: Id, depth: usize) -> Step<bool> {
        let mut ev = if self.trees.is_empty() {
            Eval::new(k, depth)
        } else {
            Eval {
                k,
                base: depth,
                trees: std::mem::take(&mut self.trees),
                vals: std::mem::take(&mut self.vals),
                reify: None,
            }
        };
        let result = ev.compare(a, b);
        ev.trees.truncate(1);
        ev.vals.clear();
        self.trees = ev.trees;
        self.vals = ev.vals;
        result
    }
}

pub(super) fn convert(k: &mut Kernel, a: Id, b: Id, depth: usize) -> Step<bool> {
    Eval::new(k, depth).compare(a, b)
}
pub(super) fn normal(k: &mut Kernel, t: Id, depth: usize) -> Step<Id> {
    let mut ev = Eval::new(k, depth);
    let v = ev.delay(t, 0);
    ev.quote(v, depth)
}

pub(super) fn readback(k: &mut Kernel, t: Id, input: HashMap<Id, Option<Id>>) -> Step<Readback> {
    let mut ev = Eval::new(k, 0);
    ev.reify = Some(Box::new(Reify {
        input,
        ..Default::default()
    }));
    let v = ev.delay(t, 0);
    let term = ev.quote(v, 0)?;
    Ok(Readback {
        term,
        ascriptions: ev.reify.unwrap().output,
        dictionaries: HashSet::new(),
    })
}

#[test]
fn bounded_natural_contraction_preserves_neutral_syntax() -> Step<()> {
    let mut k = Kernel::new(20_000);
    crate::lf_parse::Parser::new(
        "zero : nat = 0\n\
         fit : nat = mul (add 14 1) 0\n\
         left : nat = mul (add 15 1) 0\n\
         right : nat = mul 0 (add 15 1)\n\
         same : nat = mul (add 15 (add 0 1)) 0\n\
         ignore : (0 x : nat) -> nat = x => 0\n\
         unused : nat = ignore (add 15 1)",
    )?
    .run(&mut k, false)?;
    let zero = k.lookup("zero")?;
    let left = k.lookup("left")?;
    for limit in [None, Some(4)] {
        k.natural_width = limit;
        for name in ["left", "right", "fit", "unused"] {
            let t = k.lookup(name)?;
            let contracts = limit.is_none() || matches!(name, "fit" | "unused");
            assert_eq!(k.syntax_equal(t, zero)?, contracts);
            assert_eq!(k.equal(t, zero)?, contracts);
        }
        let same = k.lookup("same")?;
        assert!(k.syntax_equal(left, same)? && k.equal(left, same)?);
    }
    Ok(())
}

#[test]
fn conversion_checks_the_whole_spine() -> Step<()> {
    use crate::lf_parse::Parser;
    // The full substitution check fits the ordinary file budget.
    let mut k = Kernel::new(1_000_000);
    let domains = "int -> ".repeat(1024);
    let args = "0 ".repeat(1024);
    let src = format!(
        "f : int -> {domains}int -> int\n\
        p : int -> type\n\
        v : p (f -1 {args}2)\n\
        %check v : p (f -1 {args}(of_nat 2))\n\
        %norm f -1 {args}2 : int"
    );
    Parser::new(&src)?.run(&mut k, false)?;
    for (first, last) in [("1", "2"), ("-1", "3")] {
        let altered = format!("%check v : p (f {first} {args}{last})");
        let error = Parser::new(&altered)?.run(&mut k, false).unwrap_err();
        assert!(error.contains("type mismatch"));
    }
    Ok(())
}

#[test]
fn neutral_arguments_still_require_substitution() -> Step<()> {
    let mut k = Kernel::new(10_000);
    crate::lf_parse::Parser::new(
        "offer : (nat -> nat -> nat) & nat\n\
        other : (nat -> nat -> nat) & nat\n\
        original : nat = (fst offer) (add 1 2) 5\n\
        same : nat = (fst offer) 3 (add 2 3)\n\
        first : nat = (fst offer) 4 5\n\
        last : nat = (fst offer) 3 6\n\
        head : nat = (fst other) 3 5",
    )?
    .run(&mut k, false)?;
    let a = k.lookup("original")?;
    let b = k.lookup("same")?;
    for name in ["head", "first", "last"] {
        assert!(!k.syntax_equal(a, k.lookup(name)?)?);
    }
    let mut remaining = k.fuel;
    assert!(k.isolated(&mut remaining, |k| k.syntax_equal(a, b))?);
    let mut short = k.fuel - remaining - 1;
    assert!(k.isolated(&mut short, |k| k.syntax_equal(a, b)).is_err());
    assert_eq!(short, 0);
    Ok(())
}

#[test]
fn projected_cut_readback() {
    let mut k = Kernel::new(10_000);
    crate::lf_parse::Parser::new(
        "f : ((nat -o nat) & nat) -o nat -o (nat & (not nat & nat)) -o void =
          t x n => cut t (inl (counter x (fst (snd n))))",
    )
    .unwrap()
    .run(&mut k, false)
    .unwrap();
    let f = k.lookup("f").unwrap();
    // normal rechecks usage and the substitution baseline. Re-evaluate
    // the quoted syntax as well, including the two right projections.
    let quoted = k.normal(f, k.constant_type(f), true).unwrap();
    assert!(k.equal(f, quoted.term).unwrap());
}

#[test]
fn scoped_ascriptions() {
    let mut k = Kernel::new(20_000);
    // Both branches instantiate the same projection body, at different
    // types and depths. The second lambda also shadows the first b.
    crate::lf_parse::Parser::new(
        "p : type -> type = a => a & a\n\
        q : type -> type = a => p a + p a\n\
        project : (0 a : type) -> p a -o a = a x => snd x\n\
        choose : (0 a : type) -> q a -o a =
          a d => project a (cases d (x => x) (y => y))\n\
        reuse : (0 a b : type) -> (q b -o b) & (nat -> q a -o a) =
          a b => <choose b, b => choose a>",
    )
    .unwrap()
    .run(&mut k, false)
    .unwrap();
    let f = k.lookup("reuse").unwrap();
    let ty = k.constant_type(f);
    let first = k.normal(f, ty, true).unwrap();
    let hints = first
        .ascriptions
        .iter()
        .map(|(&x, &a)| (x, Some(a)))
        .collect();
    let mut second = readback(&mut k, first.term, hints).unwrap();
    assert_eq!(k.render_normal(&first, 128), k.render_normal(&second, 128));
    k.judgment(
        second.term,
        ty,
        true,
        &mut Annotations::Recheck(&mut second),
    )
    .unwrap();
    // Dropping a required type or proposing an unrelated one must fail.
    assert!(k.check_closed(first.term, ty, true).is_err());
    let mut bad = first;
    *bad.ascriptions.values_mut().next().unwrap() = super::NAT;
    assert!(k
        .judgment(bad.term, ty, true, &mut Annotations::Recheck(&mut bad))
        .is_err());
}

#[test]
fn shared_argument_under_different_environments() -> Result<(), String> {
    // Walking this operand alone would consume the entire comparison
    // budget. Its free variables, if any, decide whether we can skip it.
    let size = 64;
    let operand = format!("{}1{}", "add 1 (".repeat(size), ")".repeat(size));
    let mut k = Kernel::new(100_000);
    crate::lf_parse::Parser::new(&format!(
        "p : nat -> type\n\
        big : nat = {operand}\n\
        plain : type = p big\n\
        via : nat -> type = x => p big\n\
        scoped : type = via 1\n\
        family : (0 t : nat -> type) -> type\n\
        uses : nat -> type = x => family (y => p (add x y))\n\
        left : type = uses 0\n\
        right : type = uses 1"
    ))?
    .run(&mut k, false)?;
    assert!(!k.equal(k.lookup("left")?, k.lookup("right")?)?);
    k.fuel = size;
    assert!(k.equal(k.lookup("plain")?, k.lookup("scoped")?)?);
    Ok(())
}

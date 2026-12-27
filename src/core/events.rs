//! Version 2 uses fixed-width derivations for a mixed telescope of objects, types,
//! natural indices and erased motives.
//! The checked source supplies the goal and the types of constants. The DAG
//! supplies syntax only. No LF proof-term checker runs to justify a v2 event.
//! The separate v3 route projects kernel-checked bindings and query patterns.
//!
//! A row is (rule, code, environment, type, left, right, footprint).
//! Addresses start at one, with zero denoting absence. Code points into the
//! canonical evidence DAG. Other references point into the earlier rows.
//! A shared piece of syntax still produces one derivation per occurrence.

use super::{evidence, Binder, Id, Kernel, Modules, Node, Parser, Qty, Signature, TYPE};
use crate::lf::{INT, NAT};
use crate::number::Word;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::{self, Write};

#[path = "linked_events.rs"]
mod linked;

const HEADER: &str = "NO-EVENTS-2\n";
const LINEAR: usize = 1;
const MANY: usize = 2;

fn grade(q: Qty) -> usize {
    match q {
        Qty::Zero => 0,
        Qty::One => LINEAR,
        Qty::Many => MANY,
    }
}

// A de Bruijn index of i crosses exactly i intervening binders.
fn lookup<T>(scope: &[T], i: usize) -> Result<(&T, &[T]), String> {
    let at = scope
        .len()
        .checked_sub(i.saturating_add(1))
        .ok_or("unbound variable")?;
    Ok((&scope[at], &scope[at + 1..]))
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

    // A zero width field denotes the original unary kind. This is
    // derived from the declaration and compared with any supplied row.
    fn all_motive(arity: usize, body: usize) -> Self {
        Self::type_node("mall", body, if arity == 1 { 0 } else { arity + 1 })
    }

    fn arity(self) -> usize {
        if self.right == 0 {
            1
        } else {
            self.right - 1
        }
    }
}

// Scope is ordered from outermost to innermost. A raw LF index
// counts every role, but a reference within a type counts just
// the binders of its own role.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Object,
    Type,
    Natural,
    Motive(usize),
    // Only a generated eliminator can erase its subject in motive
    // applications and its own direct recursive fields in an algebra.
    CaseMotive { family: Id, arity: usize },
}

// All arities share one de Bruijn namespace. An object binder
// changes raw LF indices but does not shift any of the three sorts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Type,
    Natural,
    Motive,
}

impl Role {
    fn sort(self) -> Option<Sort> {
        match self {
            Self::Object => None,
            Self::Natural => Some(Sort::Natural),
            Self::Type => Some(Sort::Type),
            Self::Motive(_) | Self::CaseMotive { .. } => Some(Sort::Motive),
        }
    }
}

// A simultaneous map between two telescopes. Keep crosses a binder
// on both sides. Insert crosses one only in the result. Remove passes
// a supplied argument, or fails on use if we require independence.
#[derive(Clone, Copy)]
enum Change {
    Keep,
    Insert,
    Remove(Option<usize>),
}

type Changes = Vec<(Sort, Change)>;

// Signature validation visits even unreachable declarations. Only a
// derivation tied to the canonical graph can emit or consume event rows.
struct Trace<'a> {
    graph: &'a evidence::Graph,
    index_cases: HashSet<Id>,
    stream: &'a mut dyn Write,
}

struct Machine<'a> {
    k: &'a mut Kernel,
    trace: Option<Trace<'a>>,
    plain: bool,
    // Builtins have dedicated index syntax. A qualified declaration
    // with the same short name has a different kernel identity.
    add: Id,
    mul: Id,
    rows: Vec<Row>,
    // Immutable types, indices and usage lists are interned. The active stack
    // contains the exact bind rows that a de Bruijn index can address.
    shared: HashMap<Row, usize>,
    types: HashMap<Id, usize>,
    values: HashMap<usize, Word>,
    sizes: Vec<(u32, u32)>,
    stack: Vec<usize>,
}

impl<'a> Machine<'a> {
    fn new(k: &'a mut Kernel, trace: Option<Trace<'a>>, plain: bool) -> Result<Self, String> {
        Ok(Self {
            add: k.lookup("add")?,
            mul: k.lookup("mul")?,
            k,
            trace,
            plain,
            rows: vec![Row::default()],
            shared: HashMap::new(),
            types: HashMap::new(),
            values: HashMap::new(),
            sizes: vec![(0, 0)],
            stack: Vec::new(),
        })
    }

    // Execute one deterministic transition. Validate the supplied stream
    // online, before making this row addressable by subsequent transitions.
    fn step(&mut self, r: Row) -> Result<usize, String> {
        self.k.tick()?;
        let id = self.rows.len();
        // A shared type can grow at each instantiation. Bound its
        // expanded shape before subsequent substitutions traverse it.
        let shape = match r.rule {
            "atom" | "tvar" | "nlit" | "nvar" => (1, 1),
            "all" | "npi" | "mall" => {
                let (n, d) = self.sizes[r.left];
                (n + 1, d + 1)
            }
            "arrow" | "with" | "sum" | "fiber" | "nadd" | "nmul" | "mref" => {
                // A motive's left field is its rank. The preceding
                // argument spine, if any, occupies the type field.
                let prior = if r.rule == "mref" { r.ty } else { r.left };
                let (n, d) = self.sizes[prior];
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
        // Keep the structural rows even when both children are ground.
        // Only conversion uses the cached value. Neutral arithmetic
        // retains the operator and the exact order of its arguments.
        if matches!(r.rule, "nadd" | "nmul") {
            if let (Some(&left), Some(&right)) =
                (self.values.get(&r.left), self.values.get(&r.right))
            {
                let mut n = left;
                if r.rule == "nadd" {
                    self.k.pool.add(&mut n, right);
                } else {
                    self.k.pool.mul(&mut n, right);
                }
                if !self.k.pool.fits_bits(n, 256) {
                    return Err("natural index overflow".into());
                }
                self.values.insert(id, n);
            }
        }
        self.sizes.push(shape);
        if let Some(trace) = &mut self.trace {
            writeln!(
                trace.stream,
                "{} {} {} {} {} {} {}",
                r.rule, r.code, r.env, r.ty, r.left, r.right, r.uses
            )
            .map_err(|_| format!("expected {} at event {}", r.rule, id))?;
        }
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

    fn address(&self, id: Id) -> Option<usize> {
        // Source-only validation can use arena identities. A public
        // derivation must use the canonical graph's addresses.
        match &self.trace {
            Some(trace) => trace.graph.index(id).map(|i| i + 1),
            None => Some(id + 1),
        }
    }

    fn code(&self, id: Id) -> Result<usize, String> {
        self.address(id)
            .ok_or_else(|| "missing LF code address".into())
    }

    // Conversion changes only the closed subexpressions of indices.
    // Footprints and graph addresses still use the original syntax.
    fn equal(&mut self, x: usize, y: usize) -> Result<bool, String> {
        if x == y {
            return Ok(true);
        }
        self.k.tick()?;
        if let (Some(a), Some(b)) = (self.values.get(&x), self.values.get(&y)) {
            return Ok(a == b);
        }
        let (a, b) = (self.rows[x], self.rows[y]);
        if a.rule != b.rule || a.code != b.code {
            return Ok(false);
        }
        if a.rule == "mref" {
            return Ok(a.left == b.left
                && self.equal(a.ty, b.ty)?
                && self.equal(a.right, b.right)?);
        }
        if a.ty != b.ty {
            return Ok(false);
        }
        match a.rule {
            "all" | "npi" | "mall" => Ok(a.right == b.right && self.equal(a.left, b.left)?),
            "arrow" | "with" | "sum" | "fiber" | "nadd" | "nmul" => {
                Ok(self.equal(a.left, b.left)? && self.equal(a.right, b.right)?)
            }
            _ => Ok(false),
        }
    }

    fn role(&self, row: usize) -> Role {
        match self.rows[row].rule {
            "tbind" => Role::Type,
            "nbind" => Role::Natural,
            "mbind" => Role::Motive(self.rows[self.rows[row].ty].arity()),
            _ => Role::Object,
        }
    }

    fn scope(&self) -> Vec<Role> {
        self.stack.iter().map(|&i| self.role(i)).collect()
    }

    fn rank(scope: &[Role], index: usize, want: Role) -> Result<usize, String> {
        let (&role, inner) = lookup(scope, index)?;
        if role != want {
            return Err("wrong binder role".into());
        }
        Ok(inner.iter().filter(|&&r| r == want).count())
    }

    fn operation(&self, part: Id) -> Result<(&'static str, Id), &'static str> {
        let Node::App(op, x) = self.k.node(part) else {
            return Err("expected a binary index operation");
        };
        if op == self.add {
            Ok(("nadd", x))
        } else if op == self.mul {
            Ok(("nmul", x))
        } else {
            Err("unsupported index operation")
        }
    }

    fn natural(&mut self, id: Id, scope: &[Role]) -> Result<usize, String> {
        self.index(id, scope, 0, &mut BTreeSet::new())
    }

    // Walk each occurrence before interning its shape. Two edges to the
    // same arithmetic subtree still read its linear binders twice.
    fn index(
        &mut self,
        id: Id,
        scope: &[Role],
        demand: usize,
        reads: &mut BTreeSet<usize>,
    ) -> Result<usize, String> {
        self.k.tick()?;
        let r = match self.k.node(id) {
            Node::Var(i) => {
                let rank = Self::rank(scope, i, Role::Natural)?;
                if demand != 0 {
                    let binder = *lookup(&self.stack, i)?.0;
                    match self.rows[binder].right {
                        MANY => {}
                        LINEAR if demand == LINEAR && reads.insert(binder) => {}
                        _ => return Err("unavailable natural index".into()),
                    }
                }
                Row::type_node("nvar", rank, 0)
            }
            Node::Num(n) if !self.k.pool.negative(n) && self.k.pool.fits_bits(n, 256) => {
                let row = self.share(Row {
                    rule: "nlit",
                    code: self.code(id)?,
                    ..Row::default()
                })?;
                self.values.insert(row, n);
                return Ok(row);
            }
            Node::App(part, y) => {
                let (rule, x) = self.operation(part)?;
                Row::type_node(
                    rule,
                    self.index(x, scope, demand, reads)?,
                    self.index(y, scope, demand, reads)?,
                )
            }
            _ => return Err("unsupported natural index".into()),
        };
        self.share(r)
    }

    // A kind has only first-order parameters. In a data signature,
    // check even an unused family or object against the event fragment.
    fn parameter(k: &Kernel, kind: Id) -> Option<(Id, Id)> {
        match k.node(kind) {
            Node::Pi(Qty::Many, NAT, body, Binder::Arrow) => Some((NAT, body)),
            Node::Pi(Qty::Zero, TYPE, body, Binder::Arrow) => Some((TYPE, body)),
            _ => None,
        }
    }

    fn declaration(&mut self, id: Id) -> Result<(), String> {
        let ty = self.k.constant_type(id);
        let mut kind = ty;
        while let Some((_, body)) = Self::parameter(self.k, kind) {
            self.k.tick()?;
            kind = body;
        }
        if kind != TYPE {
            self.ty(ty)?;
        }
        Ok(())
    }

    // An ordinary motive quantifies over all its declared indices.
    // A projected eliminator additionally takes an erased subject.
    fn family(&mut self, mut id: Id, scope: &mut Vec<Role>) -> Result<usize, String> {
        let mut args = Vec::new();
        while let Node::App(f, x) = self.k.node(id) {
            self.k.tick()?;
            args.push(x);
            id = f;
        }
        if let Node::Var(i) = self.k.node(id) {
            let (role, inner) = lookup(scope, i)?;
            // The spine was collected right to left. Only applications
            // from the generated signature may drop the subject.
            let indices = match (role, args.as_slice()) {
                (Role::Motive(arity), indices) if indices.len() == *arity => indices,
                (Role::CaseMotive { arity, .. }, [_, rest @ ..]) if rest.len() == *arity => rest,
                _ => return Err("expected a saturated motive application".into()),
            };
            let rank = inner
                .iter()
                .filter(|r| r.sort() == Some(Sort::Motive))
                .count();
            if indices.is_empty() {
                return self.share(Row::type_node("mref", rank, 0));
            }
            let mut prior = 0;
            for &argument in indices.iter().rev() {
                let index = self.natural(argument, scope)?;
                prior = self.share(Row {
                    ty: prior,
                    ..Row::type_node("mref", rank, index)
                })?;
            }
            return Ok(prior);
        }
        if self.k.rigid_head(id) != Some(id) {
            return Err("expected an opaque family".into());
        }
        let code = self.code(id)?;
        let mut kind = self.k.constant_type(id);
        let mut prefix = 0;
        for arg in args.into_iter().rev() {
            let (dom, cod) = Self::parameter(self.k, kind).ok_or("unsupported family parameter")?;
            let actual = if dom == NAT {
                self.natural(arg, scope)?
            } else {
                self.read_type(arg, scope)?
            };
            prefix = self.share(Row {
                code,
                ..Row::type_node("fiber", prefix, actual)
            })?;
            kind = cod;
        }
        if kind != TYPE {
            return Err("unsaturated family".into());
        }
        Ok(prefix)
    }

    fn ty(&mut self, id: Id) -> Result<usize, String> {
        let mut scope = if self.k.fixed_under(id, 0) {
            Vec::new()
        } else {
            self.scope()
        };
        self.read_type(id, &mut scope)
    }

    // Closed families and their argument trees can be shared across
    // occurrences. An open node may have a different role in each scope.
    fn read_type(&mut self, id: Id, scope: &mut Vec<Role>) -> Result<usize, String> {
        if let Some(&ty) = self.types.get(&id) {
            return Ok(ty);
        }
        self.k.tick()?;
        let result = self.reify_type(id, scope)?;
        // A generated algebra may contain erased children. Do not let
        // its privileged reading license the same syntax in user types.
        if !matches!(scope.first(), Some(Role::CaseMotive { .. })) && self.k.fixed_under(id, 0) {
            self.types.insert(id, result);
        }
        Ok(result)
    }

    fn reify_type(&mut self, id: Id, scope: &mut Vec<Role>) -> Result<usize, String> {
        let r = match self.k.node(id) {
            Node::Const if self.k.constant_type(id) == TYPE && self.k.rigid_head(id).is_some() => {
                Row {
                    rule: "atom",
                    code: self.code(id)?,
                    ..Row::default()
                }
            }
            Node::Var(i) => Row::type_node("tvar", Self::rank(scope, i, Role::Type)?, 0),
            Node::App(..) => return self.family(id, scope),
            Node::Pi(q, a, b, visibility) => {
                if (visibility == Binder::Implicit && q != Qty::Zero)
                    || (visibility == Binder::Arrow && q == Qty::Zero)
                {
                    return Err("unsupported event binder grade and visibility".into());
                }
                let (role, domain) = match (a, q) {
                    (TYPE, Qty::Zero) => (Role::Type, 0),
                    (NAT, _) => (Role::Natural, 0),
                    (_, Qty::Zero) if matches!(self.k.node(a), Node::Pi(..)) => {
                        let mut kind = a;
                        let mut arity = 0;
                        while let Node::Pi(Qty::Many, NAT, rest, Binder::Arrow) = self.k.node(kind)
                        {
                            self.k.tick()?;
                            arity += 1;
                            kind = rest;
                        }
                        if kind != TYPE {
                            return Err("motive parameters must all be natural indices".into());
                        }
                        (Role::Motive(arity), 0)
                    }
                    _ => {
                        // The two builtins occupy reserved slots. Only
                        // a source-declared, named object domain in an
                        // ordinary signature can use this separate rule.
                        if q == Qty::Zero
                            && !(self.plain
                                && matches!(visibility, Binder::Named(_))
                                && a != INT
                                && matches!(self.k.node(a), Node::Const)
                                && self.k.rigid_head(a) == Some(a)
                                && self.k.constant_type(a) == TYPE)
                            && !matches!(
                                (scope.first(), visibility),
                                (Some(Role::CaseMotive { family, .. }), Binder::Named(_))
                                    if self.k.rigid_head(a) == Some(*family)
                            )
                        {
                            return Err("unsupported erased object binder".into());
                        }
                        (Role::Object, self.read_type(a, scope)?)
                    }
                };
                scope.push(role);
                let body = self.read_type(b, scope)?;
                scope.pop();
                match role {
                    Role::Type => Row::type_node("all", body, 0),
                    Role::Motive(n) | Role::CaseMotive { arity: n, .. } => Row::all_motive(n, body),
                    Role::Natural => Self::pi(grade(q), body),
                    Role::Object => Row {
                        ty: grade(q),
                        ..Row::type_node("arrow", domain, body)
                    },
                }
            }
            Node::With(a, b) => {
                Row::type_node("with", self.read_type(a, scope)?, self.read_type(b, scope)?)
            }
            Node::Not(p) => {
                let Node::With(l, r) = self.k.node(p) else {
                    return Err("expected an additive sum".into());
                };
                let (Node::Not(a), Node::Not(b)) = (self.k.node(l), self.k.node(r)) else {
                    return Err("expected sum components".into());
                };
                Row::type_node("sum", self.read_type(a, scope)?, self.read_type(b, scope)?)
            }
            _ => return Err("type outside LF event fragment".into()),
        };
        self.share(r)
    }

    fn pi(q: usize, body: usize) -> Row {
        Row {
            ty: q,
            ..Row::type_node("npi", body, 0)
        }
    }

    fn is_nat(&self, ty: usize) -> bool {
        let t = self.rows[ty];
        t.rule == "atom" && self.address(NAT) == Some(t.code)
    }

    // Map a dense de Bruijn index through a mixed telescope change.
    // The replacement is lifted through all intervening binders, even
    // those whose role differs from the variable being replaced.
    fn variable(&mut self, mut r: Row, role: Sort, changes: &mut Changes) -> Result<usize, String> {
        let mut crossed = 0;
        for (pos, &(sort, change)) in changes.iter().enumerate().rev() {
            if sort != role {
                continue;
            }
            match change {
                Change::Insert => crossed += 1,
                Change::Keep if r.left == 0 => break,
                Change::Remove(arg) if r.left == 0 => {
                    let arg = arg.ok_or("application requires a natural index")?;
                    // Removed binders are simultaneous arguments. Only
                    // those present in the target shift this replacement.
                    let mut lift: Changes = changes[pos + 1..]
                        .iter()
                        .filter(|(_, change)| !matches!(change, Change::Remove(_)))
                        .map(|&(s, _)| (s, Change::Insert))
                        .collect();
                    if role == Sort::Motive {
                        // The head of the chain is the innermost natural.
                        // Install all arguments simultaneously in binder
                        // order, lifting only the motive's free variables.
                        let start = lift.len();
                        let mut head = r;
                        while head.right != 0 {
                            lift.push((Sort::Natural, Change::Remove(Some(head.right))));
                            head = self.rows[head.ty];
                        }
                        lift[start..].reverse();
                    }
                    return self.change(arg, &mut lift);
                }
                Change::Keep => {
                    r.left -= 1;
                    crossed += 1;
                }
                Change::Remove(_) => r.left -= 1,
            }
        }
        r.left += crossed;
        if role == Sort::Motive {
            r.ty = self.change(r.ty, changes)?;
            r.right = self.change(r.right, changes)?;
        }
        self.share(r)
    }

    fn under(
        &mut self,
        body: usize,
        changes: &mut Changes,
        role: Sort,
        how: Change,
    ) -> Result<usize, String> {
        changes.push((role, how));
        let result = self.change(body, changes);
        changes.pop();
        result
    }

    fn change(&mut self, ty: usize, changes: &mut Changes) -> Result<usize, String> {
        if changes.is_empty() || ty == 0 {
            return Ok(ty);
        }
        self.k.tick()?;
        let mut r = self.rows[ty];
        match r.rule {
            "nlit" | "atom" => return Ok(ty),
            "tvar" => return self.variable(r, Sort::Type, changes),
            "nvar" => return self.variable(r, Sort::Natural, changes),
            "mref" => return self.variable(r, Sort::Motive, changes),
            "all" => r.left = self.under(r.left, changes, Sort::Type, Change::Keep)?,
            "mall" => r.left = self.under(r.left, changes, Sort::Motive, Change::Keep)?,
            "npi" => r.left = self.under(r.left, changes, Sort::Natural, Change::Keep)?,
            "arrow" | "with" | "sum" | "fiber" | "nadd" | "nmul" => {
                r.left = self.change(r.left, changes)?;
                // When a type parameter specializes to nat, the former
                // object binder becomes a natural one. Preserve every
                // free index in the codomain across this new binder.
                if r.rule == "arrow" && self.is_nat(r.left) {
                    let b = self.under(r.right, changes, Sort::Natural, Change::Insert)?;
                    return self.share(Self::pi(r.ty, b));
                }
                r.right = self.change(r.right, changes)?;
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
        let row = if self.is_nat(domain) {
            let b = self.change(goal, &mut vec![(Sort::Natural, Change::Insert)])?;
            Self::pi(LINEAR, b)
        } else {
            Row {
                ty: LINEAR,
                ..Row::type_node("arrow", domain, goal)
            }
        };
        let ty = self.share(row)?;
        let child = self.term(id, Some(ty))?;
        // The premise can synthesize a convertible but different type.
        // Retain both the demanded arrow and the actual derivation.
        let premise = self.rows[child];
        self.step(Row {
            rule: "handler",
            code: premise.code,
            env: premise.env,
            ty,
            left: child,
            right: 0,
            uses: premise.uses,
        })
    }

    fn argument(&mut self, id: Id, demand: usize) -> Result<usize, String> {
        let mut reads = BTreeSet::new();
        let index = self.index(id, &self.scope(), demand, &mut reads)?;
        let binder = match self.k.node(id) {
            Node::Var(i) => *lookup(&self.stack, i)?.0,
            _ => 0,
        };
        // Emit after the complete index, oldest first, so the newest
        // binder heads the canonical usage list.
        let mut uses = 0;
        for read in reads {
            uses = self.cons(read, uses)?;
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

    // close_data checked the complete eliminator and the canonical graph
    // fixes its original type. Project just the motive, keeping every
    // constructor field and the actual index at each method result
    // or induction hypothesis. The generated type supplies all grades.
    fn index_case(&mut self, id: Id) -> Result<usize, String> {
        let Node::Pi(Qty::Zero, mut motive, body, _) = self.k.node(self.k.constant_type(id)) else {
            return Err("expected a generated case motive".into());
        };
        let mut arity = 0;
        while let Node::Pi(Qty::Zero, NAT, rest, _) = self.k.node(motive) {
            self.k.tick()?;
            arity += 1;
            motive = rest;
        }
        let Node::Pi(Qty::Zero, subject, TYPE, _) = self.k.node(motive) else {
            return Err("case motive requires natural indices".into());
        };
        let family = self
            .k
            .rigid_head(subject)
            .ok_or("expected a data subject")?;
        let ty = self.read_type(body, &mut vec![Role::CaseMotive { family, arity }])?;
        self.share(Row::all_motive(arity, ty))
    }

    fn is_index_case(&self, id: Id) -> bool {
        self.trace
            .as_ref()
            .is_some_and(|t| t.index_cases.contains(&id))
    }

    fn motive(&mut self, mut id: Id, arity: usize, subject: bool) -> Result<usize, String> {
        let mut scope = self.scope();
        for _ in 0..arity {
            self.k.tick()?;
            let Node::Lam(_, body) = self.k.node(id) else {
                return Err("expected a natural-indexed type abstraction".into());
            };
            scope.push(Role::Natural);
            id = body;
        }
        if subject {
            self.k.tick()?;
            let Node::Lam(_, body) = self.k.node(id) else {
                return Err("case motive requires a subject".into());
            };
            // Preserve the lexical position of the subject. No object
            // can be read as a type, natural index or motive.
            scope.push(Role::Object);
            id = body;
        }
        self.read_type(id, &mut scope)
    }

    fn term(&mut self, id: Id, want: Option<usize>) -> Result<usize, String> {
        self.occurrence(id, want, true)
    }

    // An erased neutral retains its entire typed derivation at the
    // original lexical scope, including erased and reused variables.
    fn occurrence(&mut self, id: Id, want: Option<usize>, live: bool) -> Result<usize, String> {
        self.k.tick()?;
        if !live
            && !matches!(
                self.k.node(id),
                Node::Const | Node::Var(_) | Node::App(..) | Node::Proj(..)
            )
        {
            return Err("expected a neutral erased object argument".into());
        }
        let code = self.code(id)?;
        let env = self.stack.last().copied().unwrap_or(0);
        let expected = self.rows[want.unwrap_or(0)];
        let (rule, ty, left, right, uses) = match self.k.node(id) {
            Node::Const => {
                if self.is_index_case(id) {
                    return Err("case operator requires a direct motive argument".into());
                }
                if id == self.add || id == self.mul {
                    return Err("arithmetic is supported only in index expressions".into());
                }
                let ty = self.ty(self.k.constant_type(id))?;
                ("const", ty, 0, 0, 0)
            }
            Node::Num(n) if !self.k.pool.negative(n) && self.k.pool.fits_bits(n, 256) => {
                ("num", self.ty(NAT)?, 0, 0, 0)
            }
            Node::Var(i) => {
                let (&binder, inner) = lookup(&self.stack, i)?;
                let b = self.rows[binder];
                let ty = match self.role(binder) {
                    Role::Natural if live && b.right != 0 => self.ty(NAT)?,
                    Role::Object if !live || b.right != 0 => {
                        let mut lift = inner
                            .iter()
                            .filter_map(|&i| self.role(i).sort())
                            .map(|sort| (sort, Change::Insert))
                            .collect();
                        self.change(b.left, &mut lift)?
                    }
                    _ => return Err("erased binder used as an object".into()),
                };
                let uses = if live && b.right == LINEAR {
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
                    "mall" => ("mbind", "mintro", 0, expected.left),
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
                // The projected head is available only as the direct
                // function of its motive application, never as a value.
                let subject = self.is_index_case(f);
                let left = if subject {
                    self.k.tick()?;
                    let ty = self.index_case(f)?;
                    self.step(Row {
                        rule: "const",
                        code: self.code(f)?,
                        env,
                        ty,
                        ..Row::default()
                    })?
                } else {
                    self.occurrence(f, None, live)?
                };
                let arrow = self.rows[self.rows[left].ty];
                if !live && arrow.rule != "arrow" {
                    return Err("expected an ordinary application in erased evidence".into());
                }
                if matches!(arrow.rule, "all" | "mall") {
                    let (rule, role, right) = if arrow.rule == "all" {
                        ("inst", Sort::Type, self.ty(x)?)
                    } else {
                        (
                            "minst",
                            Sort::Motive,
                            self.motive(x, arrow.arity(), subject)?,
                        )
                    };
                    let result =
                        self.change(arrow.left, &mut vec![(role, Change::Remove(Some(right)))])?;
                    (rule, result, left, right, self.rows[left].uses)
                } else if arrow.rule == "npi"
                    && (arrow.ty == 0
                        || matches!(self.k.node(x), Node::Num(_) | Node::Var(_))
                        || matches!(self.k.node(x), Node::App(part, _) if self.operation(part).is_ok()))
                {
                    let right = self.argument(x, arrow.ty)?;
                    let arg = self.rows[right].left;
                    let result = self.change(
                        arrow.left,
                        &mut vec![(Sort::Natural, Change::Remove(Some(arg)))],
                    )?;
                    let uses = self.merge(self.rows[left].uses, self.rows[right].uses)?;
                    ("napp", result, left, right, uses)
                } else {
                    // An ordinary natural computation may supply a
                    // function argument if its result type is independent
                    // of the missing index. Remove checks this condition.
                    let (right, result) = match arrow.rule {
                        "arrow" => (
                            self.occurrence(x, Some(arrow.left), live && arrow.ty != 0)?,
                            arrow.right,
                        ),
                        "npi" => {
                            let nat = self.ty(NAT)?;
                            let arg = self.term(x, Some(nat))?;
                            let result = self.change(
                                arrow.left,
                                &mut vec![(Sort::Natural, Change::Remove(None))],
                            )?;
                            (arg, result)
                        }
                        _ => return Err("application expects an arrow".into()),
                    };
                    let arg = self.rows[right].uses;
                    if arrow.ty != LINEAR && arg != 0 {
                        return Err("nonlinear argument captures a linear variable".into());
                    }
                    let uses = self.merge(self.rows[left].uses, arg)?;
                    ("app", result, left, right, uses)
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
                let left = self.occurrence(pair, None, live)?;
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
        if let Some(t) = want {
            if !self.equal(t, ty)? {
                return Err("wrong event result type".into());
            }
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

// A singleton uses the linked grammar if any source product needs a
// braced object, an erased callback or a family outside the v2 grammar.
// Even a natural or type slot must have the exact v2 grade and visibility.
// Selection never inspects the supplied graph, rows or chosen proof.
fn linked_roles(k: &mut Kernel, declarations: &[Id], goal: Id) -> Result<bool, String> {
    let mut todo = vec![goal];
    for &id in declarations {
        todo.push(k.constant_type(id));
    }
    while let Some(mut node) = todo.pop() {
        let mut ordinary_kind = true;
        k.tick()?;
        while let Node::Pi(q, a, b, vis) = k.node(node) {
            k.tick()?;
            let hidden = vis == Binder::Implicit && !(q == Qty::Zero && a == NAT);
            let callback = matches!(vis, Binder::Named(_))
                && q == Qty::Zero
                && matches!(k.node(a), Node::Pi(..));
            // Follow each domain's result once. A type parameter or a
            // motive ends in type and is not an object argument.
            let mut end = a;
            while let Node::Pi(_, _, rest, _) = k.node(end) {
                k.tick()?;
                end = rest;
            }
            if end != TYPE && (hidden || callback) {
                return Ok(true);
            }
            ordinary_kind &= Machine::parameter(k, node).is_some();
            todo.push(a);
            node = b;
        }
        match k.node(node) {
            Node::Type if !ordinary_kind => return Ok(true),
            Node::App(f, x) => todo.extend([f, x]),
            Node::Lam(_, body) => todo.push(body),
            _ => (),
        }
    }
    Ok(false)
}

// Definitions are outside the opaque v2 prefix, even if their
// declaration is unused. A single v2 goal keeps its own grammar.
fn linked_source(parser: &Parser) -> bool {
    let mut binding = false;
    for token in &parser.tokens {
        match token.text.as_str() {
            "%synth" if !binding => binding = true,
            "%synth" | "%query" | "%check" => return true,
            "=" if !binding => return true,
            _ => (),
        }
    }
    false
}

pub fn run(
    modules: &Modules,
    source: &str,
    dag: &str,
    events: Option<&str>,
    budget: usize,
) -> Result<String, String> {
    let mut parser = Parser::new(source)?;
    if linked_source(&parser) {
        return linked::run(modules, parser, source, dag, events, budget);
    }
    let data = parser.tokens.iter().any(|t| t.text == "%data");
    if data && parser.tokens[0].is_module_directive() {
        return Err("event data declarations require a self-contained signature".into());
    }
    let mut k = Kernel::new(budget);
    modules.prepare(&mut parser, &mut k)?;
    let plain = !data && !parser.tokens[0].is_module_directive();
    let mut declarations = Vec::new();
    let (name, goal) = parser.read_synthesis_goal(
        &mut k,
        Signature::Opaque,
        (data || plain).then_some(&mut declarations),
    )?;
    if plain && linked_roles(&mut k, &declarations, goal)? {
        // Re-read the explicit source with the unspent allowance. This
        // also checks unused declarations and forbids hidden insertion.
        return linked::run(
            modules,
            Parser::new(source)?,
            source,
            dag,
            events,
            k.remaining_steps(),
        );
    }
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
    let mut stream = match events {
        Some(s) => Stream::Check(s.strip_prefix(HEADER).ok_or("expected LF event table")?),
        None => Stream::Emit(HEADER.into()),
    };
    // A data block may introduce unused constructors. Check their whole
    // telescope and the generated ordinary case handler using the same
    // type rules as a reached declaration, without adding evidence roots.
    let mut index_cases = HashSet::new();
    if data {
        let mut signature = Machine::new(&mut k, None, false)?;
        for id in declarations {
            signature.declaration(id)?;
        }
        for &id in parser.objects() {
            let info = signature.k.constructor(id)?;
            signature.ty(signature.k.constant_type(id))?;
            if info.position == 0 {
                let [ordinary, dependent, induction] = info.cases;
                signature.ty(signature.k.constant_type(ordinary))?;
                for op in [dependent, induction] {
                    if graph.index(op).is_some() {
                        // Admission is by the generated declaration identity,
                        // never by a name suffix or the shape of a user global.
                        signature.index_case(op)?;
                        index_cases.insert(op);
                    }
                }
            }
        }
    }
    let mut machine = Machine::new(
        &mut k,
        Some(Trace {
            graph: &graph,
            index_cases,
            stream: &mut stream,
        }),
        plain,
    )?;
    let target = machine.ty(goal)?;
    machine.step(Row {
        rule: "goal",
        ty: target,
        ..Row::default()
    })?;
    let result = machine.term(term, Some(target))?;
    if machine.rows[result].uses != 0 {
        return Err("unconsumed linear footprint".into());
    }
    match stream {
        Stream::Emit(text) => Ok(text),
        Stream::Check("") => Ok(format!("verified {result} events, width 7\n")),
        Stream::Check(_) => Err("extra event material".into()),
    }
}

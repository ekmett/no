//! Computed source arguments require an assignment of the original arithmetic
//! variables. Replay evaluates every source definition in first-use order.
use super::{builtin, HashMap, HeadIndex, Id, Kernel, Node, Program, Query, Term, Word};
use crate::anf;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
mod implicit;

#[derive(Clone, Copy)]
pub(super) struct Value {
    number: Word,
    // A signed LF value cannot narrow back to nat, even if nonnegative.
    pub(super) signed: bool,
}

impl Value {
    fn literal(self) -> Term {
        if self.signed {
            Term::Integer(self.number)
        } else {
            Term::Num(self.number)
        }
    }

    fn widen(self, k: &Kernel) -> Option<Self> {
        (!self.signed && !k.pool.negative(self.number)).then_some(Self {
            signed: true,
            ..self
        })
    }

    fn binary(k: &mut Kernel, name: &str, a: Self, b: Self) -> Option<Self> {
        let op = anf::arithmetic(name, 2)?;
        Some(Self {
            number: anf::eval(&mut k.pool, op, a.number, b.number)?,
            signed: anf::signed_result(name, 2, a.signed || b.signed),
        })
    }

    pub(super) fn matches(self, k: &mut Kernel, term: Id) -> Result<bool, String> {
        Ok(scalar(k, term)?
            .is_some_and(|actual| actual.number == self.number && (!self.signed || actual.signed)))
    }
}

pub(super) fn numeral(k: &mut Kernel, id: Id) -> Result<Option<Id>, String> {
    let value = k.whnf(id)?;
    Ok(matches!(k.node(value), Node::Num(_) | Node::Integer(_)).then_some(value))
}

fn scalar(k: &mut Kernel, id: Id) -> Result<Option<Value>, String> {
    let Some(value) = numeral(k, id)? else {
        return Ok(None);
    };
    Ok(match k.node(value) {
        Node::Num(number) => Some(Value {
            number,
            signed: false,
        }),
        Node::Integer(number) => Some(Value {
            number,
            signed: true,
        }),
        _ => None,
    })
}

fn closed(k: &mut Kernel, decl: Id) -> Result<Option<Value>, String> {
    if !matches!(
        k.whnf(k.constant_type(decl))?,
        crate::lf::NAT | crate::lf::INT
    ) {
        return Ok(None);
    }
    scalar(k, decl)
}

fn resolve(
    k: &mut Kernel,
    values: &mut HashMap<Id, Option<Value>>,
    decl: Id,
) -> Result<Option<Value>, String> {
    if let Some(&v) = values.get(&decl) {
        return Ok(v);
    }
    let value = closed(k, decl)?;
    values.insert(decl, value);
    Ok(value)
}

pub(super) type Applications = BTreeMap<Id, (Id, Option<Value>, bool)>;

// Only evaluate arithmetic demanded by an applied scalar. Query terms
// still have source operators. A checked clause already has ANF wires.
struct Reader<'a> {
    nodes: &'a [Term],
    scope: &'a super::Scope,
    setup: &'a [Id],
    known: HashMap<Id, Option<Value>>,
    definitions: HashMap<Id, Id>,
    memo: HashMap<Id, Option<Value>>,
    results: Applications,
}

impl Reader<'_> {
    fn read(&mut self, k: &mut Kernel, slot: Id, depth: usize) -> Result<Option<Value>, String> {
        k.tick()?;
        // Only a checked clause can refer to an ANF temporary. Index its
        // definitions once, on the first such demand. A genuine input
        // variable has no defining operation and remains unknown.
        if matches!(self.nodes[slot], Term::Free) {
            for &goal in std::mem::take(&mut self.setup) {
                k.tick()?;
                if let Term::Define(out, rhs) = self.nodes[goal] {
                    self.definitions.insert(out, rhs);
                }
            }
        }
        let slot = self.definitions.get(&slot).copied().unwrap_or(slot);
        if let Some(&value) = self.memo.get(&slot) {
            return Ok(value);
        }
        if depth > crate::lf::MAX_CHECK_DEPTH {
            return Err("scalar argument too deep".into());
        }
        let value = match &self.nodes[slot] {
            Term::Num(number) => Some(Value {
                number: *number,
                signed: false,
            }),
            Term::Integer(number) => Some(Value {
                number: *number,
                signed: true,
            }),
            Term::Call(f, xs)
                if xs.is_empty() && k.declared(f) && crate::lf_parse::visible(self.scope, f) =>
            {
                resolve(k, &mut self.known, k.lookup(f)?)?
            }
            Term::Call(..) if self.results.contains_key(&slot) => self.results[&slot].1,
            Term::Call(f, xs) => match xs.as_slice() {
                [x] if f == builtin::REIFY => self.read(k, *x, depth + 1)?,
                [x] if f == "of_nat" => self.read(k, *x, depth + 1)?.and_then(|v| v.widen(k)),
                [x, y] => {
                    let name = match f.as_str() {
                        "add" => "+",
                        "mul" => "*",
                        name => name,
                    };
                    if anf::arithmetic(name, 2).is_none() {
                        return Ok(None);
                    }
                    let a = self.read(k, *x, depth + 1)?;
                    let b = self.read(k, *y, depth + 1)?;
                    a.zip(b).and_then(|(x, y)| Value::binary(k, name, x, y))
                }
                _ => None,
            },
            _ => None,
        };
        self.memo.insert(slot, value);
        Ok(value)
    }
}

// Ground evaluation and neutral projection must agree on saturation,
// explicit parameter sorts and independence of the telescope.
pub(super) fn signature(
    k: &mut Kernel,
    head: Id,
    arity: usize,
) -> Result<Option<(Vec<Id>, Id)>, String> {
    use crate::lf::{INT, NAT};
    let mut ty = k.constant_type(head);
    let mut domains = Vec::new();
    for _ in 0..arity {
        k.tick()?;
        let kind = k.whnf(ty)?;
        let Node::Pi(_, dom, rest, binder) = k.node(kind) else {
            return Ok(None);
        };
        if binder == super::Binder::Implicit || !k.fixed_under(rest, 0) {
            return Ok(None);
        }
        let domain = k.whnf(dom)?;
        if !matches!(domain, NAT | INT) {
            return Ok(None);
        }
        domains.push(domain);
        ty = rest;
    }
    let result = k.whnf(ty)?;
    if !matches!(result, NAT | INT) {
        return Ok(None);
    }
    Ok(Some((domains, result)))
}

// A closed scalar application is checked while the source signature is
// stable. Open arguments, partial calls, and non-scalar results remain
// ordinary syntax. Never contract a function past a missing argument.
pub(super) fn applications(
    k: &mut Kernel,
    nodes: &[Term],
    setup: &[Id],
    scope: &super::Scope,
) -> Result<Applications, String> {
    use crate::lf::{INT, NAT};
    let mut reader = Reader {
        nodes,
        scope,
        setup,
        known: HashMap::new(),
        definitions: HashMap::new(),
        memo: HashMap::new(),
        results: Applications::new(),
    };
    'calls: for (i, node) in nodes.iter().enumerate() {
        let Term::Call(name, args) = node else {
            continue;
        };
        if args.is_empty() || !k.declared(name) || !crate::lf_parse::visible(scope, name) {
            continue;
        }
        let head = k.lookup(name)?;
        if k.definition(head).is_none() {
            continue;
        }
        let Some((domains, result)) = signature(k, head, args.len())? else {
            continue;
        };
        reader.results.insert(i, (head, None, result == INT));
        let mut values = Vec::new();
        for (&arg, domain) in args.iter().zip(domains) {
            let Some(value) = reader.read(k, arg, 0)? else {
                continue 'calls;
            };
            values.push(match domain {
                NAT if !value.signed && !k.pool.negative(value.number) => Node::Num(value.number),
                INT => Node::Integer(value.number),
                _ => continue 'calls,
            });
        }
        let mut term = head;
        for value in values {
            let arg = k.push(value);
            term = k.push(Node::App(term, arg));
        }
        if let Some(value) = scalar(k, term)? {
            reader.results.insert(i, (head, Some(value), result == INT));
        }
    }
    Ok(reader.results)
}

impl Program {
    // Clause projection rewinds temporary integers. Resolve the actual
    // declaration indices in the completed signature before search clones
    // its number pool. No private name is looked up on behalf of the caller.
    pub(crate) fn resolve_heads(&mut self, k: &mut Kernel) -> Result<(), String> {
        let scope = self.scope.clone();
        let visible = |name: &str| crate::lf_parse::visible(&scope, name);
        if self
            .queries
            .iter()
            .any(|q| q.computed.signed.contains(&None))
        {
            return Err("computed argument requires nat but its arithmetic is signed".into());
        }
        let dependent = self.queries.iter().any(|q| {
            q.delayed.is_some()
                || !q.computed.signed.is_empty()
                || q.computed.natural.iter().any(|(_, ty)| ty.is_some())
        });
        // A whole arithmetic premise can acquire a named alternative.
        // Resolve those calls before reifying operands in either frame.
        self.resolve_decisions(k)?;
        let mut known = HashMap::new();
        for c in &mut self.clauses {
            if c.constructor.is_none() {
                continue;
            }
            // These slots carry the declaration IDs of operands in the
            // checked LF term. No name resolution takes place here.
            for (slot, node) in c.nodes.iter_mut().enumerate() {
                match node {
                    Term::Scalar(decl, args) if args.is_empty() => {
                        *node =
                            resolve(k, &mut known, *decl)?.map_or(Term::Pending, Value::literal);
                    }
                    Term::Atom(decl, _) if k.is_instance(*decl) => {
                        *node = Term::evidence(k, &scope, *decl);
                    }
                    Term::Atom(decl, name) => {
                        if let Some(v) = resolve(k, &mut known, *decl)? {
                            if !visible(name) {
                                *node = v.literal();
                                continue;
                            }
                            c.indices.push((slot, HeadIndex::Named(v.number)));
                        }
                        *node = Term::Call(std::mem::take(name), Vec::new());
                    }
                    _ => (),
                }
            }
            for (slot, (_, value, _)) in applications(k, &c.nodes, &c.body, &scope)? {
                c.indices
                    .push((slot, HeadIndex::Applied(value.map(|v| v.number))));
            }
        }
        self.resolve_visibility(k, visible, dependent)?;
        self.resolve_views(k)?;
        for c in self.clauses.iter_mut().filter(|c| c.constructor.is_some()) {
            if c.nodes.iter().any(|n| matches!(n, Term::Pending)) {
                // In particular, an opaque equality cannot become a call
                // to first-order unification. Other guards remain live.
                for &goal in &c.body {
                    let rhs = match c.nodes[goal] {
                        Term::Define(_, rhs) | Term::Calculate(_, rhs) => rhs,
                        _ => goal,
                    };
                    let Term::Call(_, args) = &c.nodes[rhs] else {
                        continue;
                    };
                    if args.iter().any(|&x| matches!(c.nodes[x], Term::Pending)) {
                        c.nodes[goal] = Term::Pending;
                    }
                }
            }
        }
        Ok(())
    }
}

pub(super) fn literal(k: &Kernel, id: Id) -> bool {
    match k.node(id) {
        Node::Num(_) | Node::Integer(_) => true,
        Node::App(head, x) if head == k.of_nat => matches!(k.node(x), Node::Num(_)),
        _ => false,
    }
}

pub(super) struct Bindings<'a> {
    terms: &'a HashMap<Id, super::Binding>,
    query: &'a Query,
    inferred: Option<Box<implicit::Implicits>>,
    numbers: HashMap<Id, Value>,
    infer_sorts: bool,
    neutral: HashMap<Id, (Id, bool)>,
}
impl Bindings<'_> {
    pub(super) fn get(
        &mut self,
        k: &mut Kernel,
        id: Id,
        ty: Option<Id>,
    ) -> Result<Option<Id>, String> {
        if let Some(binding) = self.terms.get(&id) {
            return Ok(match ty {
                Some(domain) if k.equal(binding.domain, domain)? => Some(binding.value),
                _ => None,
            });
        }
        if id >= self.query.nodes.len() {
            return self.implicit(k, id);
        }
        if let Some(&(term, signed)) = self.neutral.get(&id) {
            return Ok(Some(if !signed && ty == Some(crate::lf::INT) {
                k.push(Node::App(k.of_nat, term))
            } else {
                term
            }));
        }
        let Some(v) = self.numbers.get_mut(&id) else {
            return Ok(None);
        };
        // A public input has a single sort across all ordinary
        // application sites, even when reduction erases the argument.
        if self.query.inputs().binary_search(&id).is_ok() {
            if self.infer_sorts && ty == Some(crate::lf::INT) {
                v.signed = true;
            }
            let sort = if v.signed {
                crate::lf::INT
            } else {
                crate::lf::NAT
            };
            if ty != Some(sort) {
                return Ok(None);
            }
        }
        let node = match ty {
            Some(crate::lf::INT) => Node::Integer(v.number),
            Some(crate::lf::NAT) if !v.signed && !k.pool.negative(v.number) => Node::Num(v.number),
            _ => return Ok(None),
        };
        Ok(Some(k.push(node)))
    }

    // Reconstruct the actual source operation before accepting its
    // displayed application. A numeric result can also be presented by
    // value, but a neutral one must be exhibited at every use.
    fn check_formula(
        &mut self,
        k: &mut Kernel,
        q: &Query,
        step: Id,
        uses: &[Id],
        numeric: bool,
    ) -> Result<(), String> {
        let (out, name, args) = q.definition(step)?;
        let mut parts = Vec::new();
        let mut stuck = false;
        let mut signed = false;
        for &arg in args {
            let (id, cast) = q.operand(arg);
            let (term, is_int) = if let Some(v) = q
                .scalar_operand(id)
                .or_else(|| self.numbers.get(&id).copied())
            {
                let is_int = v.signed || k.pool.negative(v.number);
                (
                    k.push(if is_int {
                        Node::Integer(v.number)
                    } else {
                        Node::Num(v.number)
                    }),
                    is_int,
                )
            } else if let Some(&item) = self.neutral.get(&id) {
                stuck = true;
                item
            } else {
                let (term, is_int) = q
                    .source_operand(k, id, self)?
                    .ok_or("missing or opaque computed operand")?;
                if let Some(v) = scalar(k, term)? {
                    self.numbers.insert(id, v);
                } else {
                    stuck = true;
                    self.neutral.insert(id, (term, is_int));
                }
                (term, is_int)
            };
            if cast && is_int {
                return Err("computed of_nat expects a natural".into());
            }
            signed |= is_int || cast;
            parts.push((term, is_int));
        }
        let signed = anf::signed_result(name, args.len(), signed);
        let opname = match name {
            "+" => Some(if signed { "int_add" } else { "add" }),
            "*" => Some(if signed { "int_mul" } else { "mul" }),
            "sub" | "int_add" | "int_mul" => Some(name),
            _ => None,
        };
        if stuck || uses.iter().any(|&term| !literal(k, term)) {
            let op = k.lookup(opname.ok_or("expected the source operator")?)?;
            if stuck && (numeric || !self.infer_sorts && uses.is_empty()) {
                return Err("missing or opaque computed operand".into());
            }
            let mut t = op;
            for (arg, is_int) in parts {
                let x = if signed && !is_int {
                    k.push(Node::App(k.of_nat, arg))
                } else {
                    arg
                };
                t = k.push(Node::App(t, x));
            }
            for &actual in uses {
                if literal(k, actual) && !stuck {
                    continue;
                }
                let value = match k.node(actual) {
                    Node::App(h, x) if !signed && h == k.of_nat => x,
                    _ => actual,
                };
                let mut head = value;
                for _ in args {
                    let Node::App(f, _) = k.node(head) else {
                        return Err("expected source calculation".into());
                    };
                    head = f;
                }
                if head != op || !k.equal(t, value)? {
                    return Err("computed argument disagrees with the source query or sort".into());
                }
            }
            if stuck {
                self.neutral.insert(out, (t, signed));
            }
        }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct Operands {
    inputs: Vec<Id>,
    // A missing selector means the domain is statically natural.
    natural: Vec<(Id, Option<Id>)>,
    // An explicitly signed expression requires its selected domain to be int.
    pub(super) signed: Vec<Option<Id>>,
    // Query coordinate, source declaration and exact LF value.
    constants: BTreeMap<Id, (Id, Value)>,
    // Checked LF terms used only by the calculation reader. A neutral
    // computation must be witnessed by its actual operation and arguments.
    declarations: BTreeSet<Id>,
    // Numeric wires also appearing inside ordinary LF operands.
    operand_inputs: Vec<Id>,
    // Only search readback needs these data slots. Each is absent
    // both from the public pattern and from the numeric trailer.
    hidden: BTreeMap<Id, Option<Id>>,
    exhibit: BTreeMap<Id, Id>,
    integer_fields: BTreeSet<Id>,
    pub(super) formulas: BTreeMap<Id, Id>,
    indices: Vec<(Id, HeadIndex)>,
}

impl Operands {
    pub(super) fn install(&mut self, applied: &Applications, ids: &[Id]) {
        for (&slot, &(head, v, _)) in applied {
            let id = ids[slot];
            self.indices
                .push((id, HeadIndex::Applied(v.map(|n| n.number))));
            if let Some(value) = v {
                self.constants.insert(id, (head, value));
            }
        }
        // State::head_index searches the final ANF coordinates.
        self.indices.sort_unstable_by_key(|&(slot, _)| slot);
        self.indices.dedup_by_key(|entry| entry.0);
    }
    pub(super) fn instantiate(&self, heap: &mut Vec<Term>, setup: &mut Vec<Id>) {
        for (&slot, &(_, v)) in &self.constants {
            if matches!(&heap[slot], Term::Call(_, args) if args.is_empty()) {
                heap[slot] = Term::Num(v.number);
            }
        }
        for &(input, domain) in &self.natural {
            setup.push(heap.len());
            heap.push(match domain {
                None => Term::Call(builtin::NATURAL.into(), vec![input]),
                Some(ty) => Term::Call(builtin::INPUT_DOMAIN.into(), vec![ty, input]),
            });
        }
        for &ty in self.signed.iter().flatten() {
            setup.push(heap.len());
            heap.push(Term::Call(builtin::INPUT_DOMAIN.into(), vec![ty]));
        }
    }
}

impl Query {
    // Substitute just the closed operands checked in the source scope.
    // Keep the source nodes, signed sorts, cast sites and wire IDs intact.
    pub fn resolved_nodes(&self) -> Cow<'_, [Term]> {
        let mut nodes = Cow::Borrowed(self.nodes.as_slice());
        for (&slot, &(_, value)) in &self.computed.constants {
            nodes.to_mut()[slot] = value.literal();
        }
        nodes
    }

    /// The search heap replaces a closed nullary scalar with its value.
    /// Recover only this source occurrence, before following a substitution.
    /// ANF result slots are free nodes even when a sibling names a scalar
    /// of the same value. They keep their arithmetic readback.
    pub fn folded_operand(&self, slot: Id) -> Option<&Term> {
        if self.computed.constants.is_empty() {
            return None;
        }
        let term @ Term::Call(name, args) = self.nodes.get(slot)? else {
            return None;
        };
        (args.is_empty() && self.computed.constants.contains_key(&slot) && self.in_scope(name))
            .then_some(term)
    }

    pub fn application_indices(&self) -> &[(Id, HeadIndex)] {
        &self.computed.indices
    }

    pub fn inputs(&self) -> &[Id] {
        &self.computed.inputs
    }

    pub fn natural_inputs(&self) -> impl Iterator<Item = Id> + '_ {
        self.computed
            .natural
            .iter()
            .filter_map(|&(id, ty)| ty.is_none().then_some(id))
    }

    pub(crate) fn constants(&self) -> impl Iterator<Item = Id> + '_ {
        self.computed
            .constants
            .values()
            .map(|&(decl, _)| decl)
            .chain(self.computed.declarations.iter().copied())
    }

    // A direct comparison and a nested expression check a closed scalar
    // against exactly the same source value and sort.
    pub(super) fn scalar_operand(&self, id: Id) -> Option<Value> {
        Some(match self.nodes.get(id)? {
            Term::Num(number) => Value {
                number: *number,
                signed: false,
            },
            Term::Integer(number) => Value {
                number: *number,
                signed: true,
            },
            Term::Call(..) => self.computed.constants.get(&id)?.1,
            _ => return None,
        })
    }

    // The goal has passed LF type checking. Only a genuine LF
    // operation may stand in for an unavailable arithmetic result.
    pub(super) fn match_operation(
        &self,
        k: &mut Kernel,
        g: Id,
        mut value: Id,
        inputs: &[Word],
        signed_inputs: &mut super::HashSet<Id>,
        stack: &mut Vec<(Id, Id, Id)>,
    ) -> Result<(), String> {
        let (_, name, args) = self.definition(g)?;
        if let Node::App(c, x) = k.node(value) {
            if c == k.of_nat && matches!(name, "+" | "*") {
                value = x;
            }
        }
        let start = stack.len();
        for &arg in args.iter().rev() {
            let Node::App(f, x) = k.node(value) else {
                return Err("expected the source computation".into());
            };
            if let Ok(i) = self.inputs().binary_search(&arg) {
                // A wire may be widened at just this occurrence. The
                // input trailer fixes its value independently of that cast.
                let v = scalar(k, x)?.ok_or("expected a scalar computed input")?;
                if inputs.get(i) != Some(&v.number) {
                    return Err("computed input disagrees with the source query".into());
                }
                if v.signed && !matches!(k.node(x),Node::App(f,_) if f==k.of_nat) {
                    signed_inputs.insert(arg);
                }
            } else {
                stack.push((arg, x, crate::lf::TYPE));
            }
            value = f;
        }
        if !k.polynomial_head(value) {
            return Err("expected the source operator".into());
        }
        // Each primitive takes two arguments at one and the same sort.
        let Node::Pi(_, domain, _, _) = k.node(k.constant_type(value)) else {
            return Err("invalid arithmetic operator".into());
        };
        for (_, _, ty) in &mut stack[start..] {
            *ty = domain;
        }
        Ok(())
    }

    fn definition(&self, goal: Id) -> Result<(Id, &str, &[Id]), String> {
        if let Term::Define(out, rhs) = self.nodes[goal] {
            if let Term::Call(name, args) = &self.nodes[rhs] {
                return Ok((out, name, args));
            }
        }
        Err("invalid computed query definition".into())
    }

    fn operand(&self, id: Id) -> (Id, bool) {
        match &self.nodes[id] {
            Term::Call(f, xs) if f == "of_nat" && xs.len() == 1 => (xs[0], true),
            _ => (id, false),
        }
    }

    // ANF numbers variables by first occurrence. Visiting uses before
    // definitions removes every temporary, even one shared by several uses.
    pub(super) fn resolve_operands(
        &mut self,
        k: &mut Kernel,
        roots: Vec<(Id, Option<Id>)>,
    ) -> Result<(), String> {
        let mut missing = BTreeSet::new();
        let mut slots = BTreeSet::new();
        let mut natural = HashMap::<Id, BTreeSet<Option<Id>>>::new();
        for (out, domain) in roots {
            natural.entry(out).or_default().insert(domain);
        }
        // Constructor fields and arithmetic operands have the same
        // scalar interpretation, including inside nested lists.
        for (id, node) in self.nodes.iter().enumerate() {
            if matches!(node, Term::Call(_, args) if args.is_empty()) {
                slots.insert(id);
            }
        }
        for &g in self.setup.iter().rev() {
            let (out, _, args) = self.definition(g)?;
            slots.remove(&out);
            // Replay propagates signed input sorts to their results.
            // A single natural use therefore constrains all contributing
            // source inputs, even for a shared intermediate.
            let required = natural.remove(&out);
            for &arg in args {
                let (id, cast) = self.operand(arg);
                slots.insert(id);
                if matches!(self.nodes[id], Term::Call(..)) && self.scalar_operand(id).is_none() {
                    missing.insert(id);
                }
                if cast {
                    natural.entry(id).or_default().insert(None);
                } else if let Some(domains) = &required {
                    natural
                        .entry(id)
                        .or_default()
                        .extend(domains.iter().copied());
                }
            }
        }
        let mut known = HashMap::new();
        for id in slots {
            match &self.nodes[id] {
                Term::Free => {
                    self.computed.inputs.push(id);
                    if let Some(domains) = natural.remove(&id) {
                        if domains.contains(&None) {
                            self.computed.natural.push((id, None));
                        } else {
                            self.computed
                                .natural
                                .extend(domains.into_iter().map(|ty| (id, ty)));
                        }
                    }
                }
                Term::Call(name, args) if args.is_empty() => {
                    // Names have passed source scope resolution. An opaque
                    // declaration cannot turn into a witness slot.
                    if let Ok(decl) = k.lookup(name) {
                        if let Some(value) = resolve(k, &mut known, decl)? {
                            if value.signed {
                                if let Some(domains) = natural.remove(&id) {
                                    self.computed.signed.extend(domains);
                                }
                            }
                            self.computed.constants.insert(id, (decl, value));
                            missing.remove(&id);
                        }
                    }
                }
                _ => (),
            }
        }
        // Keep the existing numeric-only path when every operand already
        // has a scalar interpretation. Otherwise bind each exhibited
        // calculation back to the original arguments, including temporaries.
        if !missing.is_empty() {
            self.index_formulas(k, missing)?;
        }
        Ok(())
    }

    fn index_formulas(&mut self, k: &mut Kernel, mut missing: BTreeSet<Id>) -> Result<(), String> {
        let mut todo: Vec<_> = missing.iter().copied().collect();
        let mut seen = BTreeSet::new();
        while let Some(slot) = todo.pop() {
            k.tick()?;
            if !seen.insert(slot) {
                continue;
            }
            match &self.pattern()[slot] {
                Term::Call(name, args) if self.in_scope(name) => {
                    todo.extend(args.iter().copied());
                    if let Ok(h) = k.lookup(name) {
                        self.computed.declarations.insert(h);
                    }
                }
                Term::Cons(_, x, xs) => todo.extend([*x, *xs]),
                Term::Free if self.inputs().binary_search(&slot).is_ok() => {
                    self.computed.operand_inputs.push(slot);
                }
                Term::Free => {
                    self.computed.hidden.insert(slot, None);
                }
                _ => (),
            }
        }
        // First find the affected results, then walk backwards
        // through their inputs. Independent numerical fields keep
        // the old result-by-value contract.
        for &step in &self.setup {
            k.tick()?;
            let (out, _, args) = self.definition(step)?;
            if args
                .iter()
                .any(|&arg| missing.contains(&self.operand(arg).0))
            {
                missing.insert(out);
            }
        }
        missing.extend(seen);
        for &step in self.setup.iter().rev() {
            k.tick()?;
            let (out, _, args) = self.definition(step)?;
            if missing.contains(&out) {
                for &arg in args {
                    missing.insert(self.operand(arg).0);
                }
                self.computed.formulas.insert(out, step);
                self.computed.hidden.remove(&out);
            }
        }
        if !self.computed.hidden.is_empty() {
            self.index_evidence(k)?;
        }
        Ok(())
    }

    fn index_evidence(&mut self, k: &mut Kernel) -> Result<(), String> {
        // The public goal already binds every directly visible variable.
        // Stop at ANF results, whose printed numeral hides its operands.
        let mut hidden = std::mem::take(&mut self.computed.hidden);
        let mut todo = vec![self.root];
        while let Some(slot) = todo.pop() {
            k.tick()?;
            match &self.pattern()[slot] {
                Term::Call(_, args) => todo.extend(args),
                Term::Cons(_, x, xs) => todo.extend([*x, *xs]),
                Term::Free => {
                    hidden.remove(&slot);
                }
                _ => (),
            }
        }
        if hidden.is_empty() {
            return Ok(());
        }
        // Children precede their parents in ANF. Keep the checked LF
        // application owning a field for a possible evidence split.
        let mut needed: BTreeSet<_> = hidden.keys().copied().collect();
        let mut exhibit = BTreeMap::new();
        let mut sites = Vec::new();
        for (i, node) in self.pattern().iter().enumerate() {
            k.tick()?;
            match node {
                Term::Call(name, args) => {
                    let ordinary =
                        anf::arithmetic(name, args.len()).is_none() && self.in_scope(name);
                    for (position, arg) in args.iter().enumerate() {
                        if ordinary
                            && (hidden.contains_key(arg)
                                || self.inputs().binary_search(arg).is_ok())
                        {
                            sites.push(super::Site {
                                variable: *arg,
                                parent: i,
                                position,
                                layers: 0,
                            });
                        }
                        if needed.contains(arg) {
                            needed.insert(i);
                        }
                    }
                }
                Term::Cons(_, x, xs) if needed.contains(x) || needed.contains(xs) => {
                    needed.insert(i);
                }
                Term::Define(out, rhs) if needed.contains(rhs) => {
                    exhibit.insert(*out, *rhs);
                    needed.insert(*out);
                }
                _ => (),
            }
        }
        // Only permanent checked declaration identities survive this
        // read. A blocked telescope cannot license a choice.
        let mut wide = BTreeSet::new();
        let mark = k.mark();
        let read = (|| -> Result<(), String> {
            if let Some(domains) = self.pattern_domains(k, &sites)? {
                for (site, ty) in sites.iter().zip(domains) {
                    let domain = k.whnf(ty)?;
                    if domain == crate::lf::INT {
                        wide.insert(site.variable);
                    } else if matches!(k.node(domain), Node::Const) {
                        if let Some(entry) = hidden.get_mut(&site.variable) {
                            *entry = Some(domain);
                        }
                    }
                }
            }
            Ok(())
        })();
        k.discard_failed(mark);
        read?;
        // Printing a compact intermediate by value can lose its signed
        // sort. Preserve widening for an exposed parent operation.
        for &step in &self.setup {
            k.tick()?;
            let (out, name, args) = self.definition(step)?;
            let signed = args.iter().any(|&id| {
                self.operand(id).1
                    || wide.contains(&id)
                    || self.scalar_operand(id).is_some_and(|v| v.signed)
            });
            if anf::signed_result(name, args.len(), signed) {
                wide.insert(out);
            }
        }
        self.computed.integer_fields = wide;
        self.computed.hidden = hidden;
        self.computed.exhibit = exhibit;
        Ok(())
    }

    pub fn inserted_implicit(&self, slot: Id) -> bool {
        slot >= self.nodes.len() && matches!(self.pattern().get(slot), Some(Term::Free))
    }

    // An inserted parameter used only under a calculation is absent
    // from the public pattern. No constructor selects its domain.
    pub fn hidden_parameter(&self, slot: Id) -> bool {
        self.delayed.is_none()
            && self.inserted_implicit(slot)
            && self.computed.hidden.get(&slot) == Some(&None)
    }

    pub fn hidden_operands(&self) -> impl Iterator<Item = (Id, Option<Id>)> + '_ {
        self.computed.hidden.iter().map(|(&id, &owner)| (id, owner))
    }

    pub fn hidden_family(&self, slot: Id) -> Option<Id> {
        self.computed.hidden.get(&slot).copied().flatten()
    }

    pub fn integer_field(&self, slot: Id) -> bool {
        self.computed.integer_fields.contains(&slot)
    }

    pub fn exhibited_operand(&self, slot: Id) -> Option<&Term> {
        let rhs = *self.computed.exhibit.get(&slot)?;
        self.pattern().get(rhs)
    }

    pub(super) fn check_calculations(
        &self,
        k: &mut Kernel,
        bound: &HashMap<Id, super::Binding>,
        results: &HashMap<Id, Vec<Id>>,
        inputs: &[Word],
        numeric: bool,
        signed_inputs: &super::HashSet<Id>,
    ) -> Result<(), String> {
        if inputs.len() != self.inputs().len() {
            return Err("wrong number of computed query inputs".into());
        }
        if self.setup.is_empty() {
            return Ok(());
        }
        let mut env = Bindings {
            terms: bound,
            query: self,
            inferred: None,
            numbers: HashMap::new(),
            infer_sorts: false,
            neutral: HashMap::new(),
        };
        for (&id, &number) in self.inputs().iter().zip(inputs) {
            let mut v = Value {
                number,
                signed: k.pool.negative(number) || signed_inputs.contains(&id),
            };
            if let Some(binding) = bound.get(&id) {
                v = scalar(k, binding.value)?.ok_or("expected a scalar computed input")?;
                if v.number != number {
                    return Err("computed input disagrees with the source query".into());
                }
            }
            env.numbers.insert(id, v);
        }
        // The result can precede the ordinary application which fixes
        // a shared input's sort. Gather those domains in dependency
        // order before comparing results. Recompute every intermediate
        // under the final sorts, including casts and erased operands.
        if self
            .computed
            .operand_inputs
            .iter()
            .any(|id| !bound.contains_key(id) && !env.numbers[id].signed)
        {
            env.infer_sorts = true;
            self.replay(k, &mut env, results, numeric)?;
            env.infer_sorts = false;
            env.numbers
                .retain(|id, _| self.inputs().binary_search(id).is_ok());
            env.neutral.clear();
        }
        self.replay(k, &mut env, results, numeric)
    }

    fn replay(
        &self,
        k: &mut Kernel,
        env: &mut Bindings<'_>,
        results: &HashMap<Id, Vec<Id>>,
        numeric: bool,
    ) -> Result<(), String> {
        for &g in &self.setup {
            k.tick()?;
            let (out, name, args) = self.definition(g)?;
            let formula = self.computed.formulas.contains_key(&out);
            let uses: &[Id] = if env.infer_sorts {
                if !formula {
                    continue;
                }
                &[]
            } else {
                &results[&out]
            };
            if formula {
                env.check_formula(k, self, g, uses, numeric)?;
                if env.neutral.contains_key(&out) {
                    continue;
                }
            }
            let read = |arg| -> Result<Value, String> {
                let (id, cast) = self.operand(arg);
                let v = self
                    .scalar_operand(id)
                    .or_else(|| env.numbers.get(&id).copied())
                    .ok_or("missing or opaque computed operand")?;
                if cast {
                    return v
                        .widen(k)
                        .ok_or_else(|| "computed of_nat expects a natural".into());
                }
                Ok(v)
            };
            let value = match args {
                [x] if name == builtin::REIFY => read(*x)?,
                [x, y] => {
                    let a = read(*x)?;
                    let b = read(*y)?;
                    Value::binary(k, name, a, b).ok_or("undefined computed argument")?
                }
                _ => return Err("invalid computed operator arity".into()),
            };
            for &term in uses {
                if !value.matches(k, term)? {
                    return Err("computed argument disagrees with the source query or sort".into());
                }
            }
            env.numbers.insert(out, value);
        }
        Ok(())
    }
}

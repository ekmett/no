//! Align surface applications with elaborated LF spines. The same
//! declaration determines both where search inserts a fresh index and
//! where reconstruction must put braces around its value.
use super::{
    Binder, Dictionary, DomainCheck, FieldConstraint, Frame, HashMap, HashSet, HeadIndex, Id,
    Kernel, Node, Program, Query, Site, Term,
};
use crate::elab::ResultTelescope;
use crate::lf::{MAX_CHECK_DEPTH, NAT, TYPE};
use crate::scope::{visible, Scope};
use crate::usage::Qty;
use std::collections::{BTreeMap, BTreeSet};

// A list shape gives the number of list layers and their leaf.
// An earlier argument may determine the leaf only after search.
#[derive(Clone, Copy, Default)]
pub enum Element {
    #[default]
    Other,
    Atom(usize, Id),
    Parameter(usize, usize),
}

fn element(k: &mut Kernel, mut ty: Id, depth: usize) -> Result<Element, String> {
    let mut lists = 0;
    loop {
        ty = k.whnf(ty)?;
        if let Some(item) = k.list_element(ty) {
            lists += 1;
            ty = item;
        } else {
            return Ok(match k.node(ty) {
                Node::Const => Element::Atom(lists, ty),
                Node::Var(i) if i < depth => Element::Parameter(lists, depth - 1 - i),
                _ => Element::Other,
            });
        }
    }
}

#[derive(Default)]
struct Signature {
    implicit: Vec<bool>,
    dictionaries: Vec<usize>,
    result_parameter: Option<usize>,
    domains: Vec<Element>,
    value: Element,
    natural: bool,
}

#[derive(Default)]
pub(super) struct Signatures {
    fields: HashMap<String, Signature>,
    // Identifying constructors never requires normalizing their domains.
    rigid: HashMap<String, Id>,
}

impl Signatures {
    fn record_head(&mut self, k: &Kernel, name: &str, decl: Id) {
        if let Some(id) = k.rigid_head(decl) {
            self.rigid.insert(name.to_owned(), id);
        }
    }

    fn telescope(k: &mut Kernel, mut ty: Id) -> Result<(Signature, Id), String> {
        let mut sig = Signature::default();
        loop {
            ty = k.whnf(ty)?;
            let Node::Pi(q, domain, body, binder) = k.node(ty) else {
                break;
            };
            if k.list_ops().is_some() {
                sig.domains.push(element(k, domain, sig.implicit.len())?);
            }
            if binder == Binder::Implicit && q == Qty::Many && k.class_goal(domain)?.is_some() {
                sig.dictionaries.push(sig.implicit.len());
            }
            sig.implicit.push(binder == Binder::Implicit);
            ty = body;
        }
        if let Node::Var(i) = k.node(ty) {
            sig.result_parameter = sig.implicit.len().checked_sub(i + 1);
        }
        Ok((sig, ty))
    }

    pub(super) fn projected_parameters(
        &mut self,
        k: &mut Kernel,
        key: &str,
        ty: Id,
    ) -> Result<(), String> {
        if k.list_ops().is_some() || k.has_classes() {
            let (sig, _) = Self::telescope(k, ty)?;
            self.fields.insert(key.to_owned(), sig);
        }
        Ok(())
    }

    pub(super) fn parameters(&mut self, k: &mut Kernel, name: &str) -> Result<&[bool], String> {
        if !self.fields.contains_key(name) {
            let Ok(head) = k.lookup(name) else {
                return Ok(&[]);
            };
            self.record_head(k, name, head);
            let (mut sig, ty) = Self::telescope(k, k.constant_type(head))?;
            if k.list_ops().is_some() || sig.implicit.is_empty() && ty == TYPE {
                sig.natural = ty == NAT;
                // A type argument may itself be an alias for a list,
                // including a parameterized alias such as a => list a.
                if ty == TYPE {
                    let mut t = k.whnf(head)?;
                    let mut n = 0;
                    while let Node::Lam(_, body) = k.node(t) {
                        n += 1;
                        t = k.whnf(body)?;
                    }
                    if Some(t) == k.list_family() {
                        sig.value = Element::Parameter(1, n);
                    } else if n == sig.implicit.len() {
                        sig.value = element(k, t, n)?;
                    }
                }
            }
            self.fields.insert(name.to_owned(), sig);
        }
        Ok(&self.fields[name].implicit)
    }
}

// A computed argument can have a fixed natural domain or depend on
// an earlier, possibly implicit, type argument of its application.
struct Demand {
    parent: Id,
    expression: Id,
    parameter: Option<(Id, usize)>,
}

// Symbols and wide numerals in a match belong to the temporary LF
// arena. Retain source coordinates and public data across the rewind.
enum Field {
    Prior(Id, usize),
    Call(String, Vec<Field>),
    Number(String),
}

impl Field {
    fn lower(self, k: &mut Kernel, ids: &[Id], nodes: &mut Vec<Term>) -> Id {
        let term = match self {
            Self::Prior(slot, i) => {
                let Term::Call(_, args) = &nodes[ids[slot]] else {
                    unreachable!()
                };
                return args[i];
            }
            Self::Call(name, args) => Term::Call(
                name,
                args.into_iter().map(|x| x.lower(k, ids, nodes)).collect(),
            ),
            Self::Number(n) => Term::Num(k.pool.integer(&n)),
        };
        nodes.push(term);
        nodes.len() - 1
    }
}

// Re-read only public declarations. The omitted argument may depend on
// a private type, but neither its spelling nor an arena ID crosses a rewind.
#[derive(Clone, PartialEq)]
pub struct ForcedType {
    parent: String,
    position: usize,
    child: String,
    arity: usize,
    field: usize,
}

impl ForcedType {
    pub(super) fn resolve(&self, k: &mut Kernel, scope: &Scope) -> Result<Option<Id>, String> {
        if !visible(scope, &self.parent) || !visible(scope, &self.child) {
            return Ok(None);
        }
        let (Ok(parent), Ok(child)) = (k.lookup(&self.parent), k.lookup(&self.child)) else {
            return Ok(None);
        };
        let Some(domain) = k.declared_argument(parent, self.position)? else {
            return Ok(None);
        };
        k.forced_carrier(child, self.arity, self.field, domain)
    }

    pub fn bytes(&self) -> usize {
        size_of::<Self>() + self.parent.len() + self.child.len()
    }
}

#[derive(Default)]
pub(super) struct Expansions {
    forced: Vec<(Id, ForcedType)>,
    dictionaries: Vec<(Id, usize, Dictionary<Field>)>,
    fields: BTreeMap<Id, Vec<Option<Id>>>,
    demands: Vec<Demand>,
    lists: Vec<Id>,
    inferred: Vec<(Id, usize, Field)>,
    indices: Vec<(Id, usize, Field)>,
    domains: Vec<Site>,
    operands: Vec<Site>,
    returned: Vec<(Id, usize)>,
    pub(super) neutral: Vec<Id>,
    pub(super) conflict: bool,
}

impl Frame<'_> {
    // A constructor's dictionary belongs to its earlier carrier field.
    // Instantiating the clause shifts the reference, never its class ID.
    pub(super) fn parameter(
        &mut self,
        k: &mut Kernel,
        q: Qty,
        dom: Id,
        binder: Binder,
    ) -> Result<Id, String> {
        let parameter = if self.checked && binder == Binder::Implicit && q == Qty::Many {
            if let Some((class, carrier)) = k.class_goal(dom)? {
                let ty = if matches!(k.node(carrier), Node::Const) {
                    carrier
                } else {
                    k.whnf(carrier)?
                };
                self.lower(k, ty).map_or(Term::Pending, |carrier| {
                    Term::Dictionary(Dictionary::Deferred { class, carrier })
                })
            } else {
                Term::Free
            }
        } else {
            Term::Free
        };
        Ok(self.put(parameter))
    }

    // A checked clause has every argument, including inferred ones.
    // Follow only applications beyond the syntactic telescope, using the
    // original LF arguments before ANF has erased their types.
    pub(super) fn checked_positions(
        &self,
        k: &mut Kernel,
        ids: &[Id],
    ) -> Result<super::Returned, String> {
        let mut positions = Vec::new();
        for &(slot, term) in &self.checked_calls {
            let mark = k.mark();
            let result = (|| {
                let mut args = Vec::new();
                let head = k.read_spine(term, &mut args)?;
                let mut ty = k.constant_type(head);
                for (i, &x) in args.iter().enumerate() {
                    k.tick()?;
                    let shape = k.whnf(ty)?;
                    let Node::Pi(_, _, body, binder) = k.node(shape) else {
                        break;
                    };
                    if binder == Binder::Implicit {
                        positions.push((ids[slot], i));
                    }
                    if i + 1 < args.len() && !k.fixed_under(body, 0) {
                        ty = k.subst(body, x)?;
                    } else {
                        ty = body;
                    }
                }
                Ok::<_, String>(())
            })();
            k.discard_failed(mark);
            result?;
        }
        Ok(positions)
    }

    pub(super) fn expansions(
        &self,
        k: &mut Kernel,
        signatures: &mut Signatures,
        root: Id,
        scope: &Scope,
        claim: Option<Id>,
    ) -> Result<Expansions, String> {
        if !matches!(&self.nodes[root], Term::Call(name, _) if k.declared(name)) {
            if !self.braced.is_empty() {
                return Err("braced arguments require a typed query".into());
            }
            return Ok(Expansions::default());
        }
        // Only source slots and owned field values escape. Temporary LF terms
        // and neutral placeholders are discarded, including on failure.
        let mark = k.mark();
        let mut projection = Projection {
            k,
            frame: self,
            signatures,
            scope,
            prefix: HashMap::new(),
            parameters: HashMap::new(),
            open_indices: HashSet::new(),
            omitted_types: HashSet::new(),
            conditional: claim.is_some(),
            actual: claim
                .map(|id| HashMap::from([(root, id)]))
                .unwrap_or_default(),
            observed: HashMap::new(),
            result: Expansions::default(),
        };
        let result = projection.visit(root);
        projection.k.discard_failed(mark);
        result.map(|_| projection.result)
    }
}

#[derive(Clone, Copy)]
enum Prior {
    Suspended { slot: Id, domain: Id, grade: Qty },
    Checked(Id),
}

struct Projection<'a, 'b> {
    k: &'a mut Kernel,
    frame: &'a Frame<'b>,
    signatures: &'a mut Signatures,
    scope: &'a Scope,
    prefix: HashMap<Id, Prior>,
    parameters: HashMap<Id, (Id, usize)>,
    open_indices: HashSet<Id>,
    omitted_types: HashSet<Id>,
    conditional: bool,
    actual: HashMap<Id, Id>,
    observed: HashMap<(Id, usize), Id>,
    result: Expansions,
}

impl Projection<'_, '_> {
    // Reject a branch only for a known clash. An open result can still
    // acquire its remaining indices from the ordinary head equations.
    fn compatible(&mut self, head: Id, count: usize, expected: Id) -> Result<bool, String> {
        let mut ty = self.k.constant_type(head);
        for _ in 0..count {
            let t = self.k.whnf(ty)?;
            let Node::Pi(_, _, body, _) = self.k.node(t) else {
                return Ok(false);
            };
            let marker = self.k.symbol("_".into());
            ty = self.k.subst(body, marker)?;
        }
        self.compatible_result(ty, expected)
    }

    fn compatible_result(&mut self, ty: Id, expected: Id) -> Result<bool, String> {
        let ty = self.k.whnf(ty)?;
        if ty == NAT && expected == crate::lf::INT {
            return Ok(true);
        }
        if self.k.fixed_under(ty, 0) && self.k.fixed_under(expected, 0) {
            return self.k.equal(ty, expected);
        }
        if matches!(self.k.node(expected), Node::Pi(..)) && self.k.rigid_head(ty).is_some() {
            return Ok(false);
        }
        if let (Some(a), Some(b)) = (self.k.rigid_head(ty), self.k.rigid_head(expected)) {
            return Ok(a == b);
        }
        Ok(true)
    }

    fn result_fields(
        &mut self,
        head: Id,
        source: ResultTelescope,
        count: usize,
        expected: Option<Id>,
        lists: usize,
    ) -> Result<Vec<(usize, Id)>, String> {
        let Some((shape, source_ty)) = self.shaped_domain(expected, lists)? else {
            return Ok(Vec::new());
        };
        if self.k.rigid_head(shape).is_none() {
            return Ok(Vec::new());
        }
        // Inspect the reduced head for alignment, but let the ordinary
        // implicit matcher retain a visible type alias. Its definition
        // may name a carrier the caller did not import.
        let goal = if matches!(self.k.node(source_ty), Node::Const) {
            source_ty
        } else {
            shape
        };
        let mark = self.k.mark();
        match crate::elab::result_fields(self.k, self.scope, head, source, count, goal) {
            Ok(fields) => Ok(fields),
            Err(_) => {
                // A failed inference probe leaves the original search
                // holes available. Budget exhaustion still propagates.
                self.k.discard_failed(mark);
                self.k.tick()?;
                Ok(Vec::new())
            }
        }
    }

    fn field(&mut self, mut value: Id, depth: usize) -> Result<Option<Field>, String> {
        self.k.tick()?;
        if depth > MAX_CHECK_DEPTH {
            return Ok(None);
        }
        if let Some(&(slot, i)) = self.parameters.get(&value) {
            return Ok(Some(Field::Prior(slot, i)));
        }
        if let Node::Num(n) = self.k.node(value) {
            return Ok(Some(Field::Number(self.k.pool().show(n))));
        }
        let mut args = Vec::new();
        while let Node::App(f, x) = self.k.node(value) {
            let Some(arg) = self.field(x, depth + 1)? else {
                return Ok(None);
            };
            args.push(arg);
            value = f;
        }
        let Some(name) = self.k.spelling(value).filter(|s| visible(self.scope, s)) else {
            return Ok(None);
        };
        if !matches!(self.k.node(value), Node::Const) {
            return Ok(None);
        }
        let name = name.to_owned();
        self.signatures.parameters(self.k, &name)?;
        args.reverse();
        Ok(Some(Field::Call(name, args)))
    }

    // Preserve a closed type argument when it agrees by conversion.
    // Some carries any extra hidden arguments determined by LF. None
    // leaves an open argument for the ordinary field equations.
    fn check_type(
        &mut self,
        x: Id,
        expected: Id,
        whole: Option<Id>,
        required: bool,
    ) -> Result<Option<Vec<Id>>, String> {
        let mut written = HashSet::new();
        let Some(raw) = self.syntax(x, 1, &mut written)? else {
            return Ok(None);
        };
        let mark = self.k.mark();
        let actual = crate::elab::in_source(self.k, &written, raw, Some(TYPE), self.scope)
            .and_then(|v| self.k.check_closed(v, TYPE, false).map(|_| v));
        let actual = match actual {
            Ok(v) => v,
            Err(e) if required => return Err(e),
            Err(_) => {
                self.k.discard_failed(mark);
                self.k.tick()?;
                return Ok(None);
            }
        };
        if self.k.equal(actual, expected)? {
            return Ok(Some(Vec::new()));
        }
        // A supplied type can be the whole result of the declaration.
        // Solve only its own implicit telescope. The parent arguments
        // (including short child applications) keep their alignment.
        if let Some(head) = whole {
            let (sig, _) = Signatures::telescope(self.k, actual)?;
            let n = sig.implicit.len();
            if n == 0 || sig.implicit.iter().any(|&b| !b) {
                // No missing implicit tail. Preserve ordinary matching
                // for supplied fields outside the partial result matcher.
                if !required {
                    return Ok(None);
                }
            } else {
                let extra = self.result_fields(
                    head,
                    ResultTelescope::Returned(actual),
                    n,
                    Some(expected),
                    0,
                )?;
                // No partial match may leave a fresh slot for a later
                // clause to fill. Each solution needs a public field.
                let mut values = Vec::new();
                for (i, value) in extra {
                    if i != values.len()
                        || !self.k.fixed_under(value, 0)
                        || self.field(value, 0)?.is_none()
                    {
                        break;
                    }
                    values.push(value);
                }
                if values.len() == n {
                    return Ok(Some(values));
                }
            }
        }
        if self.conditional {
            self.result.conflict = true;
            return Ok(None);
        }
        Err("type mismatch in an erased query argument".into())
    }
    fn domain(&mut self, expected: Option<Id>, lists: usize) -> Result<Option<Id>, String> {
        Ok(self.shaped_domain(expected, lists)?.map(|(ty, _)| ty))
    }

    fn shaped_domain(
        &mut self,
        expected: Option<Id>,
        lists: usize,
    ) -> Result<Option<(Id, Id)>, String> {
        let mut domain = expected.map(|ty| self.expose(ty)).transpose()?;
        for _ in 0..lists {
            // A neutral parameter may name the entire remaining list
            // type. Keep its selector until the constructor fixes it.
            if domain.is_some_and(|(ty, _)| self.parameters.contains_key(&ty)) {
                break;
            }
            domain = domain
                .and_then(|(ty, _)| self.k.list_element(ty))
                .map(|ty| self.expose(ty))
                .transpose()?;
        }
        Ok(domain)
    }

    // In a function-valued field a positional prefix may already be the
    // required partial application. Only a known value domain permits
    // interpreting an unmarked short spine as a saturated application.
    fn align(
        &mut self,
        slot: Id,
        name: &str,
        args: &[Id],
        expected: Option<Id>,
        lists: usize,
        suffix: Option<(usize, &Signature)>,
    ) -> Result<Option<Vec<Option<Id>>>, String> {
        let (start, sig) = match suffix {
            Some(part) => part,
            None => {
                self.signatures.parameters(self.k, name)?;
                let Some(sig) = self.signatures.fields.get(name) else {
                    if self.frame.braced.contains_key(&slot) {
                        return Err(format!("incorrect braced argument for {name}"));
                    }
                    return Ok(None);
                };
                (0, sig)
            }
        };
        let fields = &sig.implicit;
        let marked = self.frame.braced.get(&slot);
        let short = fields.len() > args.len()
            && fields.iter().filter(|&&implicit| !implicit).count() == args.len();
        let has_evidence = !sig.dictionaries.is_empty();
        if marked.is_none() && !short && !has_evidence {
            return Ok(None);
        }
        // Braces at a dictionary position belong to an ordinary field
        // farther along, possibly in the returned telescope.
        if let Some(xs) = marked.filter(|_| args.len() >= fields.len()) {
            if fields.is_empty() {
                return Err(format!("incorrect braced argument for {name}"));
            }
            if sig.dictionaries.is_empty()
                && fields
                    .iter()
                    .enumerate()
                    .all(|(i, &implicit)| implicit == xs.contains(&(start + i)))
            {
                return Ok(None);
            }
        }
        let domain = self.domain(expected, lists)?;
        let saturated = domain.is_some_and(|ty| self.k.rigid_head(ty).is_some() || ty == TYPE);
        // At a function-valued field, stop before the remaining ordinary
        // parameters, consuming only evidence absent from the target.
        let ordinary = matches!(domain.map(|ty| self.k.node(ty)),
            Some(Node::Pi(q, a, _, vis)) if !self.k.constraint_binder(q, a, vis));
        if marked.is_none() && !(short && saturated || has_evidence && ordinary) {
            return Ok(None);
        }
        let sig = suffix.map_or_else(|| &self.signatures.fields[name], |(_, sig)| sig);
        let mut expanded = Vec::new();
        let mut pos = 0;
        for (i, &implicit) in sig.implicit.iter().enumerate() {
            let evidence = implicit && sig.dictionaries.binary_search(&i).is_ok();
            if !saturated && pos == args.len() && !(evidence && ordinary) {
                break;
            }
            let written = marked.is_some_and(|xs| xs.contains(&(start + pos)));
            if implicit && (!written || evidence) {
                expanded.push(None);
                continue;
            }
            if !implicit && written {
                return Err(format!(
                    "braced argument at an explicit parameter of {name}"
                ));
            }
            let Some(&arg) = args.get(pos) else {
                if self.conditional {
                    self.result.conflict = true;
                    return Ok(None);
                }
                return Err("wrong query arity".into());
            };
            expanded.push(Some(arg));
            pos += 1;
        }
        // Preserve the unconsumed suffix until the earlier domains
        // have been instantiated and the next telescope is known.
        expanded.extend(args[pos..].iter().copied().map(Some));
        Ok((expanded.len() != args.len()).then_some(expanded))
    }

    // Reconstruct syntax only on demand, using the same depth guard
    // as decoded LF evidence. Open and unsupported terms remain opaque.
    fn syntax(
        &mut self,
        slot: Id,
        depth: usize,
        written: &mut HashSet<Id>,
    ) -> Result<Option<Id>, String> {
        self.k.tick()?;
        if depth > MAX_CHECK_DEPTH {
            return Err("query type argument too deep to infer implicit fields".into());
        }
        let (name, args) = match &self.frame.nodes[slot] {
            Term::Num(n) => return Ok(Some(self.k.push(Node::Num(*n)))),
            Term::Integer(n) => return Ok(Some(self.k.push(Node::Integer(*n)))),
            Term::Nil(_) => return Ok(self.k.list_ops().map(|(nil, _)| nil)),
            Term::Cons(_, x, xs) => {
                let Some((_, cons)) = self.k.list_ops() else {
                    return Ok(None);
                };
                let Some(first) = self.syntax(*x, depth + 2, written)? else {
                    return Ok(None);
                };
                let Some(tail) = self.syntax(*xs, depth + 1, written)? else {
                    return Ok(None);
                };
                let head = self.k.push(Node::App(cons, first));
                return Ok(Some(self.k.push(Node::App(head, tail))));
            }
            Term::Call(name, args) => (name, args),
            _ => return Ok(None),
        };
        let Ok(mut head) = self.k.lookup(name) else {
            return Ok(None);
        };
        let count = self.result.fields.get(&slot).map_or(args.len(), Vec::len);
        if count > self.signatures.parameters(self.k, name)?.len() {
            return Ok(None);
        }
        if count > MAX_CHECK_DEPTH - depth {
            return Err("query type argument too deep to infer implicit fields".into());
        }
        for i in 0..count {
            let Some(x) = self
                .result
                .fields
                .get(&slot)
                .map_or_else(|| Some(args[i]), |xs| xs[i])
            else {
                continue;
            };
            let Some(value) = self.syntax(x, depth + count - i, written)? else {
                return Ok(None);
            };
            head = self.k.push(Node::App(head, value));
            if self.signatures.fields[name].implicit[i] {
                written.insert(head);
            }
        }
        Ok(Some(head))
    }

    // A demanded argument can itself have a dependent domain. Markers
    // are allocated in telescope order, so dependencies always go back.
    fn force(&mut self, head: Id) -> Result<Option<Id>, String> {
        let mut pending = vec![head];
        while let Some(marker) = pending.pop() {
            let Some(Prior::Suspended {
                slot,
                mut domain,
                grade,
            }) = self.prefix.get(&marker).copied()
            else {
                continue;
            };
            if !self.k.fixed_under(domain, 0) {
                let mut bindings = Vec::new();
                let mut missing = None;
                crate::elab::any_symbol(self.k, domain, &mut |key| {
                    match self.prefix.get(&key) {
                        Some(Prior::Checked(value)) => bindings.push((key, *value)),
                        _ => missing = Some(key),
                    }
                    missing.is_some()
                })?;
                if let Some(key) = missing {
                    if self.prefix.contains_key(&key) {
                        pending.extend([marker, key]);
                    } else {
                        self.prefix.remove(&marker);
                    }
                    continue;
                }
                domain = crate::elab::instantiate_domain(self.k, domain, &bindings)?;
            }
            let mark = self.k.mark();
            let mut written = HashSet::new();
            if let Some(raw) = self.syntax(slot, 1, &mut written)? {
                if let Ok(value) =
                    crate::elab::in_source(self.k, &written, raw, Some(domain), self.scope)
                {
                    if self
                        .k
                        .check_closed(value, domain, grade != Qty::Zero)
                        .is_ok()
                    {
                        self.prefix.insert(marker, Prior::Checked(value));
                        continue;
                    }
                }
            }
            // Names already passed lexical resolution. A rejected shape
            // probe cannot restore fuel, mask cancellation or supply a term.
            self.k.discard_failed(mark);
            self.k.tick()?;
            self.prefix.remove(&marker);
        }
        Ok(match self.prefix.get(&head) {
            Some(Prior::Checked(value)) => Some(*value),
            _ => None,
        })
    }

    // Keep a prior argument neutral unless it reaches the head of a
    // domain we have to inspect. In particular, a rigid family F xs
    // gives the same answer for every xs, even an open or very long list.
    fn shape(&mut self, ty: Id) -> Result<Id, String> {
        Ok(self.expose(ty)?.0)
    }

    fn expose(&mut self, mut ty: Id) -> Result<(Id, Id), String> {
        loop {
            let syntax = ty;
            ty = self.k.whnf(ty)?;
            let mut head = ty;
            while let Node::App(f, _) = self.k.node(head) {
                head = f;
            }
            if !matches!(self.k.node(head), Node::Symbol(_)) {
                return Ok((ty, syntax));
            }
            let Some(value) = self.force(head)? else {
                return Ok((ty, syntax));
            };
            let mut args = Vec::new();
            while let Node::App(f, x) = self.k.node(ty) {
                args.push(x);
                ty = f;
            }
            ty = value;
            for x in args.into_iter().rev() {
                ty = self.k.push(Node::App(ty, x));
            }
        }
    }

    // Keep caller coordinates and visible names, even when unfolding
    // a name would expose a private constant in its defining module.
    fn record_index(&mut self, marker: Id, value: Id) -> Result<bool, String> {
        if !self.open_indices.contains(&marker) {
            return Ok(false);
        }
        let Some(field) = self.field(value, 0)? else {
            return Ok(false);
        };
        let (slot, i) = self.parameters[&marker];
        self.result.indices.push((slot, i, field));
        Ok(true)
    }

    // A rigid partial application can expose a function type mentioning
    // earlier erased parameters. Use the original remaining telescope.
    // Only holes in the expected type are flexible.
    fn callback(&mut self, actual: Id, expected: Id) -> Result<(), String> {
        let mut wanted = BTreeSet::new();
        let mut prior = BTreeSet::new();
        crate::elab::any_symbol(self.k, expected, &mut |m| {
            if self.omitted_types.contains(&m) {
                wanted.insert(m);
            } else {
                prior.insert(m);
            }
            false
        })?;
        if wanted.is_empty() {
            return Ok(());
        }
        if !self.k.fixed_under(actual, 0) {
            crate::elab::any_symbol(self.k, actual, &mut |m| {
                prior.insert(m);
                false
            })?;
        }
        let mut bindings = Vec::new();
        for marker in prior {
            let Some(value) = self.force(marker)? else {
                return Ok(());
            };
            bindings.push((marker, value));
        }
        let mark = self.k.mark();
        let count = wanted.len();
        let result = (|| {
            let (actual, goal) = if bindings.is_empty() {
                (actual, expected)
            } else {
                (
                    crate::elab::instantiate_domain(self.k, actual, &bindings)?,
                    crate::elab::instantiate_domain(self.k, expected, &bindings)?,
                )
            };
            crate::elab::callback_fields(self.k, self.scope, goal, actual, wanted.into_iter())
        })();
        let Ok(fields) = result else {
            self.k.discard_failed(mark);
            self.k.tick()?;
            return Ok(());
        };
        if fields.len() != count {
            return Ok(());
        }
        let mut inferred = Vec::new();
        for (marker, value) in fields {
            if !self.k.fixed_under(value, 0) {
                return Ok(());
            }
            let Some(field) = self.field(value, 0)? else {
                return Ok(());
            };
            let (slot, i) = self.parameters[&marker];
            inferred.push((slot, i, field));
        }
        self.result.inferred.extend(inferred);
        Ok(())
    }

    // A checked child with result F actual inhabits F expected only
    // when their indices agree. Descend through common free constructor
    // heads. Flexible applications and unsolved computations stay opaque.
    fn index_equations(&mut self, actual: Id, expected: Id) -> Result<(), String> {
        let mut pairs = vec![(actual, expected)];
        while let Some((left, right)) = pairs.pop() {
            self.k.tick()?;
            if left == right || self.k.fixed_under(left, 0) && self.k.fixed_under(right, 0) {
                continue;
            }
            if self.record_index(left, right)? || self.record_index(right, left)? {
                continue;
            }
            let x = self.k.whnf(left)?;
            let y = self.k.whnf(right)?;
            if (left, right) != (x, y) {
                pairs.push((x, y));
                continue;
            }
            // A written prior parameter can hide the constructor that
            // determines a deeper index. Force only that demand and only
            // after LF has checked the parameter in its own domain.
            if let Some((key, term)) = [(left, right), (right, left)]
                .into_iter()
                .find(|(m, t)| self.prefix.contains_key(m) && !self.k.fixed_under(*t, 0))
            {
                if crate::elab::any_symbol(self.k, term, &mut |id| self.open_indices.contains(&id))?
                {
                    if let Some(resolved) = self.force(key)? {
                        pairs.push((resolved, term));
                    }
                    continue;
                }
            }
            // An unmatched partial spine supplies no equation. Peel
            // both spines at once, requiring identical rigid heads.
            let start = pairs.len();
            let (mut l, mut r) = (left, right);
            while let (Node::App(f, x), Node::App(g, y)) = (self.k.node(l), self.k.node(r)) {
                self.k.tick()?;
                pairs.push((x, y));
                (l, r) = (f, g);
            }
            if l != r || self.k.rigid_head(l) != Some(l) {
                pairs.truncate(start);
            }
        }
        Ok(())
    }

    fn visit(&mut self, root: Id) -> Result<(), String> {
        // The static signature cannot describe a returned function.
        // Each suffix must follow the checked, substituted type.
        struct Suffix {
            start: usize,
            expected: Option<Id>,
        }
        enum Work {
            Enter(Id, Option<Id>, usize, Id, usize),
            Spine(Id, usize, Option<Id>, Option<Id>, Option<Suffix>),
        }
        use Work::*;
        let mut pending = vec![Enter(root, Some(TYPE), 0, root, 0)];
        let mut determined = HashMap::new();
        let mut uses = BTreeMap::<Id, Vec<_>>::new();
        while let Some(task) = pending.pop() {
            if self.result.conflict {
                return Ok(());
            }
            let (slot, i, ty, goal, mut suffix) = match task {
                Enter(slot, expected, lists, parent, pos) => {
                    // A named scalar can constrain a selected type just
                    // like a signed literal or a computed expression.
                    let node = &self.frame.nodes[slot];
                    if matches!(node, Term::Free)
                        && (self.conditional || !self.frame.vars.is_empty())
                    {
                        if let Some(ty) = expected {
                            uses.entry(slot).or_default().push((ty, lists, parent, pos));
                        }
                    }
                    if self.conditional && matches!(node, Term::Num(_) | Term::Integer(_)) {
                        if let Some(ty) = self.domain(expected, lists)? {
                            if !matches!(ty, NAT | crate::lf::INT)
                                && (ty == TYPE || self.k.rigid_head(ty).is_some())
                            {
                                self.result.conflict = true;
                                return Ok(());
                            }
                        }
                    }
                    let scalar = match node {
                        Term::Integer(_) => true,
                        Term::Call(name, args) => {
                            args.is_empty()
                                || self.frame.applied.contains_key(&slot)
                                || crate::anf::arithmetic(name, args.len()).is_some()
                                || matches!(
                                    (name.as_str(), args.len()),
                                    ("add" | "mul", 2) | ("of_nat", 1)
                                )
                        }
                        _ => false,
                    };
                    if scalar {
                        if let Some(domain) = self.domain(expected, lists)? {
                            let parameter = self.parameters.get(&domain).copied();
                            if parameter.is_some()
                                || domain == NAT
                                    && (self.conditional || !matches!(node, Term::Integer(_)))
                            {
                                self.result.demands.push(Demand {
                                    parent,
                                    expression: slot,
                                    parameter,
                                });
                            }
                        }
                    }
                    let (name, args) = match node {
                        Term::Call(name, args) => (name, args),
                        Term::Cons(_, x, xs) => {
                            if let (Some(term), Some((_, cons))) =
                                (self.actual.remove(&slot), self.k.list_ops())
                            {
                                if let Node::App(cell, tail) = self.k.node(term) {
                                    if let Node::App(at, item) = self.k.node(cell) {
                                        if matches!(self.k.node(at), Node::App(f, _) if f == cons) {
                                            self.actual.insert(*x, item);
                                            self.actual.insert(*xs, tail);
                                        }
                                    }
                                }
                            }
                            // A list's head receives its element domain.
                            // Its tail retains the whole list domain.
                            pending.push(Enter(*xs, expected, lists, parent, pos));
                            pending.push(Enter(*x, expected, lists + 1, parent, pos));
                            continue;
                        }
                        Term::Apply(_, args) => {
                            pending.extend(args.iter().rev().map(|&x| Enter(x, None, 0, slot, 0)));
                            continue;
                        }
                        _ => continue,
                    };
                    if expected.is_some_and(|t| !self.k.fixed_under(t, 0)) {
                        let fields = self.signatures.parameters(self.k, name)?;
                        let short = fields.len() > args.len()
                            && fields.iter().filter(|&&b| !b).count() == args.len();
                        if (short || fields.len() == args.len() && fields.contains(&true))
                            && self
                                .domain(expected, lists)?
                                .is_some_and(|ty| self.parameters.contains_key(&ty))
                        {
                            self.result.neutral.push(slot);
                            continue;
                        }
                    }
                    if let Some(fields) = self.align(slot, name, args, expected, lists, None)? {
                        self.result.fields.insert(slot, fields);
                    }
                    let head = self.k.lookup(name).ok();
                    let count = self.result.fields.get(&slot).map_or(args.len(), Vec::len);
                    let suffix = if head.is_some()
                        && (slot != root || self.frame.braced.contains_key(&slot))
                        && count > self.signatures.fields[name].implicit.len()
                    {
                        Some(Suffix {
                            start: self.signatures.fields[name].implicit.len(),
                            expected: self.domain(expected, lists)?,
                        })
                    } else {
                        None
                    };
                    if let Some(id) =
                        head.filter(|_| self.conditional && slot != root && suffix.is_none())
                    {
                        if let Some(goal) = self.domain(expected, lists)? {
                            if !self.compatible(id, count, goal)? {
                                self.result.conflict = true;
                                return Ok(());
                            }
                        }
                    }
                    if let Some(term) = self.actual.remove(&slot) {
                        let mut spine = Vec::new();
                        let term = self.k.read_spine(term, &mut spine)?;
                        if Some(term) == head && spine.len() == count {
                            for (i, x) in spine.into_iter().enumerate() {
                                self.observed.insert((slot, i), x);
                            }
                        }
                    }
                    if let Some(id) = head.filter(|_| {
                        slot != root && {
                            let fields = &self.signatures.fields[name].implicit;
                            fields.len() == count && fields.contains(&true)
                        }
                    }) {
                        for (i, value) in self.result_fields(
                            id,
                            ResultTelescope::Declared,
                            count,
                            expected,
                            lists,
                        )? {
                            // Only an omitted binder on the immediate child
                            // may use its parent's declared domain. Keep all
                            // written parameters and visible aliases intact.
                            if lists == 0
                                && self
                                    .result
                                    .fields
                                    .get(&slot)
                                    .is_some_and(|xs| xs[i].is_none())
                                && self
                                    .k
                                    .spelling(value)
                                    .is_some_and(|s| !visible(self.scope, s))
                            {
                                if let Term::Call(owner, _) = &self.frame.nodes[parent] {
                                    let forced = ForcedType {
                                        parent: owner.clone(),
                                        position: pos,
                                        child: name.clone(),
                                        arity: count,
                                        field: i,
                                    };
                                    if forced.resolve(self.k, self.scope)? == Some(value) {
                                        self.result.forced.push((slot, forced));
                                    }
                                }
                            }
                            determined.insert((slot, i), value);
                        }
                    }
                    if let (Some(id), Some((nil, cons))) = (head, self.k.list_ops()) {
                        if id == nil && count == 1 || id == cons && count == 3 {
                            self.result.lists.push(slot);
                        }
                    }
                    let ty = head.map(|h| self.k.constant_type(h));
                    let goal = if slot != root && head.is_some() {
                        let sig = &self.signatures.fields[name];
                        let implicit = &sig.implicit;
                        let indices = !self.open_indices.is_empty()
                            || implicit.contains(&true)
                            || sig.result_parameter.is_some() && implicit.len() == count;
                        let callback = !self.omitted_types.is_empty() && implicit.len() > count;
                        if indices || callback {
                            self.domain(expected, lists)?
                                .filter(|&t| match self.k.node(t) {
                                    Node::App(..) => indices && self.k.rigid_head(t).is_some(),
                                    Node::Pi(..) => callback && !self.k.fixed_under(t, 0),
                                    _ => false,
                                })
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    // A visible operand can constrain a caller index via a
                    // private name or computation. Preserve its occurrence
                    // for conversion once the branch has selected the index.
                    if let Some(domain) = goal.filter(|&t| {
                        !self.open_indices.is_empty()
                            && !self.k.fixed_under(t, 0)
                            && matches!(self.k.node(t), Node::App(..))
                    }) {
                        if crate::elab::any_symbol(self.k, domain, &mut |id| {
                            self.open_indices.contains(&id)
                        })? {
                            self.result.operands.push(Site {
                                variable: slot,
                                parent,
                                position: pos,
                                layers: lists,
                            });
                        }
                    }
                    (slot, 0, ty, goal, suffix)
                }
                Spine(slot, i, ty, goal, suffix) => (slot, i, ty, goal, suffix),
            };
            let Term::Call(name, args) = &self.frame.nodes[slot] else {
                unreachable!()
            };
            let aligned = self.result.fields.get(&slot).map_or(args.len(), Vec::len);
            if let Some(s) = suffix.as_mut().filter(|s| s.start == i && i < aligned) {
                // The pending suffix still contains only written slots.
                // Earlier fields may include omitted implicit arguments.
                let start = args.len() - (aligned - i);
                let shape = self.shape(ty.ok_or("expected a function result")?)?;
                let (sig, _) = Signatures::telescope(self.k, shape)?;
                if sig.implicit.is_empty() {
                    if self.conditional {
                        self.result.conflict = true;
                        return Ok(());
                    }
                    if self.frame.braced.contains_key(&slot) {
                        return Err(format!(
                            "unexpected braced argument or wrong arity for {name}"
                        ));
                    }
                    // Opaque positional applications can still fail by
                    // ordinary matching against a checked declaration.
                    suffix = None;
                } else {
                    if let Some(fields) = self.align(
                        slot,
                        name,
                        &args[start..],
                        s.expected,
                        0,
                        Some((start, &sig)),
                    )? {
                        let prefix = self
                            .result
                            .fields
                            .entry(slot)
                            .or_insert_with(|| args[..i].iter().copied().map(Some).collect());
                        prefix.truncate(i);
                        prefix.extend(fields);
                    }
                    s.start += sig.implicit.len();
                }
            }
            let fields = self.result.fields.get(&slot);
            let count = fields.map_or(args.len(), Vec::len);
            if i == count {
                if let Some(expected) = suffix.and_then(|s| s.expected) {
                    if !self.compatible_result(ty.ok_or("expected a function result")?, expected)? {
                        if self.conditional {
                            self.result.conflict = true;
                            return Ok(());
                        }
                        return Err(format!("type mismatch in query application of {name}"));
                    }
                }
                if let (Some(result), Some(expected)) = (ty, goal) {
                    if matches!(self.k.node(expected), Node::Pi(..)) {
                        self.callback(result, expected)?;
                    } else if !self.open_indices.is_empty() {
                        self.index_equations(result, expected)?;
                    }
                }
                continue;
            }
            let supplied = fields.map_or_else(|| Some(args[i]), |xs| xs[i]);
            let observed = self.observed.remove(&(slot, i));
            if let (Some(x), Some(value)) = (supplied, observed) {
                self.actual.insert(x, value);
            }
            let shape = ty.map(|t| self.shape(t)).transpose()?;
            let binder = shape.map(|t| self.k.node(t));
            if suffix.is_some() && i >= self.signatures.fields[name].implicit.len() {
                self.k.tick()?;
                if matches!(binder, Some(Node::Pi(_, _, _, Binder::Implicit))) {
                    self.result.returned.push((slot, i));
                }
            }
            let Some(Node::Pi(grade, domain, body, binder)) = binder else {
                pending.push(Spine(slot, i + 1, None, None, suffix));
                if let Some(x) = supplied {
                    pending.push(Enter(x, None, 0, slot, 0));
                }
                continue;
            };
            if grade == Qty::Many && binder == Binder::Implicit && self.k.has_classes() {
                if let Some((class, carrier)) = self.k.class_goal(domain)? {
                    if supplied.is_some() {
                        return Err(format!(
                            "cannot supply an explicit dictionary for {}",
                            self.k.render(class, 1)
                        ));
                    }
                    // A written carrier may itself be a checked abbreviation.
                    // Force its earlier coordinate, never the dictionary slot.
                    let carrier = self.force(carrier)?.unwrap_or(carrier);
                    let value = if let Some(&(owner, field)) = self.parameters.get(&carrier) {
                        Dictionary::Deferred {
                            class,
                            carrier: Field::Prior(owner, field),
                        }
                    } else if let Some(id) = self.k.instance(class, carrier, Some(self.scope))? {
                        Dictionary::Selected(id)
                    } else if self.conditional {
                        self.result.conflict = true;
                        return Ok(());
                    } else {
                        return Err(format!(
                            "no instance for {} {}",
                            self.k.render(class, 1),
                            self.k.render(carrier, 4)
                        ));
                    };
                    self.result.dictionaries.push((slot, i, value));
                }
            }
            let mut inferred = determined.remove(&(slot, i));
            if let Some(marker) = inferred.filter(|id| self.parameters.contains_key(id)) {
                if let Some(value) = self.force(marker)? {
                    inferred = Some(value);
                }
            }
            // A supplied erased type can be the whole result whether or
            // not its binder has braces. An explicit field never acquires
            // a value from this check: only its return telescope may grow.
            let sig = &self.signatures.fields[name];
            let whole = grade == Qty::Zero
                && domain == TYPE
                && sig.result_parameter == Some(i)
                && count == sig.implicit.len();
            let target = if whole && binder != Binder::Implicit {
                goal
            } else {
                inferred
            };
            if let Some(value) = target {
                if let Some(field) = self.field(value, 0)? {
                    let checked = match supplied {
                        Some(x) if domain == TYPE && self.k.fixed_under(value, 0) => {
                            let whole = whole.then(|| self.k.lookup(name)).transpose()?;
                            self.check_type(x, value, whole, inferred.is_some())?
                        }
                        _ => None,
                    };
                    if let Some(extra) = checked {
                        if !extra.is_empty() {
                            let expanded = self
                                .result
                                .fields
                                .entry(slot)
                                .or_insert_with(|| args.iter().copied().map(Some).collect());
                            for v in extra {
                                determined.insert((slot, expanded.len()), v);
                                expanded.push(None);
                            }
                            suffix = Some(Suffix {
                                start: expanded.len(),
                                expected: Some(value),
                            });
                        }
                    } else if inferred.is_some() {
                        self.result.inferred.push((slot, i, field));
                    }
                }
            }
            if i + 1 < count || goal.is_some() || suffix.is_some() {
                let rest = if let Some(item) = inferred.filter(|_| supplied.is_none()) {
                    self.k.subst(body, item)?
                } else if self.k.fixed_under(body, 0) {
                    body
                } else {
                    let marker = self.k.symbol("_".into());
                    self.parameters.insert(marker, (slot, i));
                    // A later operand can constrain a written variable at
                    // any grade. Omission still requires an erased implicit
                    // binder. Never solve a supplied type by this rule.
                    let omitted =
                        supplied.is_none() && binder == Binder::Implicit && grade == Qty::Zero;
                    if omitted
                        || supplied.is_some_and(|x| matches!(self.frame.nodes[x], Term::Free))
                    {
                        let ty = self.k.whnf(domain)?;
                        if omitted && ty == TYPE {
                            self.omitted_types.insert(marker);
                        } else if self.k.rigid_head(ty).is_some() {
                            self.open_indices.insert(marker);
                        }
                    }
                    if let Some(value) = observed.filter(|&v| {
                        domain == TYPE
                            && self.k.fixed_under(v, 0)
                            && supplied.is_none_or(|x| matches!(self.frame.nodes[x], Term::Free))
                    }) {
                        self.prefix.insert(marker, Prior::Checked(value));
                    } else if let Some(slot) = supplied {
                        self.prefix.insert(
                            marker,
                            Prior::Suspended {
                                slot,
                                domain,
                                grade,
                            },
                        );
                    }
                    self.k.subst(body, marker)?
                };
                pending.push(Spine(slot, i + 1, Some(rest), goal, suffix));
            }
            if let Some(x) = supplied {
                pending.push(Enter(x, Some(domain), 0, slot, i));
            }
        }
        // Only repeated source variables at potentially dependent
        // positions need the post-alignment domain check.
        if !self.parameters.is_empty() {
            for (variable, sites) in uses {
                if sites.len() < 2 || sites.iter().all(|&(ty, ..)| self.k.fixed_under(ty, 0)) {
                    continue;
                }
                for (_, layers, parent, position) in sites {
                    let Term::Call(name, _) = &self.frame.nodes[parent] else {
                        continue;
                    };
                    // Computation inputs use their own promotion rules.
                    if self
                        .k
                        .lookup(name)
                        .is_ok_and(|id| self.k.polynomial_head(id) || self.k.comparison_head(id))
                    {
                        continue;
                    }
                    self.result.domains.push(Site {
                        variable,
                        parent,
                        position,
                        layers,
                    });
                }
            }
        }
        Ok(())
    }
}

impl Query {
    // ANF has already numbered source variables and computations. Fresh
    // implicit fields occupy new slots, so sharing and input order survive.
    pub(super) fn expand(
        &mut self,
        k: &mut Kernel,
        expansions: Expansions,
        ids: &[Id],
        signed: &[bool],
    ) -> Result<(), String> {
        self.lists = expansions.lists.into_iter().map(|i| ids[i]).collect();
        if !expansions.returned.is_empty() {
            let mut positions: Vec<_> = expansions
                .returned
                .into_iter()
                .map(|(slot, i)| (ids[slot], i))
                .collect();
            positions.sort_unstable();
            self.returned = positions;
        }
        if !expansions.fields.is_empty() {
            let mut pattern = self.nodes.clone();
            // Source applications are numbered children first. Allocate
            // holes in the original outer-to-inner search order.
            for (slot, args) in expansions.fields.into_iter().rev() {
                let mut expanded = Vec::new();
                for arg in args {
                    expanded.push(match arg {
                        Some(x) => ids[x],
                        None => {
                            let fresh = pattern.len();
                            pattern.push(Term::Free);
                            fresh
                        }
                    });
                }
                let Term::Call(_, xs) = &mut pattern[ids[slot]] else {
                    return Err("expected a declared LF application".into());
                };
                *xs = expanded;
            }
            for (slot, forced) in expansions.forced {
                let hole = Field::Prior(slot, forced.field).lower(k, ids, &mut pattern);
                self.forced.push((hole, Box::new(forced)));
            }
            for (slot, position, evidence) in expansions.dictionaries {
                let hole = Field::Prior(slot, position).lower(k, ids, &mut pattern);
                let value = evidence.map(|field| field.lower(k, ids, &mut pattern));
                pattern[hole] = Term::Dictionary(value);
            }
            self.pattern = Some(pattern);
        }
        for (fields, make) in [
            (
                expansions.inferred,
                FieldConstraint::Element as fn(Id, Id) -> FieldConstraint,
            ),
            (expansions.indices, FieldConstraint::Index),
        ] {
            if fields.is_empty() {
                continue;
            }
            let nodes = self.pattern.get_or_insert_with(|| self.nodes.clone());
            for (slot, i, field) in fields {
                let value = field.lower(k, ids, nodes);
                let Term::Call(_, args) = &nodes[ids[slot]] else {
                    unreachable!()
                };
                self.fields.push(make(args[i], value));
            }
        }

        if !expansions.domains.is_empty() {
            let mut sites = expansions.domains;
            for site in &mut sites {
                site.parent = ids[site.parent];
            }
            sites.sort_unstable_by_key(|site| (site.parent, site.position));
            let mark = k.mark();
            let check = self.shared_domains(k, &sites);
            k.discard_failed(mark);
            if check? {
                self.fields
                    .push(FieldConstraint::Domain(self.domains.len()));
                self.domains.push(DomainCheck::Shared(sites));
            }
        }
        if !expansions.operands.is_empty() {
            let mut sites = expansions.operands;
            for site in &mut sites {
                site.parent = ids[site.parent];
                site.variable = ids[site.variable];
            }
            sites.sort_unstable_by_key(|site| (site.parent, site.position));
            self.fields
                .push(FieldConstraint::Domain(self.domains.len()));
            self.domains.push(DomainCheck::Operands(sites));
        }
        // An arithmetic parent became a temporary, so its own context
        // determines the sort. Promoted comparisons now accept integers.
        let mut roots = Vec::new();
        for demand in expansions.demands {
            let Term::Call(name, _) = &self.nodes[ids[demand.parent]] else {
                continue;
            };
            if matches!(name.as_str(), "int_lt" | "int_ne") {
                continue;
            }
            let domain = if let Some((head, pos)) = demand.parameter {
                let Term::Call(_, args) = &self.pattern()[ids[head]] else {
                    return Err("missing query type argument".into());
                };
                Some(args[pos])
            } else {
                None
            };
            if signed[demand.expression] {
                self.computed.signed.push(domain);
            } else {
                roots.push((ids[demand.expression], domain));
            }
        }
        self.resolve_operands(k, roots)
    }
}

impl Program {
    pub fn rigid_head(&self, name: &str) -> Option<Id> {
        self.signatures.rigid.get(name).copied()
    }

    pub fn has_lf_owner(&self, name: &str, arity: usize) -> bool {
        self.signatures
            .fields
            .get(name)
            .is_some_and(|sig| sig.implicit.len() == arity)
            && self
                .rigid_head(name)
                .is_some_and(|head| self.resolution.contains_key(&Some(head)))
    }

    pub fn returns_nat(&self, name: &str, arity: usize) -> bool {
        self.signatures
            .fields
            .get(name)
            .is_some_and(|sig| sig.natural && sig.implicit.len() == arity)
    }

    pub fn domain(&self, name: &str, field: usize) -> Element {
        self.signatures
            .fields
            .get(name)
            .and_then(|sig| sig.domains.get(field))
            .copied()
            .unwrap_or_default()
    }

    pub fn element(&self, name: &str, arity: usize) -> Element {
        self.signatures
            .fields
            .get(name)
            .filter(|sig| sig.implicit.len() == arity)
            .map(|sig| sig.value)
            .unwrap_or_default()
    }

    pub fn dictionary(&self, name: &str, i: usize) -> bool {
        self.signatures
            .fields
            .get(name)
            .is_some_and(|sig| sig.dictionaries.binary_search(&i).is_ok())
    }

    pub fn resolve_dictionary(
        &self,
        k: &mut Kernel,
        class: Id,
        carrier: &str,
        left: &mut usize,
    ) -> Result<Option<Id>, String> {
        k.isolated(left, |k| {
            k.tick()?;
            let Ok(ty) = k.lookup(carrier) else {
                return Ok(None);
            };
            if !visible(&self.scope, carrier)
                || !matches!(k.node(ty), Node::Const)
                || k.constant_type(ty) != TYPE
            {
                return Ok(None);
            }
            k.instance(class, ty, Some(&self.scope))
        })
    }

    pub fn implicit(&self, name: &str, i: usize) -> bool {
        self.signatures
            .fields
            .get(name)
            .and_then(|sig| sig.implicit.get(i))
            .copied()
            .unwrap_or(false)
    }

    // Once closed scalars have been reified, check the remaining names
    // at every depth. A private index may be inside a constructed result.
    pub(super) fn resolve_visibility(
        &mut self,
        k: &mut Kernel,
        visible: impl Fn(&str) -> bool,
        dependent: bool,
    ) -> Result<(), String> {
        let mut sorts = HashMap::new();
        let fields = self
            .queries
            .iter()
            .any(|q| !q.fields.is_empty() || q.delayed.is_some());
        for c in self.clauses.iter_mut().filter(|c| c.constructor.is_some()) {
            if (k.list_ops().is_some() || k.has_classes()) && !c.spine.is_empty() {
                if let Some(name) = c.constructor.as_deref().filter(|name| visible(name)) {
                    self.signatures.parameters(k, name)?;
                }
            }
            for (i, node) in c.nodes.iter().enumerate() {
                if let Term::Call(name, args) = node {
                    if !visible(name) {
                        c.indices.push((i, HeadIndex::Private));
                        continue;
                    }
                    if !args.is_empty() || k.list_ops().is_some() || fields {
                        self.signatures.parameters(k, name)?;
                    } else if !self.signatures.rigid.contains_key(name) {
                        // A bare constructor may occur only in a clause.
                        if let Ok(decl) = k.lookup(name) {
                            self.signatures.record_head(k, name, decl);
                        }
                    }
                    if args.is_empty() && dependent && k.declared(name) {
                        // A type selected by a constructor can itself be
                        // nested. Only visible, checked sorts can resolve it.
                        let decl = k.lookup(name)?;
                        if k.constant_type(decl) == TYPE {
                            let sort = match sorts.entry(decl) {
                                std::collections::hash_map::Entry::Occupied(e) => *e.get(),
                                std::collections::hash_map::Entry::Vacant(e) => {
                                    *e.insert(k.whnf(decl)?)
                                }
                            };
                            match sort {
                                NAT => c.indices.push((i, HeadIndex::NatType)),
                                crate::lf::INT => c.indices.push((i, HeadIndex::IntType)),
                                _ => (),
                            }
                        }
                    }
                }
            }
            c.indices.sort_unstable_by_key(|&(i, _)| i);
            c.indices.dedup_by_key(|v| v.0);
        }
        Ok(())
    }
}

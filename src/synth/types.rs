//! A free erased type is another choice on the current address. A layer
//! counts connectives and nonempty family spines. Additional family
//! arguments share the same remaining depth across all parameters.
use super::{Binder, Hypotheses, Id, Plan, Premises, Qty, Search, SpineSet, Target, TYPE};
use crate::lf::Node::*;

#[derive(Clone, Copy)]
pub(super) struct Origin {
    pub head: Id,
    pub ty: Id,
    pub height: Option<usize>,
}

#[derive(Clone, Default)]
pub(super) struct Overlap {
    pub indexed: Vec<(Id, usize)>,
    origin: Option<Origin>,
    short: Vec<Id>,
}

pub(super) struct Open {
    pub direct: bool,
    pub carriers: Option<Vec<Id>>,
    pub origin: Option<Origin>,
    pub ty: Id,
    pub goal: Id,
    pub available: Vec<Qty>,
    pub prefix: Vec<Id>,
    pub remaining: usize,
}

// An open slot is redundant only when the checked short tuples cover
// every possible producer. Compute this index once per lexical atom set.
// A missing family is empty. A producer with premises, hidden binders,
// or a flexible head prevents the corresponding proof of coverage.
#[derive(Default)]
pub(super) struct Producers {
    indexed: bool,
    unknown: bool,
    rules: std::collections::HashSet<Id>,
}

impl Producers {
    pub(super) fn covered(
        &mut self,
        s: &mut Search<'_>,
        atoms: &[Id],
        fields: &[Option<Id>],
    ) -> Result<bool, String> {
        if !self.indexed {
            self.indexed = true;
            for &atom in atoms {
                s.k.tick()?;
                let Some(ty) = s.atom_type(atom) else {
                    self.unknown = true;
                    break;
                };
                let mut out = s.k.whnf(ty)?;
                let mut applied = false;
                while let Pi(_, _, body, _) = s.k.node(out) {
                    applied = true;
                    out = s.k.whnf(body)?;
                }
                let Some(family) = s.k.rigid_head(out) else {
                    self.unknown = true;
                    break;
                };
                if applied {
                    self.rules.insert(family);
                }
            }
        }
        Ok(!self.unknown
            && fields
                .iter()
                .all(|f| f.is_some_and(|id| !self.rules.contains(&id))))
    }
}

struct TypeNames {
    atoms: Vec<Id>,
    families: Vec<(Id, Id)>,
    objects: Vec<(Id, Id)>,
    functions: Vec<(Id, Id)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Arguments {
    Any,
    Atomic,
    NeedsCall,
}

enum Operand {
    Ready(Id, Id),
    Apply(Id, Id, Option<Arguments>),
}

struct Call {
    head: Id,
    body: Id,
    goal: Option<Id>,
    args: Arguments,
}

// Every application, including those nested inside a computed
// index, shares the same decoder and depth allowance.
struct IndexDraw<'a> {
    names: &'a TypeNames,
    depth: usize,
    remaining: &'a mut usize,
    d: &'a mut crate::decoder::Decoder,
    pool: &'a mut crate::number::Pool,
    matching: Vec<(Id, Id)>,
}

impl IndexDraw<'_> {
    fn spend(&mut self) -> bool {
        if *self.remaining == 0 {
            self.d.unresolved();
            return false;
        }
        *self.remaining -= 1;
        !self.d.defer(*self.remaining)
    }

    fn choose(
        &mut self,
        k: &mut crate::lf::Kernel,
        domain: Option<Id>,
        allow_call: bool,
    ) -> Result<Option<Operand>, String> {
        if domain == Some(TYPE) {
            let atoms = &self.names.atoms;
            return Ok(self
                .d
                .lf_uniform(k, atoms.len(), self.pool)
                .map(|i| Operand::Ready(atoms[i], TYPE)));
        }
        let args = if let Some(want) = domain {
            self.matching.clear();
            for &(arg, ty) in &self.names.objects {
                k.tick()?;
                if k.equal_at(want, ty, self.depth)? {
                    self.matching.push((arg, ty));
                }
            }
            &self.matching
        } else {
            &self.names.objects
        };
        let count = args.len() + usize::from(allow_call && !self.names.functions.is_empty());
        if count == 0 {
            return Ok(None);
        }
        let Some(i) = self.d.lf_uniform(k, count, self.pool) else {
            return Ok(None);
        };
        if let Some(&(term, ty)) = args.get(i) {
            return Ok(Some(Operand::Ready(term, ty)));
        }
        let functions = &self.names.functions;
        let Some(i) = self.d.lf_uniform(k, functions.len(), self.pool) else {
            return Ok(None);
        };
        let (head, ty) = functions[i];
        Ok(Some(Operand::Apply(head, ty, None)))
    }

    // A frame is one paid application awaiting its operand. The
    // dependent result determines the next domain only on return.
    fn operand(
        &mut self,
        k: &mut crate::lf::Kernel,
        mut want: Option<Id>,
    ) -> Result<Option<(Id, Id)>, String> {
        let mut pending: Vec<Call> = Vec::new();
        let mut next = self.choose(k, want, true)?;
        while let Some(step) = next {
            next = match step {
                Operand::Apply(head, ty, args) => {
                    let Pi(_, dom, body, Binder::Named(_) | Binder::Arrow) = k.node(ty) else {
                        return Ok(None);
                    };
                    k.tick()?;
                    if !self.spend() {
                        return Ok(None);
                    }
                    // A multi-argument function gets one branch for
                    // all atomic tuples, so their combined mass does
                    // not shrink exponentially with arity. A nested
                    // call discharges the other branch's requirement.
                    let args = if let Some(args) = args {
                        args
                    } else {
                        if let Some(parent) = pending.last_mut() {
                            parent.args = Arguments::Any;
                        }
                        if matches!(k.node(body), Pi(_, _, _, Binder::Named(_) | Binder::Arrow)) {
                            match self.d.lf_uniform(k, 2, self.pool) {
                                Some(0) => Arguments::Atomic,
                                Some(_) => Arguments::NeedsCall,
                                None => return Ok(None),
                            }
                        } else {
                            Arguments::Any
                        }
                    };
                    pending.push(Call {
                        head,
                        body,
                        goal: want,
                        args,
                    });
                    want = Some(dom);
                    self.choose(k, want, args != Arguments::Atomic)?
                }
                Operand::Ready(arg, ty) => {
                    let Some(call) = pending.pop() else {
                        return Ok(Some((arg, ty)));
                    };
                    let term = k.push(App(call.head, arg));
                    let ty = k.subst(call.body, arg)?;
                    want = call.goal;
                    let fits = match want {
                        Some(target) => k.equal_at(ty, target, self.depth)?,
                        None => true,
                    };
                    let mut apply = !fits || call.args == Arguments::NeedsCall;
                    // A partial function may itself be the requested index.
                    if !apply && matches!(k.node(ty), Pi(_, _, _, Binder::Named(_) | Binder::Arrow))
                    {
                        let Some(i) = self.d.lf_uniform(k, 2, self.pool) else {
                            return Ok(None);
                        };
                        apply = i != 0;
                    }
                    Some(if apply {
                        Operand::Apply(term, ty, Some(call.args))
                    } else {
                        Operand::Ready(term, ty)
                    })
                }
            };
        }
        Ok(None)
    }
}

enum Build {
    Draw(usize),
    Negate,
    Pair,
    Arrow(Qty),
}

impl Search<'_> {
    fn type_names(&mut self, size: usize, local_heads: bool) -> Result<TypeNames, String> {
        let indexed = size > 0;
        let (mut atoms, heads) = self.k.visible_type_heads(self.source.scope, indexed)?;
        let mut families: Vec<_> = heads
            .into_iter()
            .map(|id| (id, self.k.constant_type(id)))
            .collect();
        let mut objects = Vec::new();
        let mut bound = std::collections::HashSet::new();
        for (i, (&dom, name)) in self.domains.iter().zip(&self.names).rev().enumerate() {
            self.k.tick()?;
            // Only the innermost occurrence can be printed. Evidence
            // has no source name and cannot be supplied as an index.
            if name.is_empty() || name == "_" || !bound.insert(name.as_str()) {
                continue;
            }
            // Ordinary explicit operands already cover local heads.
            // Under a connective or as an index they are new choices.
            if dom == TYPE {
                if local_heads || size != 0 {
                    atoms.push(self.k.push(Var(i)));
                }
            } else if indexed {
                // A type can mention erased and already consumed locals.
                // Their domains live immediately before their binders.
                let entry = (self.k.push(Var(i)), self.k.weaken(dom, i + 1)?);
                if self.k.index_family(dom)? {
                    if local_heads || size != 1 {
                        families.push(entry);
                    }
                    if !matches!(self.k.node(dom), Pi(_, _, _, Binder::Implicit)) {
                        continue;
                    }
                }
                objects.push(entry);
            }
        }
        let printable = |id| self.k.spelling(id).is_none_or(|name| !bound.contains(name));
        atoms.retain(|&id| printable(id));
        families.retain(|&(id, _)| printable(id));
        let mut functions = Vec::new();
        if !families.is_empty() {
            for &id in self.source.objects {
                self.k.tick()?;
                if self
                    .k
                    .spelling(id)
                    .is_some_and(|name| !bound.contains(name))
                    && self.source.visible(self.k, id)?
                {
                    objects.push((id, self.k.constant_type(id)));
                }
            }
            for &n in self.naturals()?.iter() {
                self.k.tick()?;
                objects.push((n, crate::lf::NAT));
            }
            // Reject absent rigid domains without testing a product of
            // families and operands. Check the actual domain after selection.
            let mut present = std::collections::HashSet::new();
            let mut unknown = false;
            for &(id, ty) in &objects {
                let ty = self.k.whnf(ty)?;
                if let Pi(_, _, body, Binder::Arrow | Binder::Named(_)) = self.k.node(ty) {
                    functions.push((id, ty));
                    if let Some(h) = self.k.rigid_head(body) {
                        present.insert(h);
                    } else {
                        unknown = true;
                    }
                }
                if let Some(key) = self.k.rigid_head(ty) {
                    present.insert(key);
                }
            }
            families.retain(|&(_, kind)| {
                let Pi(_, domain, _, vis) = self.k.node(kind) else {
                    return false;
                };
                // Hidden domains need no independently available operand.
                unknown
                    || vis == Binder::Implicit
                    || domain == TYPE
                    || !objects.is_empty()
                        && self
                            .k
                            .rigid_head(domain)
                            .is_none_or(|h| present.contains(&h))
            });
        }
        Ok(TypeNames {
            atoms,
            families,
            objects,
            functions,
        })
    }

    // The size-one leaf pays for the first application, including an
    // omitted one. Every subsequent application shares the same budget.
    fn indexed_choice(
        &mut self,
        indices: &TypeNames,
        remaining: &mut usize,
        omitted: &mut bool,
    ) -> Result<Option<Id>, String> {
        let (d, pool) = self.address.as_mut().unwrap();
        let Some(i) = d.lf_uniform(self.k, indices.families.len(), pool) else {
            return Ok(None);
        };
        let (mut head, mut kind) = indices.families[i];
        let depth = self.domains.len();
        crate::elab::matching(self.k, |m| {
            let mut draw = IndexDraw {
                names: indices,
                depth,
                remaining,
                d,
                pool,
                matching: Vec::new(),
            };
            let mut position = 0;
            let mut infer = false;
            while let Pi(_, domain, body, binder) = m.kernel().node(kind) {
                m.kernel().tick()?;
                position += 1;
                if position > 1 && !draw.spend() {
                    return Ok(None);
                }
                if binder == Binder::Implicit {
                    // Omitted parameters are shared across all later
                    // fields. Only explicit operands have an address.
                    let hole = m.fresh(head, position, depth);
                    kind = m.kernel().subst(body, hole)?;
                    *omitted = true;
                    infer = true;
                    continue;
                }
                let domain = if infer {
                    m.normal(domain, depth)?
                } else {
                    domain
                };
                let open = infer && !m.kernel().fixed_under(domain, depth);
                let Some((arg, ty)) = draw.operand(m.kernel(), (!open).then_some(domain))? else {
                    return Ok(None);
                };
                if open && !matches!(m.constrain(domain, ty, depth), Ok(true)) {
                    m.kernel().check_budget()?;
                    return Ok(None);
                }
                head = m.kernel().push(App(head, arg));
                kind = m.kernel().subst(body, arg)?;
            }
            Ok(Some(head))
        })
    }

    pub(super) fn type_choice(
        &mut self,
        remaining: &mut usize,
        local_heads: bool,
    ) -> Result<Option<Id>, String> {
        let Some((d, pool)) = self.address.as_mut() else {
            return Ok(None);
        };
        let mut size = 0;
        loop {
            self.k.tick()?;
            match d.lf_uniform(self.k, 2, pool) {
                Some(0) => break,
                Some(_) if size < *remaining => {
                    size += 1;
                    if d.defer(*remaining - size) {
                        return Ok(None);
                    }
                }
                Some(_) => {
                    // Larger terms and forms outside this grammar (e.g.
                    // dependent product types) remain an open obligation.
                    d.unresolved();
                    return Ok(None);
                }
                None => return Ok(None),
            }
        }
        *remaining -= size;
        let indices = self.type_names(size, local_heads)?;
        let atoms = &indices.atoms;
        let mut omitted = false;
        let mut todo = vec![Build::Draw(size)];
        let mut terms = Vec::new();
        while let Some(step) = todo.pop() {
            self.k.tick()?;
            match step {
                Build::Draw(0) => {
                    let (d, pool) = self.address.as_mut().unwrap();
                    let Some(i) = d.lf_uniform(self.k, atoms.len(), pool) else {
                        return Ok(None);
                    };
                    terms.push(atoms[i]);
                }
                Build::Draw(n) => {
                    let (d, pool) = self.address.as_mut().unwrap();
                    let count = 4 + usize::from(n == 1 && !indices.families.is_empty());
                    match d.lf_uniform(self.k, count, pool) {
                        Some(4) => {
                            let Some(t) = self.indexed_choice(&indices, remaining, &mut omitted)?
                            else {
                                return Ok(None);
                            };
                            terms.push(t);
                        }
                        Some(0) => todo.extend([Build::Negate, Build::Draw(n - 1)]),
                        Some(i) => {
                            let Some(left) = d.lf_uniform(self.k, n, pool) else {
                                return Ok(None);
                            };
                            let op = match i {
                                1 => Build::Pair,
                                2 => Build::Arrow(Qty::One),
                                _ => Build::Arrow(Qty::Many),
                            };
                            todo.extend([op, Build::Draw(n - 1 - left), Build::Draw(left)]);
                        }
                        None => return Ok(None),
                    }
                }
                Build::Negate => {
                    let inner = terms.pop().unwrap();
                    terms.push(self.k.push(Not(inner)));
                }
                Build::Pair | Build::Arrow(_) => {
                    let right = terms.pop().unwrap();
                    let left = terms.pop().unwrap();
                    let node = if let Build::Arrow(q) = step {
                        Pi(q, left, self.k.weaken(right, 1)?, Binder::Arrow)
                    } else {
                        With(left, right)
                    };
                    terms.push(self.k.push(node));
                }
            }
        }
        let ty = terms.pop().unwrap();
        if !self.source.visible(self.k, ty)? || self.probe(ty, Some(TYPE), None, false)?.is_none() {
            return Ok(None);
        }
        if omitted {
            let checked = self.elaborate(ty, TYPE)?;
            self.limits.indices.insert(ty, checked);
        }
        Ok(Some(ty))
    }

    pub(super) fn specialize(
        &mut self,
        mut head: Id,
        mut open: Open,
        mut short: Vec<Id>,
        target: Target,
    ) -> Result<Option<Plan>, String> {
        let needs = loop {
            if self.defer(Some(open.remaining)) {
                return Ok(None);
            }
            let arg = if let Some(choices) = open.carriers.take() {
                let (d, pool) = self.address.as_mut().unwrap();
                let Some(i) = d.lf_uniform(self.k, choices.len(), pool) else {
                    return Ok(None);
                };
                choices[i]
            } else {
                let Some(ty) = self.type_choice(&mut open.remaining, true)? else {
                    return Ok(None);
                };
                ty
            };
            for ty_arg in open.prefix.drain(..).chain(std::iter::once(arg)) {
                let ty = self.k.whnf(open.ty)?;
                let Pi(Qty::Zero, TYPE, body, Binder::Implicit) = self.k.node(ty) else {
                    return Err("lost erased type binder".into());
                };
                if !self.source.visible(self.k, ty_arg)? {
                    self.blocked = true;
                    return Ok(None);
                }
                head = self.k.push(App(head, ty_arg));
                self.written.insert(head);
                let checked = self.limits.indices.get(&ty_arg).copied().unwrap_or(ty_arg);
                open.ty = self.k.subst(body, checked)?;
            }
            let result = self.k.whnf(open.ty)?;
            if !matches!(self.k.node(result), Pi(..)) {
                break Vec::new();
            }
            let needs = crate::elab::premises(
                self.k,
                head,
                open.ty,
                open.goal,
                Hypotheses {
                    domains: &self.domains,
                    givens: &self.givens,
                    written: Some(self.written),
                },
                Some(self.source.scope),
            );
            self.k.check_budget()?;
            match needs {
                Ok(next) => {
                    let (operands, has_choice, direct) = match next {
                        Premises::Ready(fields) => break fields,
                        Premises::OpenType {
                            prefix,
                            carriers,
                            operands,
                            direct,
                        } => {
                            open.prefix = prefix;
                            open.carriers = carriers;
                            (operands, true, direct)
                        }
                        Premises::NeedsOperands(operands) => (operands, false, false),
                    };
                    if has_choice && operands.is_empty() {
                        continue;
                    }
                    // A free prefix may precede an operand-determined
                    // field. Preserve both the short spelling and any
                    // remaining specializations on the same address.
                    let mut atoms = Self::values(self.k, &open.available, self.source.objects);
                    self.projections(&mut atoms)?;
                    let (terms, complete) = self.checked_spines(
                        target,
                        head,
                        &atoms,
                        &operands,
                        &mut SpineSet::default(),
                    )?;
                    let another = has_choice
                        && !(direct
                            && complete
                            && Producers::default().covered(self, &atoms, &operands)?);
                    let count = terms.len() + usize::from(another);
                    if count == 0 {
                        self.blocked = true;
                        return Ok(None);
                    }
                    let (d, pool) = self.address.as_mut().unwrap();
                    let Some(i) = d.lf_uniform(self.k, count, pool) else {
                        return Ok(None);
                    };
                    if let Some(&raw) = terms.get(i) {
                        head = raw;
                        break Vec::new();
                    }
                    short.extend(terms);
                }
                // Only implicit dictionaries may remain. In that case
                // there is no backwards premise, but a complete LF
                // application can already be checked at this target.
                Err(_) if target.probe(self, head)?.is_some() => break Vec::new(),
                Err(_) => {
                    self.blocked = true;
                    return Ok(None);
                }
            }
        };
        let mut plan = Plan::new(head, needs, open.available, Some(open.remaining));
        if !short.is_empty() || open.origin.is_some() {
            plan.overlap = Some(Box::new(Overlap {
                origin: open.origin,
                short,
                ..Overlap::default()
            }));
        }
        Ok(Some(plan))
    }

    // Compare the completed checked graphs, not the syntax chosen for
    // the type or the residual. The ordinary spelling owns a shared proof.
    pub(super) fn duplicate(&mut self, target: Target, plan: &Plan) -> Result<bool, String> {
        let Some(overlap) = &plan.overlap else {
            return Ok(false);
        };
        let mut seen = SpineSet::checked(self.source.scope);
        if let Some(origin) = overlap.origin {
            let Target(goal) = target;
            let mut raw = plan.head;
            let mut args = Vec::new();
            while raw != origin.head {
                self.k.tick()?;
                let App(f, x) = self.k.node(raw) else {
                    return Err("lost explicit application head".into());
                };
                if !self.written.contains(&raw) {
                    args.push(x);
                }
                raw = f;
            }
            for x in args.into_iter().rev() {
                raw = self.k.push(App(raw, x));
            }
            let inferred = crate::relational::application(
                self.k,
                self.source,
                goal,
                origin.head,
                (origin.ty, origin.height),
                &self.domains,
                crate::relational::ApplicationPath::Replay(raw),
            );
            self.k.check_budget()?;
            if let Ok(Some(other)) = inferred {
                target.probe_once(self, other, Some(&mut seen))?;
            }
        }
        // An indexed prefix can reach the same checked application as
        // a regular rule. Replay the remaining arguments in order.
        'indexed: for &(mut prefix, tail) in &overlap.indexed {
            let mut raw = plan.head;
            let mut args = Vec::new();
            for _ in 0..tail {
                self.k.tick()?;
                let App(f, x) = self.k.node(raw) else {
                    continue 'indexed;
                };
                args.push(x);
                raw = f;
            }
            for arg in args.into_iter().rev() {
                prefix = self.k.push(App(prefix, arg));
            }
            target.probe_once(self, prefix, Some(&mut seen))?;
        }
        for &other in &overlap.short {
            target.probe_once(self, other, Some(&mut seen))?;
        }
        Ok(target
            .probe_once(self, plan.head, Some(&mut seen))?
            .is_none())
    }
}

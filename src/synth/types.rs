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
}

enum Build {
    Draw(usize),
    Negate,
    Pair,
    Arrow(Qty),
}

impl Search<'_> {
    fn type_names(&mut self, indexed: bool) -> Result<TypeNames, String> {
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
            if dom == TYPE {
                atoms.push(self.k.push(Var(i)));
            } else if indexed {
                // A type can mention erased and already consumed locals.
                // Their domains live immediately before their binders.
                let entry = (self.k.push(Var(i)), self.k.weaken(dom, i + 1)?);
                if self.k.index_family(dom)? {
                    families.push(entry);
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
            // Reject absent rigid domains without testing a product of
            // families and operands. Check the actual domain after selection.
            let mut present = std::collections::HashSet::new();
            for &(_, ty) in &objects {
                let ty = self.k.whnf(ty)?;
                if let Some(key) = self.k.rigid_head(ty) {
                    present.insert(key);
                }
            }
            families.retain(|&(_, kind)| {
                let Pi(_, domain, _, vis) = self.k.node(kind) else {
                    return false;
                };
                // Hidden domains need no independently available operand.
                vis == Binder::Implicit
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
            let mut matching = Vec::new();
            let mut position = 0;
            let mut infer = false;
            while let Pi(_, domain, body, binder) = m.kernel().node(kind) {
                m.kernel().tick()?;
                position += 1;
                if position > 1 {
                    if *remaining == 0 {
                        d.unresolved();
                        return Ok(None);
                    }
                    *remaining -= 1;
                    if d.defer(*remaining) {
                        return Ok(None);
                    }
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
                let (arg, ty) = if domain == TYPE {
                    let Some(i) = d.lf_uniform(m.kernel(), indices.atoms.len(), pool) else {
                        return Ok(None);
                    };
                    (indices.atoms[i], TYPE)
                } else {
                    let args = if open {
                        &indices.objects
                    } else {
                        matching.clear();
                        for &(arg, ty) in &indices.objects {
                            m.kernel().tick()?;
                            if m.kernel().equal_at(domain, ty, depth)? {
                                matching.push((arg, ty));
                            }
                        }
                        &matching
                    };
                    if args.is_empty() {
                        return Ok(None);
                    }
                    let Some(i) = d.lf_uniform(m.kernel(), args.len(), pool) else {
                        return Ok(None);
                    };
                    args[i]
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

    fn type_choice(&mut self, remaining: &mut usize) -> Result<Option<Id>, String> {
        let (d, pool) = self.address.as_mut().unwrap();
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
                    // computed indices) remain an open obligation.
                    d.unresolved();
                    return Ok(None);
                }
                None => return Ok(None),
            }
        }
        *remaining -= size;
        let indices = self.type_names(size > 0)?;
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
                let Some(ty) = self.type_choice(&mut open.remaining)? else {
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

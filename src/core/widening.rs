//! Checked carriers guide natural-to-integer conversion at rigid
//! argument positions. The auxiliary markers never enter LF evidence.
use super::{Application, Binder, Elab, HashMap, HashSet, Id, Kernel, Operand, Resume, INT, TYPE};
use crate::lf::Node::*;

#[derive(Default)]
pub(super) struct Widening {
    hints: HashMap<Id, Hints>,
    families: HashMap<Id, Id>,
    additional: HashSet<(Id, Widen)>,
}

impl Widening {
    pub(super) fn is_empty(&self) -> bool {
        self.hints.is_empty()
    }
    pub(super) fn carrier(&self, hole: Id) -> Option<Id> {
        self.hints.get(&hole)?.first.carrier()
    }
}

#[derive(Default)]
pub(super) struct Marked {
    pub(super) tail: Option<Id>,
    // Unlike the surface call position this counts across partial applications.
    pub(super) consumed: usize,
    pub(super) marks: Vec<(usize, Id)>,
}

impl Marked {
    fn field(&self, k: &mut Kernel) -> Result<Option<Id>, String> {
        let Some(Pi(_, original, _, _)) = self.tail.map(|t| k.node(t)) else {
            return Ok(None);
        };
        let mut field = original;
        // Marks are closed names or inert symbols. Remove the newest
        // binders first, counting unmarked intervening fields as usual.
        // Test the original scope: an inserted symbol is always open.
        for (removed, &(pos, value)) in self.marks.iter().rev().enumerate() {
            let depth = self.consumed - pos;
            if k.fixed_under(original, depth) {
                break;
            }
            field = k.subst_under(field, depth - removed, value)?;
        }
        Ok(Some(field))
    }
}

// Only an operand can supply a signed name. An expected result
// can expose a path to that name under more rigid applications, but
// the path itself is never a substitution.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Origin {
    // Stored and partial families cannot replace existing choices.
    // Preserve the same preference for direct paths within that tier.
    FallbackAlias,
    Fallback,
    // Opening an inner synonym can fill a gap, but must not displace
    // a name already selected from another occurrence of the index.
    Alias,
    Derived,
    Declared,
}

impl Origin {
    fn fallback(self) -> Self {
        match self {
            Self::Alias | Self::FallbackAlias => Self::FallbackAlias,
            _ => Self::Fallback,
        }
    }

    fn alias(self) -> Self {
        match self {
            Self::Fallback | Self::FallbackAlias => Self::FallbackAlias,
            _ => Self::Alias,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Widen {
    Leaf(Id, Origin),
    Nested(Id, Origin),
    // An open field transports existing hints only. Remember whether
    // the path already crossed a partial family before reaching it.
    Field { ty: Id, fallback: bool },
}

impl Widen {
    fn fallback(self) -> Self {
        match self {
            Self::Leaf(name, origin) => Self::Leaf(name, origin.fallback()),
            Self::Nested(ty, origin) => Self::Nested(ty, origin.fallback()),
            Self::Field { ty, .. } => Self::Field { ty, fallback: true },
        }
    }

    fn index(k: &Kernel, a: Id, sibling: Option<Sibling>) -> Option<Self> {
        match k.node(a) {
            // A sibling may supply a closed subtree. An expectation
            // can only pass on a path containing an older hole.
            App(..) if k.fixed_under(a, 0) => Some(Self::Nested(a, sibling?.nested())),
            App(..) if sibling.is_none() => Some(Self::Field {
                ty: a,
                fallback: false,
            }),
            Const if k.constant_type(a) == TYPE => Some(Self::Leaf(a, sibling?.origin)),
            Var(i) => {
                let sibling = sibling?;
                let names = sibling.names;
                names
                    .get(names.len().checked_sub(i + 1)?)?
                    .map(|ty| Self::Leaf(ty, sibling.nested()))
            }
            _ => None,
        }
    }

    // A name may stand for a subtree. Preserve its spelling only
    // at a signed leaf, even if a computation returned the name.
    fn named(
        k: &mut Kernel,
        name: Id,
        leaf: Origin,
        subtree: Origin,
    ) -> Result<Option<Self>, String> {
        let ty = k.whnf(name)?;
        Ok(if ty == INT {
            Some(Self::Leaf(name, leaf))
        } else if matches!(k.node(ty), App(..)) {
            Some(Self::Nested(ty, subtree))
        } else {
            None
        })
    }

    fn resolve(self, k: &mut Kernel) -> Result<Option<Self>, String> {
        match self {
            Self::Leaf(name, origin) => Self::named(k, name, origin, origin.alias()),
            Self::Nested(ty, origin) => {
                let name = k.type_head(ty)?;
                if matches!(k.node(name), Const) && k.constant_type(name) == TYPE {
                    return Self::named(k, name, origin.alias(), origin);
                }
                Ok(Some(self))
            }
            _ => Ok(Some(self)),
        }
    }

    fn carrier(self) -> Option<Id> {
        match self {
            Self::Leaf(ty, _) => Some(ty),
            Self::Nested(..) | Self::Field { .. } => None,
        }
    }
}

// A leaf needs only one spelling. A composite index can occur in
// several positions, each constraining different children. Keep their
// paths in encounter order and share them until a rigid child opens.
struct Hints {
    first: Widen,
    rest: Vec<Widen>,
}

impl Hints {
    fn new(first: Widen) -> Self {
        Self {
            first,
            rest: Vec::new(),
        }
    }
}

#[derive(Clone, Copy)]
struct Sibling<'a> {
    names: &'a [Option<Id>],
    origin: Origin,
}

impl Sibling<'_> {
    fn closed(origin: Origin) -> Self {
        Self { names: &[], origin }
    }

    fn nested(self) -> Origin {
        self.origin.min(Origin::Derived)
    }
}

impl Elab<'_> {
    // Rigid result indices can forward an earlier sibling constraint.
    // For list (list ?a), the outer cons receives a path to list ?a.
    // Only the inner cons sees the signed leaf belonging to ?a.
    fn integer_indices(
        &mut self,
        pattern: Id,
        actual: Id,
        supplied: Option<Sibling>,
    ) -> Result<(), String> {
        let mut pairs = Vec::new();
        let mut sites = Vec::new();
        let mut pending = std::collections::VecDeque::new();
        // Both callers have already exposed the root. Reduce only
        // new patterns reached through a nested field.
        let root = pattern;
        let mut next = Some((root, actual, supplied, false));
        while let Some((pattern, actual, supplied, deferred)) = next {
            let pattern = if pattern == root {
                root
            } else {
                self.k.whnf(pattern)?
            };
            let actual = self.k.whnf(actual)?;
            self.k.rigid_fields(
                pattern,
                actual,
                |key| self.widen.families.get(&key).copied(),
                |k, p, a, partial| {
                    let hole = self.holes.get(&p).is_some_and(|h| h.solution.is_none());
                    // The root is already in weak head form. Below a matched
                    // head only a closed sibling may expose another field.
                    let inner = supplied.is_some()
                        && a != actual
                        && !k.fixed_under(p, 0)
                        && k.fixed_under(a, 0)
                        && matches!(k.node(a), Const | App(..));
                    if hole
                        || matches!(k.node(p), App(..))
                            && (inner || self.widen.hints.contains_key(&a))
                    {
                        sites.push((p, a, hole, deferred || partial));
                    }
                    false
                },
            )?;
            for (p, a, hole, fallback) in sites.drain(..) {
                let Some(paths) = self.widen.hints.get(&a) else {
                    if !hole {
                        // A compound result may meet the abbreviation inside
                        // a rigid field before reaching a parameter.
                        let ty = self.k.whnf(a)?;
                        if ty != a && matches!(self.k.node(ty), App(..)) {
                            pending.push_back((
                                p,
                                ty,
                                supplied.map(|s| Sibling::closed(s.origin.alias())),
                                fallback,
                            ));
                        }
                    } else if let Some(hint) = Widen::index(self.k, a, supplied) {
                        pairs.push((p, if fallback { hint.fallback() } else { hint }));
                    }
                    continue;
                };
                for (i, &hint) in std::iter::once(&paths.first).chain(&paths.rest).enumerate() {
                    if i != 0 {
                        self.k.tick()?;
                    }
                    let hint = if fallback { hint.fallback() } else { hint };
                    if hole {
                        pairs.push((p, hint));
                    } else {
                        match hint {
                            Widen::Nested(ty, origin) => {
                                pending.push_back((p, ty, Some(Sibling::closed(origin)), false))
                            }
                            Widen::Field { ty, fallback } => {
                                pending.push_back((p, ty, None, fallback))
                            }
                            Widen::Leaf(..) => {}
                        }
                    }
                }
            }
            next = pending.pop_front();
        }
        for (hole, hint) in pairs {
            let Some(hint) = hint.resolve(self.k)? else {
                continue;
            };
            let paths = self
                .widen
                .hints
                .entry(hole)
                .or_insert_with(|| Hints::new(hint));
            match (paths.first, hint) {
                (old, new)
                    if old.carrier().is_none()
                        && new.carrier().is_none()
                        && paths.first != hint
                        && self.widen.additional.insert((hole, hint)) =>
                {
                    paths.rest.push(hint);
                }
                (Widen::Nested(..) | Widen::Field { .. }, Widen::Leaf(..)) => {
                    *paths = Hints::new(hint)
                }
                (Widen::Leaf(_, old), Widen::Leaf(_, new)) if old < new => {
                    *paths = Hints::new(hint);
                }
                _ => {}
            }
        }
        Ok(())
    }

    // Read only the declared spine. Index the consumed binders so that
    // a result such as tag a can name a supplied type constant. Never
    // substitute raw terms, solve an implicit or choose a dictionary here.
    fn declared_indices(&mut self, domain: Id, mut x: Id, mut direct: bool) -> Result<(), String> {
        let mut spine = Vec::new();
        while let App(f, arg) = self.k.node(x) {
            self.k.tick()?;
            spine.push((arg, self.written.contains(&x)));
            x = f;
        }
        let mut ty = match self.k.node(x) {
            Const => self.k.constant_type(x),
            Var(i) => {
                let j = self.source_index(i)?;
                self.locals[self.locals.len() - j - 1]
            }
            Symbol(_) if self.expansion.as_ref().is_some_and(|e| e.contains(x)) => {
                direct = false;
                self.local_value(x, self.locals.len())?.1
            }
            Integer(_) => INT,
            _ => return Ok(()),
        };
        let mut args = Vec::new();
        while let Some(&(arg, written)) = spine.last() {
            self.k.tick()?;
            let Pi(q, dom, body, vis) = self.k.node(ty) else {
                return Ok(());
            };
            direct &= vis != Binder::Implicit;
            let mut name = None;
            if vis != Binder::Implicit || (written && !self.k.constraint_binder(q, dom, vis)) {
                if written && vis != Binder::Implicit {
                    return Ok(());
                }
                if dom == TYPE
                    && matches!(self.k.node(arg), Const)
                    && self.k.constant_type(arg) == TYPE
                {
                    name = Some(arg);
                }
                spine.pop();
            }
            args.push(name);
            ty = body;
        }
        let supplied = Sibling {
            names: &args,
            origin: if direct {
                Origin::Declared
            } else {
                Origin::Derived
            },
        };
        let domain = self.k.whnf(domain)?;
        self.integer_indices(domain, ty, Some(supplied))
    }

    pub(super) fn integer_fields(
        &mut self,
        mut tail: Id,
        call: &Application,
        parent: Option<&Resume>,
    ) -> Result<(), String> {
        let mut direct = true;
        for &(x, written) in call.args.iter().rev() {
            self.k.tick()?;
            let Pi(q, domain, body, vis) = self.k.node(tail) else {
                return Ok(());
            };
            if written != (vis == Binder::Implicit) || self.k.constraint_binder(q, domain, vis) {
                return Ok(());
            }
            direct &= !written;
            self.declared_indices(domain, x, direct)?;
            tail = body;
        }
        // A rigid result may transport an existing sibling constraint.
        // An expected type alone never supplies one. In particular the
        // result of an opaque function can itself widen.
        if let Some(expected) = call.want.filter(|_| !self.widen.hints.is_empty()) {
            let result = self.k.whnf(tail)?;
            if matches!(self.k.node(result), App(..)) {
                // A supplied family can expose a rigid head absent from
                // the declared field. Try the instantiated domain first.
                if !self.k.fixed_under(expected, 0) {
                    self.integer_indices(result, expected, None)?;
                }
                // Earlier elements can solve a shared index. The
                // original field still records where it came from.
                if let Some(Resume::Apply(parent, _)) = parent {
                    let original = parent.inspected.and_then(|t| match self.k.node(t) {
                        Pi(_, field, _, _) => Some(field),
                        _ => None,
                    });
                    for field in [original, parent.marked.field(self.k)?]
                        .into_iter()
                        .flatten()
                    {
                        if field != expected && !self.k.fixed_under(field, 0) {
                            self.integer_indices(result, field, None)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    // Only a surviving application can supply a residual product.
    // Check its scope, including the private prefix, before saving it.
    pub(super) fn save_marks(&mut self, key: Id, view: Marked) -> Result<(), String> {
        let Some(tail) = view.tail else { return Ok(()) };
        if matches!(self.k.node(tail), Pi(..))
            && self.k.fixed_under(tail, view.consumed + self.locals.len())
        {
            for &(_, marker) in &view.marks {
                self.k.tick()?;
                if let Some(hints) = self.widen.hints.get_mut(&marker) {
                    hints.first = hints.first.fallback();
                }
            }
            self.expansion.as_mut().unwrap().partials.insert(key, view);
        }
        Ok(())
    }

    // Give a partial family an inert name. Its checked spine is read
    // only when a rigid comparison reaches that name. Never substitute
    // captured arguments into another scope or reduce a supplied function.
    fn family_prefix(&mut self, x: Id, mut ty: Id) -> Result<Option<Id>, String> {
        match self.k.node(x) {
            Const => return Ok(Some(x)),
            App(..) => (),
            _ => return Ok(None),
        }
        while let Pi(_, _, body, _) = self.k.node(ty) {
            self.k.tick()?;
            ty = body;
        }
        if ty != TYPE {
            return Ok(None);
        }
        let key = self.k.symbol("family prefix".into());
        self.widen.families.insert(key, x);
        Ok(Some(key))
    }

    // Ordinary substitution makes a supplied index indistinguishable
    // from an unrelated constant. Record its position without copying
    // the telescope. Markers never enter the term or its type.
    pub(super) fn mark_argument(
        &mut self,
        view: &mut Marked,
        arg: &Operand,
        x: Id,
    ) -> Result<(), String> {
        let prior = view.tail.take().and_then(|t| match self.k.node(t) {
            Pi(_, _, body, _) => Some(body),
            _ => None,
        });
        let body = prior.unwrap_or(arg.body);
        if prior.is_none() {
            view.marks.clear();
            view.consumed = 0;
        }
        view.consumed += 1;
        if self.k.fixed_under(body, 0) {
            return Ok(());
        }
        if arg.domain == TYPE && self.k.fixed_under(x, 0) {
            let hint = match self.k.node(x) {
                Const if x == INT => Some(Widen::Leaf(x, Origin::Derived)),
                Const if self.k.rigid_head(x).is_none() => {
                    Widen::named(self.k, x, Origin::Derived, Origin::Derived)?
                }
                App(..) => Some(Widen::Nested(x, Origin::Derived)),
                _ => None,
            };
            if let Some(hint) = hint {
                let key = self.k.symbol("written type".into());
                self.widen.hints.insert(key, Hints::new(hint));
                view.marks.push((view.consumed, key));
                view.tail = Some(body);
                return Ok(());
            }
        }
        if prior.is_some() {
            // A checked family can reveal another rigid head.
            if matches!(self.k.node(arg.domain), Pi(..)) {
                if let Some(f) = self.family_prefix(x, arg.domain)? {
                    view.marks.push((view.consumed, f));
                }
            }
            view.tail = Some(body);
        }
        Ok(())
    }
}

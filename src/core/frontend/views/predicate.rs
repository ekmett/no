//! Dispatch transparent predicates through one source-ordered family.
use super::{
    reducible, visible, BTreeSet, Builder, HashMap, HashSet, Id, Kernel, Node, Program, Scope,
    Term, INT, NAT,
};

// Fields point into one postorder template. Links name the caller's
// slots, so two occurrences never introduce independent variables.
pub struct Predicate {
    pub family: String,
    arity: usize,
    nodes: Vec<Term>,
    fields: Vec<Id>,
    // Only the caller can supply erased coordinates. While they are
    // open, keep the original clauses available under this spelling.
    erased: Vec<usize>,
    written: bool,
    pub cost: usize,
}

enum Dispatch {
    Unchanged,
    Incomplete(String),
    Forward(Predicate),
}

// A transparent predicate can require LF search either because
// projection failed or because a visible fact has no clause.
enum Fallback {
    Incomplete(String),
    Fact(usize),
}

impl Fallback {
    fn accepts(&self, arity: usize) -> bool {
        match self {
            Self::Incomplete(_) => true,
            Self::Fact(n) => *n == arity,
        }
    }
}

// Store each relevant clause and whether it applies to open calls.
// A direct named slot can already have an exact first-order selector.
type Callers<'a> = HashMap<(&'a str, usize), BTreeSet<(usize, bool)>>;

impl Predicate {
    pub fn apply(&self, args: &[Id], nodes: &mut Vec<Term>) -> Vec<Id> {
        let mut slots = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let slot = match node {
                Term::Link(i) => args[*i],
                _ => {
                    nodes.push(node.remap(|i| slots[i]));
                    nodes.len() - 1
                }
            };
            slots.push(slot);
        }
        self.fields.iter().map(|&i| slots[i]).collect()
    }

    // Only a checked LF call can discard supplied fields. Legacy rules
    // have no evidence that a value belongs to the omitted domain.
    pub fn can_forward(
        &self,
        query: &super::Query,
        supplied: impl FnOnce(&[usize]) -> bool,
    ) -> bool {
        self.erased.is_empty() || query.checked_head && supplied(&self.erased)
    }

    pub fn fallback(&self, decoded: bool) -> bool {
        !self.erased.is_empty() && (decoded || self.written)
    }

    // A repeated caller variable may be present in an erased input
    // and a forwarded field. Count bare links only, never invert a call.
    pub fn forwarded<'a>(&'a self, args: &'a [Id]) -> impl Iterator<Item = Id> + 'a {
        self.fields.iter().filter_map(|&i| match self.nodes[i] {
            Term::Link(j) => Some(args[j]),
            _ => None,
        })
    }

    // Reconstruct only the caller fields needed to observe a delayed
    // argument's shape. A repeated input can have a closed occurrence
    // even if another occurrence is neutral. The ordinary head equations
    // still check every occurrence and every fixed field.
    pub(in crate::frontend) fn observe(
        &self,
        k: &mut Kernel,
        source: Id,
        mut goal: Id,
    ) -> Result<Option<Id>, String> {
        let mut inputs = vec![None; self.arity];
        for &field in self.fields.iter().rev() {
            k.tick()?;
            let Node::App(head, arg) = k.node(goal) else {
                return Ok(None);
            };
            if let Term::Link(i) = &self.nodes[field] {
                if inputs[*i].is_none() || k.fixed_under(arg, 0) {
                    inputs[*i] = Some(arg);
                }
            }
            goal = head;
        }
        if k.lookup(&self.family)? != goal {
            return Ok(None);
        }
        let mut call = source;
        for input in inputs {
            k.tick()?;
            let Some(arg) = input else { return Ok(None) };
            call = k.push(Node::App(call, arg));
        }
        Ok(Some(call))
    }

    pub(in crate::frontend) fn accepts(&self, arity: usize) -> bool {
        self.arity == arity
    }

    pub fn width(&self) -> usize {
        self.fields.len()
    }

    // Saturate with distinct neutral inputs. Type checking has already
    // validated the domains. Do not assume a nested function is injective:
    // the ordinary data views decide its head equations after substitution.
    // Leave the written clause and the separately projected result in
    // place when dispatch depends on the caller's erased coordinates.
    pub(in crate::frontend) fn forwards(
        k: &mut Kernel,
        scope: &Scope,
        head: Id,
    ) -> Result<bool, String> {
        Ok(matches!(
            Self::project(k, scope, head)?,
            Dispatch::Forward(view) if view.erased.is_empty()
        ))
    }

    fn project(k: &mut Kernel, scope: &Scope, head: Id) -> Result<Dispatch, String> {
        let mut ty = k.constant_type(head);
        let mut domains = Vec::new();
        while let Node::Pi(_, domain, body, _) = k.node(ty) {
            k.tick()?;
            domains.push(domain);
            ty = body;
        }
        if ty != crate::lf::TYPE {
            return Ok(Dispatch::Unchanged);
        }
        let arity = domains.len();
        let mut t = head;
        for i in 0..arity {
            let x = k.push(Node::Var(i));
            t = k.push(Node::App(t, x));
        }
        let normalized = k.whnf(t)?;
        let Some(target) = k.rigid_head(normalized) else {
            return Ok(Dispatch::Unchanged);
        };
        // A comparison and a transparent predicate can each already
        // supply a decide branch. Neither is an ordinary rigid relation.
        if matches!(target, NAT | INT) || k.comparison_head(target) {
            return Ok(Dispatch::Unchanged);
        }
        let Some(family) = k.spelling(target).map(str::to_owned) else {
            return Ok(Dispatch::Unchanged);
        };
        if !visible(scope, &family) || k.lookup(&family) != Ok(target) {
            return Ok(Dispatch::Incomplete(family));
        }
        let mut b = Builder::default();
        b.lower(k, scope, normalized, 0)?;
        let Some(Term::Call(_, fields)) = b.nodes.pop() else {
            return Ok(Dispatch::Incomplete(family));
        };
        let mut retained = vec![false; arity];
        let mut simple = true;
        let mut ty = k.constant_type(target);
        for _ in &fields {
            let Node::Pi(_, domain, body, _) = k.node(ty) else {
                simple = false;
                break;
            };
            domains.push(domain);
            ty = body;
        }
        for node in &b.nodes {
            k.tick()?;
            match node {
                Term::Link(i) if *i < arity => retained[*i] = true,
                Term::Num(_) | Term::Nil(_) | Term::Cons(..) => (),
                Term::Call(f, _) if visible(scope, f) => (),
                _ => simple = false,
            }
        }
        // The checked definition relates the two telescopes after
        // substitution. A rigid family keeps its head when indices
        // change. A type variable could instead expose a function.
        let mut dependent = HashSet::new();
        for (i, domain) in domains.into_iter().enumerate() {
            let domain = k.whnf(domain)?;
            if k.fixed_under(domain, 0) {
                simple &= !matches!(k.node(domain), Node::Pi(..));
            } else {
                simple &= k.rigid_head(domain).is_some();
                if i < arity {
                    dependent.insert(i);
                }
            }
        }
        // Each dependent source argument must reach a whole target
        // field. An occurrence inside a call may disappear on reduction.
        if !dependent.is_empty() {
            for &field in &fields {
                k.tick()?;
                if let Term::Link(i) = b.nodes[field] {
                    dependent.remove(&i);
                }
            }
        }
        if !simple || !dependent.is_empty() || ty != crate::lf::TYPE {
            return Ok(Dispatch::Incomplete(family));
        }
        let erased: Vec<_> = retained
            .into_iter()
            .enumerate()
            .filter_map(|(i, used)| (!used).then_some(i))
            .collect();
        Ok(Dispatch::Forward(Self {
            family,
            arity,
            cost: b.cost
                + erased.len()
                + b.nodes
                    .iter()
                    .filter(|n| !matches!(n, Term::Link(_)))
                    .count(),
            nodes: b.nodes,
            fields,
            erased,
            written: false,
        }))
    }
}

impl Program {
    pub fn predicate(&self, name: &str, arity: usize) -> Option<&Predicate> {
        self.predicates.get(name).filter(|view| view.accepts(arity))
    }

    pub fn canonical<'a>(&'a self, name: &'a str, arity: usize) -> (&'a str, usize) {
        self.predicate(name, arity)
            .map_or((name, arity), |p| (p.family.as_str(), p.width()))
    }

    pub fn has_blocked_predicates(&self) -> bool {
        !self.blocked.is_empty()
    }

    pub fn blocked(&self, name: &str) -> bool {
        self.blocked.contains(name)
    }

    // Work backwards only along typed proof premises reachable from a
    // checked pattern. A family may be both the starting point of a
    // cycle and a consumer of another family in that cycle.
    fn lf_callers<'a>(
        &'a self,
        k: &mut Kernel,
        fallback: &HashMap<String, Fallback>,
        premises: &[usize],
        mut roots: Vec<(&'a str, usize)>,
    ) -> Result<Callers<'a>, String> {
        use crate::frontend::Argument;
        let mut callers = Callers::new();
        if premises.is_empty() {
            return Ok(callers);
        }
        let mut clauses = HashMap::new();
        for &i in premises {
            k.tick()?;
            let c = &self.clauses[i];
            clauses
                .entry((c.name.as_str(), c.head.len()))
                .or_insert_with(Vec::new)
                .push(i);
        }
        let mut hidden = HashSet::new();
        if roots.iter().any(|key| clauses.contains_key(key)) {
            // An abbreviation can hide the entire telescope, so the
            // raw result may have had no family key at registration.
            for &id in self.resolution.get(&None).into_iter().flatten() {
                if let Some(target) = Self::hypothetical(k, id)? {
                    hidden.insert(target);
                }
            }
        }
        let mut users = HashMap::new();
        let mut todo = Vec::new();
        while let Some(parent) = roots.pop() {
            let Some(arms) = clauses.get_mut(&parent) else {
                continue;
            };
            // Retain family keys for the nullary-fact check after
            // consuming their work list. Keep each actual owner so
            // query-specific clashes can exclude it independently.
            for index in std::mem::take(arms) {
                let c = &self.clauses[index];
                if let Some(braced) = self.named_rule(k, c, |f| clauses.contains_key(&(f, 0)))? {
                    let owners = callers.entry(parent).or_default();
                    if owners.is_empty() {
                        todo.push(parent);
                    }
                    owners.insert((index, braced));
                }
                for arg in &c.spine {
                    k.tick()?;
                    let Argument::Premise(i) = arg else { continue };
                    let Term::Call(pred, fields) = &c.nodes[*i] else {
                        continue;
                    };
                    let key = self.canonical(pred, fields.len());
                    let list = users.entry(key).or_insert_with(Vec::new);
                    if list.is_empty() {
                        roots.push(key);
                        if fallback.get(key.0).is_some_and(|f| f.accepts(key.1)) {
                            todo.push(key);
                        } else if let Ok(head) = k.lookup(key.0) {
                            if hidden.contains(&head) {
                                todo.push(key);
                            } else {
                                for &id in self.resolution.get(&Some(head)).into_iter().flatten() {
                                    if Self::hypothetical(k, id)? == Some(head) {
                                        todo.push(key);
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    list.push((parent, index));
                }
            }
        }
        while let Some(child) = todo.pop() {
            if let Some(edges) = users.remove(&child) {
                for (parent, index) in edges {
                    k.tick()?;
                    let owners = callers.entry(parent).or_default();
                    if owners.is_empty() {
                        todo.push(parent);
                    }
                    owners.insert((index, true));
                }
            }
        }
        Ok(callers)
    }

    // Some(true) also enables an open call. Direct named slots retain
    // their old ground-only policy and braced slots may need LF search.
    fn named_rule(
        &self,
        k: &mut Kernel,
        c: &crate::frontend::Clause,
        has_premises: impl Fn(&str) -> bool,
    ) -> Result<Option<bool>, String> {
        let Some(label) = c.constructor.as_deref() else {
            return Ok(None);
        };
        let mut ty = match self.projection(label) {
            Some(p) if p.steps.is_empty() => p.ty,
            Some(_) => return Ok(None),
            None => {
                let Ok(id) = k.lookup(label) else {
                    return Ok(None);
                };
                k.constant_type(id)
            }
        };
        let mut named = None;
        while let Node::Pi(q, dom, body, binder) = k.node(ty) {
            k.tick()?;
            ty = body;
            let braced = match binder {
                crate::lf::Binder::Named(_) if Self::type_witness(k, q, dom, body) => {
                    named = Some(false);
                    continue;
                }
                crate::lf::Binder::Named(_) if k.named_premise(dom, body)? => false,
                crate::lf::Binder::Implicit
                    if k.class_goal(dom)?.is_none() && k.braced_premise(dom, body)? =>
                {
                    true
                }
                _ => continue,
            };
            // The existing selector already enumerates erased slots
            // drawn from a family of ordinary nullary facts.
            if q == crate::usage::Qty::Zero {
                let key = k.whnf(dom)?;
                if !matches!(key, NAT | INT)
                    && k.rigid_head(key) == Some(key)
                    && !self.resolution.contains_key(&Some(key))
                    && !self.resolution.contains_key(&None)
                    && k.spelling(key)
                        .is_some_and(|f| !self.incomplete_family(f) && !has_premises(f))
                {
                    continue;
                }
            }
            if braced {
                return Ok(Some(true));
            }
            named = Some(false);
        }
        Ok(named)
    }

    fn hypothetical(k: &mut Kernel, id: Id) -> Result<Option<Id>, String> {
        let mut ty = k.constant_type(id);
        // Only the resolution index calls this helper. A rigid fact
        // without a telescope enters it precisely when projection failed.
        let mut needs_lf = k.rigid_head(ty).is_some();
        loop {
            k.tick()?;
            let wh = k.whnf(ty)?;
            let Node::Pi(_, dom, body, binder) = k.node(wh) else {
                return Ok(if needs_lf { k.rigid_head(wh) } else { None });
            };
            if !needs_lf {
                needs_lf = match binder {
                    crate::lf::Binder::Arrow => {
                        let domain = k.whnf(dom)?;
                        matches!(k.node(domain), Node::Pi(..))
                    }
                    crate::lf::Binder::Named(_) => k.named_premise(dom, body)?,
                    crate::lf::Binder::Implicit => {
                        k.class_goal(dom)?.is_none() && k.braced_premise(dom, body)?
                    }
                }
            }
            ty = body;
        }
    }

    // A missing or incomplete clause still cannot apply across a rigid
    // constructor clash. Use the checked declaration IDs on the original
    // spines. A per-clause realignment may change the caller's coordinates.
    pub fn excludes(
        &self,
        k: &mut Kernel,
        q: &super::Query,
        args: &[Id],
        object: Id,
        family: Id,
    ) -> Result<bool, String> {
        use Node::{App, Integer, Num, Pi};
        if q.plans().is_some()
            || !q.setup.is_empty()
            || k.rigid_head(family) != Some(family)
            || !matches!(&q.pattern()[q.root], Term::Call(name, _) if k.lookup(name) == Ok(family))
        {
            return Ok(false);
        }
        let mut ty = k.constant_type(object);
        while let Pi(_, _, body, _) = k.node(ty) {
            k.tick()?;
            ty = body;
        }
        let mut clash = false;
        for &slot in args.iter().rev() {
            k.tick()?;
            let App(head, mut field) = k.node(ty) else {
                return Ok(false);
            };
            match (&q.pattern()[slot], k.node(field)) {
                (Term::Call(name, _), _) => {
                    while let App(f, _) = k.node(field) {
                        k.tick()?;
                        field = f;
                    }
                    if let (Some(a), Some(b)) = (k.rigid_head(field), self.rigid_head(name)) {
                        clash |= a != b;
                    }
                }
                (Term::Num(a), Num(b)) | (Term::Integer(a), Integer(b)) => clash |= !a.same(b),
                _ => (),
            }
            ty = head;
        }
        Ok(clash && ty == family)
    }

    // Only declarations that reach a suspended premise inherit LF search.
    // Retain the branch unless every such declaration provably clashes with
    // the written call. A reducible name may rearrange the actual arguments.
    fn inherits(
        &self,
        k: &mut Kernel,
        q: &super::Query,
        key: (&str, usize),
        callers: &Callers<'_>,
        open: bool,
    ) -> Result<bool, String> {
        let Some(owners) = callers.get(&key) else {
            return Ok(false);
        };
        let Term::Call(name, args) = &q.pattern()[q.root] else {
            return Ok(true);
        };
        let Ok(family) = k.lookup(name) else {
            return Ok(true);
        };
        if name != key.0 || args.len() != key.1 {
            return Ok(true);
        }
        for &(i, accepts_open) in owners {
            k.tick()?;
            if open && !accepts_open {
                continue;
            }
            let c = &self.clauses[i];
            if self.projection(c.identity()).is_some() {
                return Ok(true);
            }
            let Ok(id) = k.lookup(&c.label) else {
                return Ok(true);
            };
            if !self.excludes(k, q, args, id, family)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn resolve_families(
        &self,
        k: &mut Kernel,
        fallback: &HashMap<String, Fallback>,
        premises: &[usize],
        active: Option<&HashSet<(&str, usize)>>,
    ) -> Result<Vec<(usize, crate::frontend::ProofRoute)>, String> {
        use crate::frontend::ProofRoute;
        if premises.is_empty() && fallback.is_empty() {
            return Ok(Vec::new());
        }
        let mut requests = Vec::new();
        for (i, q) in self.queries.iter().enumerate() {
            k.tick()?;
            if !q.checked_head || !q.setup.is_empty() || q.delayed.is_some() {
                continue;
            }
            let Term::Call(name, args) = &q.pattern()[q.root] else {
                continue;
            };
            if self.decisions.contains_key(name) {
                continue;
            }
            k.charge(q.pattern().len());
            k.check_budget()?;
            // Only inherit open calls with the original family coordinates.
            // A projection can hide an operand whose type is still unknown.
            let direct = k.lookup(name).is_ok_and(|id| k.rigid_head(id) == Some(id));
            let mut open = false;
            if q.pattern().iter().all(|t| match t {
                Term::Free => {
                    open = true;
                    direct
                }
                Term::Call(..) | Term::Num(_) | Term::Integer(_) => true,
                _ => false,
            }) {
                let needs_lf = fallback.get(name).is_some_and(|f| f.accepts(args.len()));
                requests.push((i, self.canonical(name, args.len()), open, needs_lf));
            }
        }
        if requests.is_empty() {
            return Ok(Vec::new());
        }
        let callers = self.lf_callers(
            k,
            fallback,
            premises,
            requests.iter().map(|r| r.1).collect(),
        )?;
        let mut selected = Vec::new();
        for (i, key, open, needs_lf) in requests {
            let inherited = self.inherits(k, &self.queries[i], key, &callers, open)?;
            if open {
                if inherited {
                    selected.push((i, ProofRoute::Open));
                }
            } else if inherited || needs_lf {
                let written = inherited || active.is_some_and(|set| set.contains(&key));
                selected.push((
                    i,
                    if written {
                        ProofRoute::Mixed
                    } else {
                        ProofRoute::Lf
                    },
                ));
            }
        }
        Ok(selected)
    }

    pub(super) fn resolve_predicates(
        &mut self,
        k: &mut Kernel,
        names: BTreeSet<Id>,
        premises: &[usize],
        used: &mut BTreeSet<(Id, usize)>,
    ) -> Result<(), String> {
        let mut fallback = HashMap::new();
        for id in names {
            let Some(name) = k.spelling(id).map(str::to_owned) else {
                continue;
            };
            if !visible(&self.scope, &name) || k.lookup(&name) != Ok(id) {
                continue;
            }
            match Predicate::project(k, &self.scope, id)? {
                Dispatch::Unchanged => (),
                Dispatch::Forward(view) => {
                    for field in &view.nodes {
                        if let Term::Call(f, args) = field {
                            let decl = k.lookup(f)?;
                            if reducible(k, decl) {
                                used.insert((decl, args.len()));
                            }
                            self.signatures.parameters(k, f)?;
                        }
                    }
                    self.predicates.insert(name, view);
                }
                Dispatch::Incomplete(target) => {
                    self.blocked.insert(name.clone());
                    fallback.insert(name, Fallback::Incomplete(target));
                }
            }
        }
        if self.predicates.is_empty()
            && fallback.is_empty()
            && self.blocked.is_empty()
            && self.projections.values().all(|p| !p.steps.is_empty())
        {
            for (i, route) in self.resolve_families(k, &fallback, premises, None)? {
                self.queries[i].family_route = Some(route);
            }
            return Ok(());
        }
        // Replace the matching tuple in place. Declaration order, proof
        // arguments, source line and the decoder's weight label stay intact.
        let mut covered = HashSet::new();
        let realized: HashSet<_> = self
            .projections
            .values()
            .filter_map(|p| p.original)
            .collect();
        for (index, c) in self.clauses.iter_mut().enumerate() {
            // An individually projected result already supplies the
            // target. The written clause stays available by its own name.
            if realized.contains(&index) {
                continue;
            }
            let Some(label) = c.constructor.as_deref() else {
                continue;
            };
            if label == "decide" {
                continue;
            }
            if let Some(Fallback::Incomplete(name)) = fallback.get(&c.name) {
                self.blocked.insert(name.clone());
            }
            let selection = self.projections.get(c.identity());
            let view = self
                .predicates
                .get(&c.name)
                .filter(|v| v.erased.is_empty() && c.head.len() == v.arity);
            // An expanded whole application can already have its final
            // family. Proper projections never cover their parent.
            if view.is_none() && !selection.is_some_and(|p| p.steps.is_empty()) {
                continue;
            }
            let id = k.lookup(&c.label)?;
            let mut ty = selection.map_or_else(|| k.constant_type(id), |p| p.ty);
            let mut first_order = true;
            while let Node::Pi(_, dom, body, _) = k.node(ty) {
                let domain = k.whnf(dom)?;
                first_order &= !matches!(k.node(domain), Node::Pi(..));
                ty = body;
            }
            for t in &c.nodes {
                k.tick()?;
                first_order &= !matches!(t, Term::Pending | Term::Apply(..));
            }
            // This view retains every input. A higher-order slot can be
            // implicit in the proof spine with no Pending node in the
            // body. Forward its result too, but retain the LF owner.
            if let Some(view) = view {
                for _ in 0..view.cost {
                    k.tick()?;
                }
                c.head = view.apply(&c.head, &mut c.nodes);
                c.name = view.family.clone();
            }
            if first_order && selection.is_none_or(|p| p.steps.is_empty()) {
                covered.insert(id);
            }
        }
        // A visible name can refer to a module whose clauses are not
        // open. Never allocate a tuple for a call that can only suspend.
        let mut active = HashSet::new();
        for c in &self.clauses {
            k.tick()?;
            active.insert((c.name.as_str(), c.head.len()));
        }
        self.resolution.retain(|_, ids| {
            ids.retain(|id| !covered.contains(id));
            !ids.is_empty()
        });
        // A rigid fact without a telescope enters the resolution index
        // only if it has no projected clause. Check each target family
        // once, even when several aliases share it. Another fact in
        // the same family can still supply an ordinary clause.
        let mut checked = HashMap::new();
        for (name, view) in &self.predicates {
            if self.resolution.is_empty() {
                break;
            }
            k.tick()?;
            let family = k.lookup(&view.family)?;
            let Some(ids) = self.resolution.get(&Some(family)) else {
                continue;
            };
            let needed = match checked.entry(family) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    k.charge(ids.len());
                    k.check_budget()?;
                    *entry.insert(
                        ids.iter()
                            .any(|&id| k.rigid_head(k.constant_type(id)) == Some(family)),
                    )
                }
                std::collections::hash_map::Entry::Occupied(entry) => *entry.get(),
            };
            if needed {
                fallback.insert(name.clone(), Fallback::Fact(view.arity));
            }
        }
        self.predicates.retain(|name, view| {
            view.written = !view.erased.is_empty() && active.contains(&(name.as_str(), view.arity));
            let available = active.contains(&(view.family.as_str(), view.width()));
            if !available {
                self.blocked.insert(name.clone());
            }
            available
        });
        if !self.blocked.is_empty() {
            // A caller cannot claim exhaustive coverage through a premise
            // whose alias cannot be projected, even if a fact does match.
            let mut users = HashMap::<&str, Vec<&str>>::new();
            for (name, view) in &self.predicates {
                users.entry(&view.family).or_default().push(name);
            }
            for c in &self.clauses {
                // A decision's named premises are conditional on the
                // matched operands. Observe them when actually reached.
                if self.decisions.contains_key(&c.name) || c.name == super::decision::RAW {
                    continue;
                }
                for &g in &c.body {
                    k.tick()?;
                    if let Term::Call(name, _) = &c.nodes[g] {
                        users.entry(name).or_default().push(&c.name);
                    }
                }
            }
            let mut todo: Vec<_> = self.blocked.iter().cloned().collect();
            while let Some(name) = todo.pop() {
                for &caller in users.get(name.as_str()).into_iter().flatten() {
                    k.tick()?;
                    if self.blocked.insert(caller.to_owned()) {
                        todo.push(caller.to_owned());
                    }
                }
            }
        }
        for (i, route) in self.resolve_families(k, &fallback, premises, Some(&active))? {
            self.queries[i].family_route = Some(route);
        }
        Ok(())
    }
}

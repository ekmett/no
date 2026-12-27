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
    // concrete request. A family may be both the starting point of a
    // cycle and a consumer of another family in that cycle.
    fn lf_callers<'a>(
        &'a self,
        k: &mut Kernel,
        unsupported: &HashMap<String, String>,
        premises: &[usize],
        mut roots: Vec<(&'a str, usize)>,
    ) -> Result<HashSet<(&'a str, usize)>, String> {
        use crate::frontend::Argument;
        let mut callers = HashSet::new();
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
                .push(c);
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
            let Some(arms) = clauses.remove(&parent) else {
                continue;
            };
            for c in arms {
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
                        if unsupported.contains_key(key.0) {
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
                    list.push(parent);
                }
            }
        }
        while let Some(child) = todo.pop() {
            if let Some(edges) = users.remove(&child) {
                for parent in edges {
                    k.tick()?;
                    if callers.insert(parent) {
                        todo.push(parent);
                    }
                }
            }
        }
        Ok(callers)
    }

    fn hypothetical(k: &mut Kernel, id: Id) -> Result<Option<Id>, String> {
        let mut ty = k.constant_type(id);
        let mut higher = false;
        loop {
            k.tick()?;
            let wh = k.whnf(ty)?;
            let Node::Pi(_, dom, body, binder) = k.node(wh) else {
                return Ok(if higher { k.rigid_head(wh) } else { None });
            };
            if binder == crate::lf::Binder::Arrow && !higher {
                let domain = k.whnf(dom)?;
                higher = matches!(k.node(domain), Node::Pi(..));
            }
            ty = body;
        }
    }

    fn resolve_ground(
        &self,
        k: &mut Kernel,
        unsupported: &HashMap<String, String>,
        premises: &[usize],
        active: Option<&HashSet<(&str, usize)>>,
    ) -> Result<Vec<(usize, crate::frontend::ProofRoute)>, String> {
        use crate::frontend::ProofRoute;
        if premises.is_empty() && unsupported.is_empty() {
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
            if q.pattern()
                .iter()
                .all(|t| matches!(t, Term::Call(..) | Term::Num(_) | Term::Integer(_)))
            {
                requests.push((i, self.canonical(name, args.len())));
            }
        }
        if requests.is_empty() {
            return Ok(Vec::new());
        }
        let callers = self.lf_callers(
            k,
            unsupported,
            premises,
            requests.iter().map(|r| r.1).collect(),
        )?;
        let mut selected = Vec::new();
        for (i, key) in requests {
            let inherited = callers.contains(&key);
            if inherited || unsupported.contains_key(key.0) {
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
        let mut unsupported = HashMap::new();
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
                    unsupported.insert(name, target);
                }
            }
        }
        if self.predicates.is_empty()
            && unsupported.is_empty()
            && self.blocked.is_empty()
            && self.projections.values().all(|p| !p.steps.is_empty())
        {
            for (i, route) in self.resolve_ground(k, &unsupported, premises, None)? {
                self.queries[i].closed_route = Some(route);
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
            if let Some(name) = unsupported.get(&c.name) {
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
            if !first_order {
                // A suspended premise is still an alternative under the
                // reduced family. Forward its head but retain the LF owner.
                // If the projection cannot express the missing branch,
                // propagate incomplete coverage through the caller graph.
                let Some(view) = view else { continue };
                k.charge(c.body.len());
                k.check_budget()?;
                if !c.body.iter().any(|&i| matches!(c.nodes[i], Term::Pending)) {
                    self.blocked.insert(view.family.clone());
                    continue;
                }
            }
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
        self.predicates.retain(|name, view| {
            view.written = !view.erased.is_empty() && active.contains(&(name.as_str(), view.arity));
            let available = active.contains(&(view.family.as_str(), view.width()));
            if !available {
                self.blocked.insert(name.clone());
            }
            available
        });
        self.resolution.retain(|_, ids| {
            ids.retain(|id| !covered.contains(id));
            !ids.is_empty()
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
        for (i, route) in self.resolve_ground(k, &unsupported, premises, Some(&active))? {
            self.queries[i].closed_route = Some(route);
        }
        Ok(())
    }
}

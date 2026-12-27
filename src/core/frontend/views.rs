//! Compare data definitions by applying each checked head to distinct
//! neutral arguments. A reduct records which slots it actually uses.
//! Neither the original spine nor any of its proof obligations changes.
use super::{HashMap, HashSet, HeadIndex, Id, Kernel, ListIndex, Node, Program, Query, Term};
use crate::lf::{INT, MAX_CHECK_DEPTH, NAT};
use crate::scope::{visible, Scope};
use std::collections::BTreeSet;

mod arithmetic;
mod closed;
pub use closed::SubjectIndices;
pub(super) mod decision;
use arithmetic::Calculation;

// Reducibility is a kernel property. A generated eliminator or
// quotient lift can compute even though it has no defining body.
// The primitive arithmetic heads already have their own lowering.
fn reducible(k: &Kernel, head: Id) -> bool {
    matches!(k.node(head), Node::Const) && k.rigid_head(head).is_none() && !k.polynomial_head(head)
}

fn structural(k: &Kernel, mut head: Id) -> bool {
    let mut arity = 0;
    while let Node::App(f, _) = k.node(head) {
        head = f;
        arity += 1;
    }
    k.rigid_head(head).is_some() || k.partial_eliminator(head, arity)
}

pub enum Reduction {
    Pending,
    Compared(bool),
    Argument(Id),
    Arithmetic(Calculation, Vec<Id>),
    Structure(Structure),
}

pub enum View {
    Arithmetic(Calculation),
    Subject { eliminator: Id, slot: usize },
    Argument(usize),
    Structure(Structure),
    Pending,
}

pub struct Structure {
    nodes: Vec<Term>,
    private: Vec<Id>,
    cost: usize,
}

impl Structure {
    // Static links refer to original arguments. Shapes exposed on
    // a branch already refer to the branch's wires. The root is last.
    pub fn instantiate(
        &self,
        call: Id,
        heap: &mut Vec<Term>,
        indices: &mut Vec<(Id, HeadIndex)>,
        left: &mut usize,
    ) -> Option<Id> {
        self.instantiate_at(Some(call), heap, indices, left)
    }

    pub fn instantiate_at(
        &self,
        call: Option<Id>,
        heap: &mut Vec<Term>,
        indices: &mut Vec<(Id, HeadIndex)>,
        left: &mut usize,
    ) -> Option<Id> {
        *left = left.checked_sub(self.cost)?;
        let off = heap.len();
        for node in &self.nodes {
            let node = match (node, call) {
                (Term::Link(i), None) => Term::Link(*i),
                (Term::Link(i), Some(call)) => {
                    let Term::Call(_, args) = &heap[call] else {
                        unreachable!()
                    };
                    Term::Link(args[*i])
                }
                _ => node.shift(off),
            };
            heap.push(node);
        }
        indices.extend(self.private.iter().map(|i| (off + i, HeadIndex::Private)));
        Some(heap.len() - 1)
    }
}

#[derive(Default)]
struct Builder<'a> {
    // A branch-local result cannot register new definitions. It can
    // retain a visible child only when the program can compare it.
    registered: Option<&'a Program>,
    subject: Option<(Id, usize)>,
    nodes: Vec<Term>,
    memo: HashMap<Id, Id>,
    cost: usize,
}

impl Builder<'_> {
    // Keep a rigid prefix even when a child lies outside first-order
    // syntax. A clash elsewhere can still refute this alternative.
    fn lower(&mut self, k: &mut Kernel, scope: &Scope, t: Id, depth: usize) -> Result<Id, String> {
        if let Some(&slot) = self.memo.get(&t) {
            return Ok(slot);
        }
        let term = if depth > MAX_CHECK_DEPTH {
            Term::Pending
        } else if k.is_instance(t) {
            k.tick()?;
            Term::evidence(k, scope, t)
        } else {
            let value = k.whnf(t)?;
            // Nested visible calls can witness a fresh variable, even if
            // their definitions reduce to inaccessible private constants.
            let mut head = t;
            let mut arity = 0;
            while let Node::App(f, _) = k.node(head) {
                head = f;
                arity += 1;
            }
            let named = depth != 0
                && reducible(k, head)
                && k.spelling(head).is_some_and(|s| {
                    visible(scope, s) && self.registered.is_none_or(|p| p.view(s, arity).is_some())
                });
            match k.node(value) {
                Node::Num(n) | Node::Integer(n) => Term::Num(n),
                _ if named => self.spine(k, scope, t, depth)?,
                Node::Var(i) => Term::Link(i),
                _ if structural(k, value) => self.spine(k, scope, value, depth)?,
                _ => {
                    if depth == 0 && self.registered.is_none() {
                        self.subject = k.data_subject(value)?;
                    }
                    Term::Pending
                }
            }
        };
        let slot = self.nodes.len();
        self.memo.insert(t, slot);
        self.nodes.push(term);
        Ok(slot)
    }

    fn spine(
        &mut self,
        k: &mut Kernel,
        scope: &Scope,
        mut head: Id,
        depth: usize,
    ) -> Result<Term, String> {
        let mut args = Vec::new();
        while let Node::App(f, x) = k.node(head) {
            k.tick()?;
            args.push(self.lower(k, scope, x, depth + 1)?);
            head = f;
        }
        args.reverse();
        self.cost += args.len();
        Ok(match (k.list_ops(), &args[..]) {
            (Some((nil, _)), &[ty]) if head == nil => Term::Nil(ListIndex::Checked(ty)),
            (Some((_, cons)), &[ty, x, xs]) if head == cons => {
                Term::Cons(ListIndex::Checked(ty), x, xs)
            }
            _ => match k.spelling(head) {
                Some(name) if k.lookup(name).ok() == Some(head) => {
                    Term::Call(name.to_owned(), args)
                }
                _ => Term::Pending,
            },
        })
    }
}

fn import_number(
    k: &mut Kernel,
    pool: &mut crate::number::Pool,
    n: crate::number::Word,
) -> Result<crate::number::Word, String> {
    if let crate::number::Digits::Pooled(words) = k.pool().digits(n) {
        for _ in 0..words.len() {
            k.tick()?;
        }
    }
    k.check_budget()?;
    Ok(pool.import(k.pool(), n))
}

impl Program {
    // Borrow the search allowance for one isolated LF trial. No local
    // names, arena IDs or numeric pool offsets may escape.
    pub fn expose(
        &self,
        k: &mut Kernel,
        pool: &mut crate::number::Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        [id, other]: [Id; 2],
        left: &mut usize,
    ) -> Result<Reduction, String> {
        self.expose_at(k, pool, heap, indices, (id, Some(other)), left)
    }

    // A blocked numeric producer has no opposing term. Its result
    // slot is private to the current branch.
    pub fn expose_at(
        &self,
        k: &mut Kernel,
        pool: &mut crate::number::Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        pair: (Id, Option<Id>),
        left: &mut usize,
    ) -> Result<Reduction, String> {
        k.isolated(left, |k| {
            let mut result = self.closed(k, pool, heap, indices, pair)?;
            let nodes: &mut [Term] = match &mut result {
                Reduction::Structure(shape) => &mut shape.nodes,
                Reduction::Arithmetic(calc, _) => &mut calc.template.nodes,
                _ => &mut [],
            };
            for node in nodes {
                if let Term::Num(word) | Term::Integer(word) = node {
                    *word = import_number(k, pool, *word)?;
                }
            }
            k.check_budget()?;
            Ok(result)
        })
    }

    pub fn view(&self, name: &str, arity: usize) -> Option<&View> {
        self.views.get(name)?.get(&arity)
    }

    // The caller inferred a visible spelling, but an imported clause
    // matched the slot first. The private operand may itself be an
    // abbreviation: use its checked nullary view, never private lookup.
    pub fn represents_type(
        &self,
        k: &mut Kernel,
        public: &str,
        private: &str,
        left: &mut usize,
    ) -> Result<bool, String> {
        if !visible(&self.scope, public) || visible(&self.scope, private) {
            return Ok(false);
        }
        let identity = match self.view(private, 0) {
            None => private,
            Some(View::Structure(s)) => match s.nodes.as_slice() {
                [Term::Call(name, args)] if args.is_empty() => name,
                _ => return Ok(false),
            },
            _ => return Ok(false),
        };
        k.isolated(left, |k| {
            k.tick()?;
            let Ok(head) = k.lookup(public) else {
                return Ok(false);
            };
            if k.constant_type(head) != crate::lf::TYPE {
                return Ok(false);
            }
            let ty = k.whnf(head)?;
            Ok(k.rigid_head(ty) == Some(ty) && k.declaration_is(ty, identity))
        })
    }

    pub fn deferred(&self, term: &Term) -> bool {
        matches!(term, Term::Call(name,args)
            if matches!(self.view(name,args.len()), Some(View::Subject { .. } | View::Pending)))
    }

    pub fn has_subjects(&self) -> bool {
        self.subjects
    }

    pub fn has_views(&self, q: &Query) -> bool {
        q.checked_head && !self.views.is_empty()
    }

    // Collect actual checked definitions, including a predicate passed
    // as a callback. Only checked fields participate in data conversion.
    pub(super) fn resolve_views(&mut self, k: &mut Kernel) -> Result<(), String> {
        let mut used = BTreeSet::new();
        let mut predicates = BTreeSet::new();
        let mut collect = |nodes: &[Term], goals: &[Id], query: Option<&Query>, data: bool| {
            let mut skip = None;
            for (slot, node) in nodes.iter().enumerate() {
                if let Term::Scalar(head, args) = node {
                    used.insert((*head, args.len()));
                    continue;
                }
                let Term::Call(name, args) = node else {
                    continue;
                };
                if !k.declared(name) {
                    continue;
                }
                let Ok(head) = k.lookup(name) else { continue };
                if !reducible(k, head) {
                    continue;
                }
                if k.definition(head).is_some() {
                    predicates.insert(head);
                }
                if !data || query.is_some_and(|q| q.root == slot) {
                    continue;
                }
                let goals =
                    skip.get_or_insert_with(|| goals.iter().copied().collect::<HashSet<_>>());
                if !goals.contains(&slot) {
                    used.insert((head, args.len()));
                }
            }
        };
        for q in &self.queries {
            collect(q.pattern(), &q.setup, Some(q), q.checked_head);
        }
        let mut premises = Vec::new();
        let inspect = !self.resolution.is_empty();
        for (i, c) in self.clauses.iter().enumerate() {
            // A free explicit slot can still need an LF proof even
            // when the projected clause has no ordinary body.
            if inspect
                && c.constructor.is_some()
                && !c.spine.is_empty()
                && (!c.body.is_empty()
                    || c.spine
                        .iter()
                        .any(|a| matches!(a, crate::frontend::Argument::Explicit(_))))
            {
                premises.push(i);
            }
            collect(&c.nodes, &c.body, None, c.constructor.is_some());
        }
        // A recovered pair field can contain a reducible child even
        // if the original arithmetic clause kept a pending guard.
        for d in self.decisions.values().filter(|d| d.recovered) {
            collect(&d.template.nodes, &[], None, true);
        }
        for c in self.clauses.iter().filter(|c| c.constructor.is_some()) {
            if let Ok(id) = k.lookup(&c.name) {
                if k.definition(id).is_some() {
                    predicates.insert(id);
                }
            }
        }
        self.resolve_predicates(k, predicates, &premises, &mut used)?;
        // A neutral application can gain arguments only after its
        // constructor is known. Include each aligned arity in data lookup.
        for index in 0..self.queries.len() {
            let Some(delayed) = self.queries[index].delayed.take() else {
                continue;
            };
            let delayed = delayed.prepare(k, self, index)?;
            let q = &mut self.queries[index];
            q.delayed = Some(delayed);
            let Some(plans) = q.plans() else { continue };
            let goals: HashSet<_> = q.setup.iter().copied().collect();
            for &(slot, ref node) in plans.edits() {
                k.tick()?;
                let Term::Call(name, args) = node else {
                    continue;
                };
                if slot == q.root || goals.contains(&slot) {
                    continue;
                }
                let Ok(head) = k.lookup(name) else { continue };
                if reducible(k, head) {
                    used.insert((head, args.len()));
                }
            }
        }
        // A definition can only introduce earlier declarations. Visit in
        // reverse order so each head and arity is compiled at most once.
        let mut data_results = HashSet::new();
        let mut nested = HashSet::new();
        while let Some((head, arity)) = used.pop_last() {
            // A partial eliminator is still a value. Only its later,
            // saturated application may need a reduction view.
            let partial = k.partial_eliminator(head, arity);
            let view = if partial {
                None
            } else {
                self.project_view(k, head, arity, &mut used, &mut data_results)?
            };
            if partial || matches!(view, Some(View::Subject { .. } | View::Pending)) {
                self.nested_views(k, (head, arity), &mut used, &mut nested)?;
            }
            if let Some(view) = view {
                let name = k.spelling(head).unwrap().to_owned();
                self.subjects |= matches!(view, View::Subject { .. });
                self.views.entry(name).or_default().insert(arity, view);
            }
        }
        self.resolve_operands(k, &data_results)
    }

    // The neutral projection stops at a blocked case. Its handlers
    // may later expose data applications that never occur in a clause
    // or query. Walk only reachable checked bodies, including shared
    // handlers. An operator passed as a value can also be saturated
    // by a callback, so register both arities before search.
    fn nested_views(
        &mut self,
        k: &mut Kernel,
        root: (Id, usize),
        used: &mut BTreeSet<(Id, usize)>,
        seen: &mut HashSet<(Id, usize)>,
    ) -> Result<(), String> {
        let mut todo = vec![root];
        while let Some((id, arity)) = todo.pop() {
            k.tick()?;
            if !seen.insert((id, arity)) {
                continue;
            }
            match k.node(id) {
                Node::App(f, x) => {
                    todo.push((f, arity + 1));
                    todo.push((x, 0));
                }
                Node::Const => {
                    if let Some(body) = k.definition(id) {
                        todo.push((body, 0));
                    }
                    let Some(name) = k.spelling(id) else { continue };
                    if !visible(&self.scope, name) || k.lookup(name) != Ok(id) {
                        continue;
                    }
                    let name = name.to_owned();
                    let full = self.signatures.parameters(k, &name)?.len();
                    if reducible(k, id) {
                        if id != root.0 {
                            used.insert((id, arity));
                        }
                        if full > arity && self.view(&name, full).is_none() {
                            used.insert((id, full));
                        }
                    }
                }
                mut node => {
                    let mut i = 0;
                    while let Some((child, _)) = node.child(i) {
                        todo.push((*child, 0));
                        i += 1;
                    }
                }
            }
        }
        Ok(())
    }

    fn project_view(
        &mut self,
        k: &mut Kernel,
        head: Id,
        arity: usize,
        used: &mut BTreeSet<(Id, usize)>,
        data_results: &mut HashSet<(Id, usize)>,
    ) -> Result<Option<View>, String> {
        let mut ty = k.constant_type(head);
        let mut domains = Vec::new();
        let mut independent = true;
        for _ in 0..arity {
            k.tick()?;
            let kind = k.whnf(ty)?;
            let Node::Pi(_, domain, rest, binder) = k.node(kind) else {
                // An abstract motive can hide the arrows of the result.
                // The eliminator still has a fixed subject before them.
                return Ok(Some(match k.subject_slot(head, arity) {
                    Some(slot) => View::Subject {
                        eliminator: head,
                        slot,
                    },
                    None => View::Pending,
                }));
            };
            independent &= binder != super::Binder::Implicit && k.fixed_under(rest, 0);
            domains.push(domain);
            ty = rest;
        }
        let result = k.whnf(ty)?;
        let scalar = matches!(result, NAT | INT);
        if !scalar && k.rigid_head(result).is_some() {
            data_results.insert((head, arity));
        }
        let mut t = head;
        for i in 0..arity {
            let x = k.push(Node::Var(i));
            t = k.push(Node::App(t, x));
        }
        if scalar && arity != 0 && independent {
            for domain in &mut domains {
                *domain = k.whnf(*domain)?;
            }
            if let Some(calc) = Calculation::project(k, t, domains)? {
                return Ok(Some(View::Arithmetic(calc)));
            }
        }
        let mut b = Builder::default();
        let root = b.lower(k, &self.scope, t, 0)?;
        Ok(Some(match b.nodes[root] {
            Term::Link(i) if i < arity => View::Argument(i),
            // Computed scalar indices have their own evaluator. A literal
            // already exposed at neutral inputs needs no inversion.
            Term::Num(_) if scalar && arity == 0 => return Ok(None),
            Term::Pending => match b.subject {
                Some((eliminator, slot)) if slot < arity => View::Subject { eliminator, slot },
                _ => View::Pending,
            },
            _ => {
                let mut private = Vec::new();
                for (i, node) in b.nodes.iter().enumerate() {
                    if let Term::Call(f, args) = node {
                        if visible(&self.scope, f) {
                            let decl = k.lookup(f)?;
                            if reducible(k, decl) {
                                used.insert((decl, args.len()));
                            }
                            self.signatures.parameters(k, f)?;
                        } else {
                            private.push(i);
                        }
                    }
                }
                View::Structure(Structure {
                    private,
                    cost: b.cost + b.nodes.len(),
                    nodes: b.nodes,
                })
            }
        }))
    }
}

mod predicate;
pub(super) use predicate::Predicate;

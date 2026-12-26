//! A checked definition applied to distinct neutral numbers can yield
//! an arithmetic expression without revealing the original arguments.
//! Compare results, never infer equality of inputs from equal results.
use super::{HashMap, HashSet, Id, Kernel, Program, Term, View, INT, MAX_CHECK_DEPTH, NAT};
use crate::frontend::{builtin, Clause, ListIndex, Operand};

// Scalar equality, decisions and named conclusions use the same neutral
// slots and first-use equations. A raw conclusion already has its own
// binder guards. Other callers retain every field, with numeric guards
// only on the scalar domains.
pub(super) struct Template {
    pub(super) arity: usize,
    pub(super) nodes: Vec<Term>,
    setup: Vec<Id>,
}

impl Template {
    pub(super) fn project(
        k: &mut Kernel,
        arity: usize,
        domains: Vec<Id>,
        fields: &mut [Id],
        calls: bool,
    ) -> Result<Self, String> {
        let mut nodes = vec![Term::Free; arity];
        let mut setup = Vec::new();
        for (i, domain) in domains.into_iter().enumerate() {
            let guard = match domain {
                INT => "$integer",
                NAT => builtin::NATURAL,
                _ => continue,
            };
            setup.push(nodes.len());
            nodes.push(Term::Call(guard.into(), vec![i]));
        }
        let mut memo = HashMap::new();
        for field in fields.iter_mut() {
            *field =
                lower(k, *field, arity, 0, &mut nodes, &mut memo, calls)?.unwrap_or_else(|| {
                    nodes.push(Term::Pending);
                    nodes.len() - 1
                });
        }
        crate::anf::normalize(&mut nodes, fields, &mut setup);
        Ok(Self {
            arity,
            nodes,
            setup,
        })
    }

    pub(super) fn cost(&self) -> usize {
        self.setup.len()
            + self
                .nodes
                .iter()
                .map(|n| match n {
                    Term::Call(_, args) => 1 + args.len(),
                    _ => 1,
                })
                .sum::<usize>()
    }

    pub(super) fn instantiate(
        &self,
        args: &[Id],
        heap: &mut Vec<Term>,
        mut post: impl FnMut(Id),
    ) -> Id {
        let off = heap.len();
        heap.extend(args.iter().copied().map(Term::Link));
        heap.extend(self.nodes[self.arity..].iter().map(|n| n.shift(off)));
        for &g in self.setup.iter().rev() {
            post(g + off);
        }
        off
    }
}

pub struct Calculation {
    pub(super) template: Template,
    result: Id,
    pub cost: usize,
}

impl Calculation {
    pub(super) fn project(
        k: &mut Kernel,
        term: Id,
        domains: Vec<Id>,
    ) -> Result<Option<Self>, String> {
        let mut fields = [term];
        let template = Template::project(k, domains.len(), domains, &mut fields, false)?;
        let [result] = fields;
        if matches!(template.nodes[result], Term::Pending) {
            return Ok(None);
        }
        Ok(Some(Self {
            cost: template.cost(),
            template,
            result,
        }))
    }

    pub fn instantiate(&self, args: &[Id], heap: &mut Vec<Term>, post: impl FnMut(Id)) -> Id {
        self.template.instantiate(args, heap, post) + self.result
    }
}

fn lower(
    k: &mut Kernel,
    t: Id,
    arity: usize,
    depth: usize,
    nodes: &mut Vec<Term>,
    memo: &mut HashMap<Id, Id>,
    calls: bool,
) -> Result<Option<Id>, String> {
    k.tick()?;
    if let Some(&id) = memo.get(&t) {
        return Ok(Some(id));
    }
    if depth >= MAX_CHECK_DEPTH {
        return Ok(None);
    }
    let exposed = k.whnf(t)?;
    let term = match Operand::read(k, exposed) {
        Some(Operand::Variable(i)) if i < arity => return Ok(Some(i)),
        Some(Operand::Literal(w, _)) => Term::Num(w),
        Some(Operand::Widen(x)) => return lower(k, x, arity, depth + 1, nodes, memo, calls),
        Some(Operand::Binary(op, name, x, y)) if k.polynomial_head(op) => {
            let name = name.to_owned();
            let Some(a) = lower(k, x, arity, depth + 1, nodes, memo, calls)? else {
                return Ok(None);
            };
            let Some(b) = lower(k, y, arity, depth + 1, nodes, memo, calls)? else {
                return Ok(None);
            };
            Term::Call(name, vec![a, b])
        }
        // Decision fields may consume a named calculation or a case
        // after views are known. Calculations themselves must close
        // over arithmetic, so never introduce recursive calls there.
        _ if calls => {
            let Some((head, mut args)) = Operand::open_application(k, t) else {
                return Ok(None);
            };
            for arg in &mut args {
                let Some(slot) = lower(k, *arg, arity, depth + 1, nodes, memo, calls)? else {
                    return Ok(None);
                };
                *arg = slot;
            }
            Term::Scalar(head, args)
        }
        _ => return Ok(None),
    };
    let id = nodes.len();
    nodes.push(term);
    memo.insert(t, id);
    Ok(Some(id))
}

impl Program {
    pub fn head_equation(&self, rule: usize, goal: Id) -> bool {
        self.head_equations.contains(&(rule, goal))
    }
    // ANF emits operands before users. Post one call per distinct
    // application just before its first use. The template itself is
    // shared across clauses and instantiated only on the chosen branch.
    pub(super) fn resolve_operands(
        &mut self,
        k: &mut Kernel,
        data_results: &HashSet<(Id, usize)>,
    ) -> Result<(), String> {
        let clauses = self
            .clauses
            .iter_mut()
            .filter(|c| c.constructor.is_some())
            .map(|c| (&mut c.nodes, &mut c.body));
        let templates = self
            .decisions
            .values_mut()
            .map(|plan| (&mut plan.template.nodes, &mut plan.template.setup));
        for (nodes, body) in clauses.chain(templates) {
            let mut shared = HashMap::new();
            let mut setup = Vec::new();
            for i in 0..nodes.len() {
                if !matches!(nodes[i], Term::Scalar(..)) {
                    continue;
                }
                let Term::Scalar(id, args) = std::mem::replace(&mut nodes[i], Term::Pending) else {
                    unreachable!()
                };
                let name = k.spelling(id).ok_or("missing operand")?;
                // A nested definition can return a constructor. Keep
                // that call intact for its consumer's checked LF read.
                if data_results.contains(&(id, args.len())) {
                    nodes[i] = Term::Call(name.to_owned(), args);
                    continue;
                }
                if !matches!(
                    self.views.get(name).and_then(|v| v.get(&args.len())),
                    Some(View::Arithmetic(_) | View::Subject { .. })
                ) {
                    continue;
                }
                let name = name.to_owned();
                k.tick()?;
                for _ in &args {
                    k.tick()?;
                }
                let key = (id, args);
                if let Some(&out) = shared.get(&key) {
                    nodes[i] = Term::Link(out);
                    continue;
                }
                nodes[i] = Term::Free;
                let expr = nodes.len();
                nodes.push(Term::Call(name, key.1.clone()));
                setup.push((i, nodes.len()));
                nodes.push(Term::Calculate(i, expr));
                shared.insert(key, i);
            }
            if !setup.is_empty() {
                let mut setup = setup.into_iter().peekable();
                for g in std::mem::take(body) {
                    while let Some((_, d)) = setup.next_if(|&(i, _)| i < g) {
                        body.push(d);
                    }
                    body.push(g);
                }
                body.extend(setup.map(|(_, d)| d));
            }
        }
        let compound = self.decisions.values().any(|d| d.compound.is_some());
        if !self.decisions.is_empty() {
            for (rule, c) in self.clauses.iter().enumerate() {
                if c.constructor.as_deref().is_some_and(|f| f != "decide")
                    && (self.decisions.contains_key(&c.name) || compound)
                {
                    field_equations(k, c, &self.decisions, |g| {
                        self.head_equations.insert((rule, g));
                    })?;
                }
            }
        }
        for plan in self.decisions.values_mut() {
            plan.cost = plan.template.cost() + plan.fields.len();
        }
        Ok(())
    }
}

// Trace ordinary consumers first. A writer shared with an arithmetic
// guard still has to produce a number. Only a field used exclusively
// by a named conclusion or whole premise can keep a neutral LF value.
fn field_equations(
    k: &mut Kernel,
    c: &Clause,
    decisions: &HashMap<String, super::decision::Decision>,
    mut record: impl FnMut(Id),
) -> Result<(), String> {
    let mut fields = Vec::new();
    let mut writers = HashMap::new();
    let mut todo = Vec::new();
    for &g in &c.body {
        k.tick()?;
        match c.nodes[g] {
            Term::Define(out, rhs) | Term::Calculate(out, rhs) => {
                writers.insert(out, (g, rhs));
            }
            Term::Call(ref name, _)
                if decisions.get(name).is_some_and(|d| d.compound.is_some()) =>
            {
                fields.push(g)
            }
            _ => todo.push(g),
        }
    }
    if writers.is_empty() {
        return Ok(());
    }
    let mut seen = HashSet::new();
    if decisions.contains_key(&c.name) {
        fields.extend_from_slice(&c.head);
    }
    for (mut todo, field) in [(todo, false), (fields, true)] {
        while let Some(i) = todo.pop() {
            k.tick()?;
            if !seen.insert(i) {
                continue;
            }
            if let Some(&(g, rhs)) = writers.get(&i) {
                if field {
                    record(g);
                }
                todo.push(rhs);
            }
            match &c.nodes[i] {
                Term::Link(x) | Term::Define(_, x) | Term::Calculate(_, x) => todo.push(*x),
                Term::Call(_, xs) | Term::Scalar(_, xs) => todo.extend_from_slice(xs),
                Term::Apply(f, xs) => {
                    todo.push(*f);
                    todo.extend_from_slice(xs);
                }
                Term::Nil(index) | Term::Cons(index, ..) => {
                    todo.extend(index.slot());
                    if let ListIndex::Written { call, .. } = index {
                        todo.push(*call);
                    }
                    if let Term::Cons(_, x, xs) = c.nodes[i] {
                        todo.extend([x, xs]);
                    }
                }
                Term::Dictionary(crate::frontend::Dictionary::Deferred { carrier, .. }) => {
                    todo.push(*carrier)
                }
                Term::Dictionary(_) | Term::Forced(_) => (),
                Term::Free | Term::Num(_) | Term::Integer(_) | Term::Atom(..) | Term::Pending => (),
            }
        }
    }
    Ok(())
}

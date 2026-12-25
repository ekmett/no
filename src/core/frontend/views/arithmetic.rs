//! A checked definition applied to distinct neutral numbers can yield
//! an arithmetic expression without revealing the original arguments.
//! Compare results, never infer equality of inputs from equal results.
use super::{HashMap, Id, Kernel, Program, Term, View, INT, MAX_CHECK_DEPTH, NAT};
use crate::frontend::{builtin, Operand};

// Scalar equality, decisions and named conclusions use the same neutral
// slots and first-use equations. A raw conclusion already has its own
// binder guards. Every other caller supplies the independent input sorts.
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
    ) -> Result<Self, String> {
        let mut nodes = vec![Term::Free; arity];
        let mut setup = Vec::new();
        for (i, domain) in domains.into_iter().enumerate() {
            let guard = match domain {
                INT => "$integer",
                NAT => builtin::NATURAL,
                _ => unreachable!(),
            };
            setup.push(nodes.len());
            nodes.push(Term::Call(guard.into(), vec![i]));
        }
        let mut memo = HashMap::new();
        for field in fields.iter_mut() {
            *field = lower(k, *field, arity, 0, &mut nodes, &mut memo)?.unwrap_or_else(|| {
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
    template: Template,
    result: Id,
    pub cost: usize,
}

impl Calculation {
    pub(super) fn project(
        k: &mut Kernel,
        head: Id,
        term: Id,
        arity: usize,
    ) -> Result<Option<Self>, String> {
        let Some((domains, _)) = crate::frontend::computed::signature(k, head, arity)? else {
            return Ok(None);
        };
        let mut fields = [term];
        let template = Template::project(k, arity, domains, &mut fields)?;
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
        Some(Operand::Widen(x)) => return lower(k, x, arity, depth + 1, nodes, memo),
        Some(Operand::Binary(op, name, x, y)) if k.polynomial_head(op) => {
            let name = name.to_owned();
            let Some(a) = lower(k, x, arity, depth + 1, nodes, memo)? else {
                return Ok(None);
            };
            let Some(b) = lower(k, y, arity, depth + 1, nodes, memo)? else {
                return Ok(None);
            };
            Term::Call(name, vec![a, b])
        }
        _ => return Ok(None),
    };
    let id = nodes.len();
    nodes.push(term);
    memo.insert(t, id);
    Ok(Some(id))
}

impl Program {
    // ANF emits operands before users. Post one call per distinct
    // application just before its first use. The template itself is
    // shared across clauses and instantiated only on the chosen branch.
    pub(in crate::frontend) fn resolve_operands(&mut self, k: &mut Kernel) -> Result<(), String> {
        if self.views.is_empty() {
            return Ok(());
        }
        for c in self.clauses.iter_mut().filter(|c| c.constructor.is_some()) {
            let mut shared = HashMap::new();
            let mut setup = Vec::new();
            for i in 0..c.nodes.len() {
                if !matches!(c.nodes[i], Term::Scalar(..)) {
                    continue;
                }
                let Term::Scalar(id, args) = std::mem::replace(&mut c.nodes[i], Term::Pending)
                else {
                    unreachable!()
                };
                let name = k.spelling(id).ok_or("missing operand")?;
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
                    c.nodes[i] = Term::Link(out);
                    continue;
                }
                c.nodes[i] = Term::Free;
                let expr = c.nodes.len();
                c.nodes.push(Term::Call(name, key.1.clone()));
                setup.push((i, c.nodes.len()));
                c.nodes.push(Term::Calculate(i, expr));
                shared.insert(key, i);
            }
            if !setup.is_empty() {
                let mut setup = setup.into_iter().peekable();
                for g in std::mem::take(&mut c.body) {
                    while let Some((_, d)) = setup.next_if(|&(i, _)| i < g) {
                        c.body.push(d);
                    }
                    c.body.push(g);
                }
                c.body.extend(setup.map(|(_, d)| d));
            }
        }
        Ok(())
    }
}

//! A checked definition applied to distinct neutral numbers can yield
//! an arithmetic expression without revealing the original arguments.
//! Compare results, never infer equality of inputs from equal results.
use super::{HashMap, Id, Kernel, Term, INT, MAX_CHECK_DEPTH, NAT};
use crate::frontend::{builtin, Operand};

pub struct Calculation {
    arity: usize,
    nodes: Vec<Term>,
    setup: Vec<Id>,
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
        let Some(root) = lower(k, term, arity, 0, &mut nodes, &mut HashMap::new())? else {
            return Ok(None);
        };
        let mut roots = [root];
        crate::anf::normalize(&mut nodes, &mut roots, &mut setup);
        let cost = setup.len()
            + nodes
                .iter()
                .map(|n| match n {
                    Term::Call(_, args) => 1 + args.len(),
                    _ => 1,
                })
                .sum::<usize>();
        Ok(Some(Self {
            arity,
            nodes,
            setup,
            result: roots[0],
            cost,
        }))
    }

    // ANF puts the original parameters first. Preserve those exact
    // slots and allocate only the body inside the current branch.
    pub fn instantiate(&self, args: &[Id], heap: &mut Vec<Term>, mut post: impl FnMut(Id)) -> Id {
        let off = heap.len();
        heap.extend(args.iter().copied().map(Term::Link));
        heap.extend(self.nodes[self.arity..].iter().map(|n| n.shift(off)));
        for &g in self.setup.iter().rev() {
            post(g + off);
        }
        self.result + off
    }
}

pub(super) fn lower(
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

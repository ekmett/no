//! Runtime specialization of transparent arithmetic families. The generic
//! clause and the LF definition survive compilation. Only search dispatch
//! changes. The kernel knows LT, NE and &, but no permutation primitive.
use crate::frontend::{Clause, Id, Program, Term};
use crate::lf::{Kernel, Node, TYPE};
use crate::number::Word;

#[derive(Clone, Copy)]
enum Tree {
    Leaf(usize),
    Both(usize, usize),
}
pub struct Candidate {
    pub(crate) clause: usize,
    shape: Vec<Tree>,
}

// Sharing is scoped to one predicate. Operands are ordinary LF terms.
// A repeated application references the same arithmetic result wire.
#[derive(Default)]
struct Scalars {
    literals: std::collections::HashMap<Word, Id>,
    applications: std::collections::HashMap<(bool, Id, Id), Id>,
}

impl Scalars {
    fn operand(&mut self, k: &Kernel, c: &mut Clause, t: Id) -> Option<Id> {
        match k.node(t) {
            Node::Var(i) => c.head.get(c.head.len().checked_sub(i + 1)?).copied(),
            Node::Num(n) => {
                if let Some(&id) = self.literals.get(&n) {
                    return Some(id);
                }
                let id = c.nodes.len();
                c.nodes.push(Term::Num(n));
                self.literals.insert(n, id);
                Some(id)
            }
            Node::App(f, y) => {
                let Node::App(op, x) = k.node(f) else {
                    return None;
                };
                let mul = match k.spelling(op)? {
                    "add" => false,
                    "mul" => true,
                    _ => return None,
                };
                let a = self.operand(k, c, x)?;
                let b = self.operand(k, c, y)?;
                let key = (mul, a, b);
                if let Some(&id) = self.applications.get(&key) {
                    return Some(id);
                }
                let result = c.nodes.len();
                c.nodes.push(Term::Free);
                let expr = c.nodes.len();
                c.nodes.push(Term::Call(
                    if mul { "*" } else { "+" }.to_string(),
                    vec![a, b],
                ));
                c.body.push(c.nodes.len());
                c.nodes.push(Term::Define(result, expr));
                self.applications.insert(key, result);
                Some(result)
            }
            _ => None,
        }
    }

    // Adjacent inclusive bounds on one variable form the same executable
    // interval as a search-language between goal. Both endpoints are
    // constants, so this never delays a partially known bound.
    fn interval(c: &mut Clause, a: Id, b: Id) -> bool {
        if !matches!(c.nodes[a], Term::Free) || !matches!(c.nodes[b], Term::Num(_)) {
            return false;
        }
        let Some(&previous) = c.body.last() else {
            return false;
        };
        let Term::Call(op, args) = &c.nodes[previous] else {
            return false;
        };
        if op != "<="
            || args.len() != 2
            || args[1] != a
            || !matches!(c.nodes[args[0]], Term::Num(_))
        {
            return false;
        }
        c.nodes[previous] = Term::Call("$between".to_string(), vec![args[0], b, a]);
        true
    }

    fn flatten(
        &mut self,
        k: &Kernel,
        c: &mut Clause,
        t: Id,
        shape: &mut Vec<Tree>,
    ) -> Option<usize> {
        let item = if let Node::With(l, r) = k.node(t) {
            Tree::Both(self.flatten(k, c, l, shape)?, self.flatten(k, c, r, shape)?)
        } else {
            // Only an atomic comparison is complemented here. The kernel
            // still checks decide against the original positive or negative type.
            let (negative, atom) = match k.node(t) {
                Node::Not(inner) => (true, inner),
                _ => (false, t),
            };
            let Node::App(f, y) = k.node(atom) else {
                return None;
            };
            let Node::App(op, x) = k.node(f) else {
                return None;
            };
            let relation = k.spelling(op)?;
            let (name, x, y) = match (negative, relation) {
                (false, "LT" | "NE") => (relation, x, y),
                (true, "LT") => ("<=", y, x),
                (true, "NE") => ("=", x, y),
                _ => return None,
            };
            // Materialize the target of an equation first. Its bounds may
            // already be known while the other side still contains holes.
            let (a, b) = if name == "=" {
                let b = self.operand(k, c, y)?;
                (self.operand(k, c, x)?, b)
            } else {
                (self.operand(k, c, x)?, self.operand(k, c, y)?)
            };
            if name == "<=" && Self::interval(c, a, b) {
                Tree::Leaf(c.body.len() - 1)
            } else {
                let leaf = Tree::Leaf(c.body.len());
                c.body.push(c.nodes.len());
                c.nodes.push(Term::Call(name.to_string(), vec![a, b]));
                leaf
            }
        };
        shape.push(item);
        Some(shape.len() - 1)
    }
}

// Extract only first-order conjunctions over fully abstracted nat inputs.
// In particular, a partially recognized formula never becomes a clause.
pub fn lower(
    program: &mut Program,
    k: &Kernel,
    name: &str,
    mut kind: Id,
    mut body: Id,
    line: usize,
) {
    let mut arity = 0;
    while let Node::Pi(_, a, b, _) = k.node(kind) {
        if k.spelling(a) != Some("nat") {
            return;
        }
        let Node::Lam(_, rhs) = k.node(body) else {
            return;
        };
        arity += 1;
        kind = b;
        body = rhs;
    }
    if kind != TYPE || arity == 0 {
        return;
    }
    let mut clause = Clause {
        label: name.to_string(),
        name: name.to_string(),
        line,
        head: (0..arity).collect(),
        body: Vec::new(),
        constructor: Some("decide".to_string()),
        spine: Vec::new(),
        nodes: vec![Term::Free; arity],
    };
    let mut shape = Vec::new();
    if Scalars::default()
        .flatten(k, &mut clause, body, &mut shape)
        .is_none()
    {
        return;
    }
    for i in 0..arity {
        clause.body.push(clause.nodes.len());
        clause
            .nodes
            .push(Term::Call("natural".to_string(), vec![i]));
    }
    // Only the unchanged comparison tree can be a permutation candidate.
    if clause.body[..clause.body.len() - arity].iter().all(|&i| {
        matches!(
            &clause.nodes[i], Term::Call(op,_) if op=="LT" || op=="NE"
        )
    }) {
        program.candidates.push(Candidate {
            clause: program.clauses.len(),
            shape,
        });
    }
    program.clauses.push(clause);
}

fn literal(c: &Clause, i: Id, n: usize) -> bool {
    matches!(c.nodes[i],Term::Num(w) if w.same(Word::small(n)))
}

// For each canonical obligation locate exactly one source leaf. The plan
// expects 0 < xi < n+1 for each slot, and xi != xj for every unordered pair.
// An extra guard, duplicate edge or missing edge must keep the scalar path.
fn schedule(c: &Clause) -> Option<Vec<usize>> {
    let n = c.head.len();
    let count = 2 * n + n * (n - 1) / 2;
    if c.body.len() != count + n {
        return None;
    }
    let mut order = vec![count; count];
    for (i, &id) in c.body[..count].iter().enumerate() {
        let Term::Call(op, args) = &c.nodes[id] else {
            return None;
        };
        let (x, y) = (args[0], args[1]);
        let slot = match op.as_str() {
            "LT" if y < n && literal(c, x, 0) => 2 * y,
            "LT" if x < n && literal(c, y, n + 1) => 2 * x + 1,
            "NE" if x < n && y < n && x != y => {
                let (a, b) = (x.min(y), x.max(y));
                2 * n + a * (2 * n - a - 1) / 2 + b - a - 1
            }
            _ => return None,
        };
        if order[slot] != count {
            return None;
        }
        order[slot] = i;
    }
    Some(order)
}

fn project(tree: &[Tree], at: usize, h: String, out: &mut [String]) {
    match tree[at] {
        Tree::Leaf(i) => out[i] = h,
        Tree::Both(l, r) => {
            project(tree, l, format!("fst {}", h), out);
            project(tree, r, format!("snd {}", h), out);
        }
    }
}
fn assemble(tree: &[Tree], at: usize, leaves: &[String]) -> String {
    match tree[at] {
        Tree::Leaf(i) => leaves[i].clone(),
        Tree::Both(l, r) => format!(
            "<{}, {}>",
            assemble(tree, l, leaves),
            assemble(tree, r, leaves)
        ),
    }
}

// Target semantics in canonical slot order. Preserve orientation of NE,
// whose native interpretation is symmetric. No permutation axiom enters LF.
fn law(c: &Clause, tree: &[Tree], order: &[usize]) -> String {
    let n = c.head.len();
    let mut prefix = "arg".to_string();
    while c.name.starts_with(&prefix) {
        prefix.push('x');
    }
    let names: Vec<_> = (0..n).map(|i| format!("{}{}", prefix, i)).collect();
    let args = names.join(" ");
    let src = format!("({} {})", c.name, args);
    let mut atoms = Vec::new();
    for x in &names {
        atoms.push(format!("LT 0 {}", x));
        atoms.push(format!("LT {} {}", x, n + 1));
    }
    for a in 0..n {
        for b in a + 1..n {
            let Term::Call(_, xs) = &c.nodes[c.body[order[atoms.len()]]] else {
                unreachable!()
            };
            let (i, j) = if xs[0] == a { (a, b) } else { (b, a) };
            atoms.push(format!("NE {} {}", names[i], names[j]));
        }
    }
    let target = format!("({})", atoms.join(" & "));
    let m = order.len();
    let mut canon = vec![Tree::Leaf(0)];
    for i in 1..m {
        let l = canon.len() - 1;
        canon.push(Tree::Leaf(i));
        canon.push(Tree::Both(l, l + 1));
    }
    let mut fwd = "h".to_string();
    let mut rev = "h".to_string();
    let left_assoc = tree.iter().enumerate().all(|(i, t)| match *t {
        Tree::Leaf(_) => true,
        Tree::Both(l, r) => r + 1 == i && l + 2 == i,
    });
    if !left_assoc || order.iter().enumerate().any(|(i, &j)| i != j) {
        let mut from = vec![String::new(); m];
        let mut to = vec![String::new(); m];
        project(tree, tree.len() - 1, "h".to_string(), &mut from);
        project(&canon, canon.len() - 1, "h".to_string(), &mut to);
        let mut a = vec![String::new(); m];
        let mut b = vec![String::new(); m];
        for (i, &j) in order.iter().enumerate() {
            a[i] = from[j].clone();
            b[j] = to[i].clone();
        }
        fwd = assemble(&canon, canon.len() - 1, &a);
        rev = assemble(tree, tree.len() - 1, &b);
    }
    format!("%check (fn {} => <fn h => {}, fn h => {}>) :\n  pi (0 {} : nat).\n    ({} -o {}) &\n    ({} -o {}).\n",args,fwd,rev,args,src,target,target,src)
}

pub fn specialize(program: &mut Program, k: &mut Kernel, show: bool) -> Result<(), String> {
    for candidate in &program.candidates {
        let c = &program.clauses[candidate.clause];
        let n = c.head.len();
        // Keep expanded evaluation for overloads, extra rules or a large
        // equivalence term. Matching must be optional for program validity.
        if n > 16
            || program
                .clauses
                .iter()
                .filter(|d| d.name == c.name && d.head.len() == n)
                .count()
                != 1
        {
            continue;
        }
        let Some(order) = schedule(c) else { continue };
        let text = law(c, &candidate.shape, &order);
        if let Err(e) = k.check_law(&text) {
            if show {
                return Err(e);
            }
            continue;
        }
        program.permutations.insert(c.name.clone(), n);
        if show {
            print!("{}", text);
        }
    }
    Ok(())
}

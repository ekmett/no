//! Specialize checked list constraints and transparent arithmetic families.
//! Generic clauses and LF definitions survive compilation. Only search
//! dispatch changes. The kernel knows lt, ne and &, but no permutation primitive.
use crate::frontend::{
    builtin, negated_conjunction, Aggregate, Argument, Arithmetic, Candidate, Clause, DecisionPart,
    Id, Operand, Program, Term, Tree,
};
use crate::lf::{Kernel, Node, INT, NAT, TYPE};
use crate::number::Word;
use std::collections::{BTreeSet, HashMap};

// Sharing is scoped to one predicate. Operands are ordinary LF terms.
// A repeated application references the same arithmetic result wire.
#[derive(Default)]
struct Scalars {
    literals: HashMap<Word, Id>,
    applications: HashMap<(Id, Id, Id), Id>,
    integers: BTreeSet<Id>,
}

impl Scalars {
    fn operand(&mut self, k: &Kernel, c: &mut Clause, t: Id) -> Option<Id> {
        let Some(op) = Operand::read(k, t) else {
            let value = Operand::application(k, t, |arg| self.operand(k, c, arg));
            c.nodes.push(value.unwrap_or(Term::Pending));
            return Some(c.nodes.len() - 1);
        };
        match op {
            Operand::Variable(i) => c.head.get(c.head.len().checked_sub(i + 1)?).copied(),
            Operand::Scalar(id) => {
                c.nodes.push(Term::Scalar(id, Vec::new()));
                Some(c.nodes.len() - 1)
            }
            Operand::Literal(n, signed) => {
                let id = *self.literals.entry(n).or_insert_with(|| {
                    c.nodes.push(Term::Num(n));
                    c.nodes.len() - 1
                });
                if signed {
                    self.integers.insert(id);
                }
                Some(id)
            }
            // A checked widening preserves the wire's value. Keep its signed
            // use visible even for a complemented equality between naturals.
            Operand::Widen(x) => {
                let id = self.operand(k, c, x)?;
                self.integers.insert(id);
                Some(id)
            }
            Operand::Binary(op, operation, x, y) => {
                let a = self.operand(k, c, x)?;
                let b = self.operand(k, c, y)?;
                let key = (op, a, b);
                if let Some(&id) = self.applications.get(&key) {
                    return Some(id);
                }
                let result = c.nodes.len();
                c.nodes.push(Term::Free);
                let expr = c.nodes.len();
                c.nodes.push(Term::Call(operation.to_string(), vec![a, b]));
                c.body.push(c.nodes.len());
                c.nodes.push(Term::Define(result, expr));
                self.applications.insert(key, result);
                Some(result)
            }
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
        c.nodes[previous] = Term::Call(builtin::BETWEEN.to_string(), vec![args[0], b, a]);
        true
    }

    fn flatten(
        &mut self,
        k: &Kernel,
        c: &mut Clause,
        t: Id,
        shape: &mut Vec<Tree>,
    ) -> Option<usize> {
        let item = match Arithmetic::read(k, t) {
            Some(Arithmetic::Negated(inner)) => {
                let goal = negated_conjunction(k, inner, |part| match part {
                    DecisionPart::Operand(id) => self.operand(k, c, id),
                    DecisionPart::Test(node) => {
                        c.nodes.push(node);
                        Some(c.nodes.len() - 1)
                    }
                })?;
                c.body.push(goal);
                Tree::Leaf(c.body.len() - 1)
            }
            Some(Arithmetic::Both(l, r)) => {
                Tree::Both(self.flatten(k, c, l, shape)?, self.flatten(k, c, r, shape)?)
            }
            Some(Arithmetic::Compare(name, x, y)) => {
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
            }
            None => {
                c.body.push(c.nodes.len());
                c.nodes.push(Term::Pending);
                Tree::Leaf(c.body.len() - 1)
            }
        };
        shape.push(item);
        Some(shape.len() - 1)
    }
}

// Only fully abstracted numeric families with a decision body qualify.
// A partial projection retains its pending guards and cannot specialize.
pub fn lower(
    program: &mut Program,
    k: &Kernel,
    name: &str,
    mut kind: Id,
    mut body: Id,
    line: usize,
) {
    let mut sorts = Vec::new();
    let mut aliases = None;
    while let Node::Pi(_, a, b, _) = k.node(kind) {
        if let Node::Lam(_, rhs) = k.node(body) {
            body = rhs;
        } else if !Arithmetic::alias(k, body) {
            return;
        }
        // Discovery has an immutable view of the checked signature. Only
        // potentially reducible domains need an arena for normalization.
        let sort = if matches!(k.node(a), Node::Const | Node::App(..)) && k.rigid_head(a).is_none()
        {
            let Ok(sort) = aliases.get_or_insert_with(|| k.clone()).whnf(a) else {
                return;
            };
            sort
        } else {
            a
        };
        if !matches!(sort, NAT | INT) {
            return;
        }
        sorts.push(sort);
        kind = b;
    }
    let arity = sorts.len();
    if kind != TYPE || arity == 0 || !(Arithmetic::decision(k, body) || Arithmetic::alias(k, body))
    {
        return;
    }
    let mut clause = Clause {
        label: name.to_string(),
        name: name.to_string(),
        line,
        head: (0..arity).collect(),
        indices: Vec::new(),
        body: Vec::new(),
        constructor: Some("decide".to_string()),
        spine: Vec::new(),
        nodes: vec![Term::Free; arity],
    };
    let mut shape = Vec::new();
    let mut scalars = Scalars::default();
    if scalars.flatten(k, &mut clause, body, &mut shape).is_none() {
        return;
    }
    for (i, sort) in sorts.into_iter().enumerate() {
        if sort == INT {
            scalars.integers.insert(i);
            continue;
        }
        clause.body.push(clause.nodes.len());
        clause
            .nodes
            .push(Term::Call(builtin::NATURAL.to_string(), vec![i]));
    }
    let natural = scalars.integers.is_empty();
    for i in scalars.integers {
        clause.body.push(clause.nodes.len());
        clause
            .nodes
            .push(Term::Call("$integer".to_string(), vec![i]));
    }
    // Only the unchanged comparison tree can be a permutation candidate.
    if natural
        && clause.body[..clause.body.len() - arity].iter().all(|&i| {
            matches!(
                &clause.nodes[i], Term::Call(op,_) if op=="lt" || op=="ne"
            )
        })
    {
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
            "lt" if y < n && literal(c, x, 0) => 2 * y,
            "lt" if x < n && literal(c, y, n + 1) => 2 * x + 1,
            "ne" if x < n && y < n && x != y => {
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

// Target semantics in canonical slot order. Preserve orientation of ne,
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
        atoms.push(format!("lt 0 {}", x));
        atoms.push(format!("lt {} {}", x, n + 1));
    }
    for a in 0..n {
        for b in a + 1..n {
            let Term::Call(_, xs) = &c.nodes[c.body[order[atoms.len()]]] else {
                unreachable!()
            };
            let (i, j) = if xs[0] == a { (a, b) } else { (b, a) };
            atoms.push(format!("ne {} {}", names[i], names[j]));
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
    format!("%check ({} => <h => {}, h => {}>) :\n  pi (0 {} : nat).\n    ({} -o {}) &\n    ({} -o {}).\n",args,fwd,rev,args,src,target,target,src)
}

// A user constructor anywhere in the reachable proof rules can change
// the relation. Follow checked premises, not the ordering or spelling
// of the library's auxiliary constructors. Decisions are primitive.
fn exclusive(program: &Program, k: &Kernel, op: Aggregate) -> bool {
    let mut todo = vec![op.signature().0];
    let mut seen = BTreeSet::new();
    while let Some(name) = todo.pop() {
        if !seen.insert(name) {
            continue;
        }
        let Some(id) = k.constraint(name) else {
            return false;
        };
        if k.lookup(name) != Ok(id)
            || program.blocked(name)
            || program.clauses.iter().any(|c| {
                program
                    .predicate(&c.name, c.head.len())
                    .is_some_and(|view| view.family == name)
            })
        {
            return false;
        }
        let mut found = false;
        for (index, clause) in program
            .clauses
            .iter()
            .enumerate()
            .filter(|(_, c)| c.name == name)
        {
            if !program.constraint_clauses.contains(&index) {
                return false;
            }
            found = true;
            for &arg in &clause.spine {
                if let Argument::Premise(i) = arg {
                    let Term::Call(callee, _) = &clause.nodes[i] else {
                        return false;
                    };
                    todo.push(callee);
                }
            }
        }
        if !found {
            return false;
        }
    }
    true
}

pub fn specialize(program: &mut Program, k: &mut Kernel, show: bool) -> Result<(), String> {
    // Diagnostic runs can request a plan for a signature with no
    // queries, before resolve_views has had a reason to run.
    if program.queries.is_empty() && !program.candidates.is_empty() {
        program.resolve_decisions(k)?;
    }
    program.aggregates = [
        Aggregate::AllDifferent,
        Aggregate::AtMost,
        Aggregate::Permutation,
    ]
    .into_iter()
    .filter(|&op| exclusive(program, k, op))
    .collect();
    for candidate in &program.candidates {
        let c = &program.clauses[candidate.clause];
        let n = c.head.len();
        // Keep expanded evaluation for overloads, extra rules or a large
        // equivalence term. Matching must be optional for program validity.
        if n > 16
            || program.shared_decision(&c.name)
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
        if let Err(e) = crate::lf_parse::check_law(k, &text, &program.scope) {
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

// Lower arithmetic to a set of local equations in first-use order.
// This pass works on one clause or query at a time. An expression key uses
// operand IDs, so two syntactically identical anonymous variables stay fresh.
use crate::frontend::{builtin, Id, Term};
use crate::number::{one, zero, Pool, Word};
use std::collections::HashMap;

// Keep the resolved LF operation in the graph (including its signed sort)
// and share only the integer evaluator. A partial application stays data.
pub fn signed_arithmetic(name: &str, arity: usize) -> Option<&'static str> {
    match name {
        "int_add" if arity == 2 => Some("+"),
        "int_mul" if arity == 2 => Some("*"),
        "sub" if arity == 2 => Some("-"),
        _ => None,
    }
}

pub fn arithmetic(name: &str, arity: usize) -> Option<&str> {
    match name {
        builtin::REIFY if arity == 1 => Some(name),
        "+" | "-" | "*" | "/" | "%" | "**" | "=" if arity == 2 => Some(name),
        _ => signed_arithmetic(name, arity),
    }
}

// Static resolution knows the signed literals, casts and declarations.
// Replay also has an assignment for each arithmetic variable.
pub(crate) fn signed_result(name: &str, arity: usize, signed_operand: bool) -> bool {
    signed_arithmetic(name, arity).is_some()
        || (signed_operand && arithmetic(name, arity).is_some())
}

// Exact integer semantics shared by discovery and source-driven replay.
pub fn eval(p: &mut Pool, name: &str, mut a: Word, b: Word) -> Option<Word> {
    match name {
        "+" => p.add(&mut a, b),
        "-" => p.sub(&mut a, b),
        "*" => p.mul(&mut a, b),
        "/" => a = p.divide(a, b)?.0,
        "%" => a = p.divide(a, b)?.1,
        "=" => {
            p.sub(&mut a, b);
            let t = a;
            p.mul(&mut a, t);
        }
        "**" => {
            let mut n = b.index_value()?;
            if n > 1_000_000 {
                return None;
            }
            let mut v = one();
            while n > 0 {
                if n & 1 == 1 {
                    p.mul(&mut v, a);
                }
                n >>= 1;
                if n > 0 {
                    let t = a;
                    p.mul(&mut a, t);
                }
            }
            a = v;
        }
        _ => return None,
    }
    Some(a)
}

// The parser emits operands before their users, except a callback can be
// named later. Allocate all source variables first to handle that case.
// A top-level equality is a unification goal. A nested equality is numeric.
pub fn normalize(nodes: &mut Vec<Term>, head: &mut [Id], goals: &mut Vec<Id>) -> Vec<Id> {
    let source = std::mem::take(nodes);
    let mut ids = vec![0; source.len()];
    let mut is_goal = vec![false; source.len()];
    for &g in goals.iter() {
        is_goal[g] = true;
    }
    goals.clear();
    for (old, node) in source.iter().enumerate() {
        if matches!(node, Term::Free) {
            ids[old] = nodes.len();
            nodes.push(Term::Free);
        }
    }
    let mut constants = HashMap::<(Word, bool), Id>::new();
    let mut values = HashMap::<(String, Vec<Id>), Id>::new();
    for (old, node) in source.into_iter().enumerate() {
        let value = match node {
            Term::Free => continue,
            Term::Num(n) | Term::Integer(n) => {
                let key = (n, matches!(node, Term::Integer(_)));
                if let Some(&i) = constants.get(&key) {
                    ids[old] = i;
                    continue;
                }
                constants.insert(key, nodes.len());
                node
            }
            Term::Nil(t) => Term::Nil(t.map(|i| ids[i])),
            Term::Scalar(id, args) => Term::Scalar(id, args.iter().map(|&i| ids[i]).collect()),
            Term::Atom(..) | Term::Forced(_) => node,
            Term::Dictionary(d) => Term::Dictionary(d.map(|i| ids[i])),
            Term::Pending => Term::Pending,
            Term::Cons(t, a, b) => Term::Cons(t.map(|i| ids[i]), ids[a], ids[b]),
            Term::Apply(f, args) => Term::Apply(ids[f], args.iter().map(|i| ids[*i]).collect()),
            Term::Call(name, args) => {
                let args: Vec<_> = args.iter().map(|i| ids[*i]).collect();
                if !is_goal[old] && arithmetic(&name, args.len()).is_some() {
                    let key = (name, args);
                    if let Some(&i) = values.get(&key) {
                        ids[old] = i;
                    } else {
                        let temp = nodes.len();
                        ids[old] = temp;
                        nodes.push(Term::Free);
                        let expr = nodes.len();
                        nodes.push(Term::Call(key.0.clone(), key.1.clone()));
                        goals.push(nodes.len());
                        nodes.push(Term::Define(temp, expr));
                        values.insert(key, temp);
                    }
                    continue;
                }
                Term::Call(name, args)
            }
            Term::Link(_) | Term::Define(..) | Term::Calculate(..) => unreachable!(),
        };
        ids[old] = nodes.len();
        if is_goal[old] {
            goals.push(nodes.len());
        }
        nodes.push(value);
    }
    for id in head {
        *id = ids[*id];
    }
    ids
}

// Print the compiled template, never a runtime heap or a witness. IDs are
// local and the same spelling can have different IDs in two clauses.
pub(crate) fn term(nodes: &[Term], id: Id, pool: &Pool) -> String {
    // The canonical query graph records all coordinates. Diagnostic
    // output omits the arguments that have no source-level spelling.
    display(nodes, id, pool, true)
}

fn display(nodes: &[Term], id: Id, pool: &Pool, graph: bool) -> String {
    let child = |x| display(nodes, x, pool, graph);
    let call = |name: &str, args: &[Id]| {
        let mut s = format!("({}", name);
        for &a in args {
            if !graph && matches!(nodes[a], Term::Dictionary(_)) {
                continue;
            }
            s.push(' ');
            s.push_str(&child(a));
        }
        s.push(')');
        s
    };
    match &nodes[id] {
        Term::Free => format!("%{}", id),
        Term::Integer(n) if *n == zero() => "-0".to_owned(),
        Term::Num(n) | Term::Integer(n) => pool.show(*n),
        Term::Scalar(..) => "<scalar>".into(),
        Term::Atom(_, name) => call(name, &[]),
        Term::Pending => "<unresolved>".into(),
        Term::Dictionary(_) => "<dictionary>".into(),
        Term::Forced(_) => "<domain>".into(),
        Term::Nil(_) => "[]".to_string(),
        Term::Cons(_, a, b) => format!("[{} | {}]", child(*a), child(*b)),
        Term::Define(x, rhs) | Term::Calculate(x, rhs) => {
            format!("%{} := {}", x, child(*rhs))
        }
        Term::Call(f, args) => call(builtin::spelling(f), args),
        Term::Apply(f, args) => call(&format!("%{}", f), args),
        Term::Link(i) => child(*i),
    }
}

pub fn dump(program: &crate::frontend::Program, pool: &Pool) {
    for c in &program.clauses {
        let args: Vec<_> = c
            .head
            .iter()
            .filter(|&&a| !matches!(c.nodes[a], Term::Dictionary(_)))
            .map(|&a| display(&c.nodes, a, pool, false))
            .collect();
        println!("{} {}", builtin::spelling(&c.name), args.join(" "));
        if program.fused(&c.name, c.head.len()) {
            println!("  (permutation {})", args.join(" "));
            continue;
        }
        for &g in &c.body {
            println!("  {}", display(&c.nodes, g, pool, false));
        }
    }
    for q in &program.queries {
        println!("{}", if q.all { "%query all" } else { "%query" });
        for &g in &q.setup {
            println!("  {}", display(&q.nodes, g, pool, false));
        }
        println!("  {}", display(q.pattern(), q.root, pool, false));
    }
}

//! A sufficient first witness for a stalled natural-number component.
//! Lower endpoints flow along comparisons and forward computations.
//! Failure to construct a row says nothing about satisfiability.
use super::{
    completion::Scan, one, zero, Domain, Equation, Goal, Id, Op, Pool, Query, Sort, State, Term,
    Word,
};
use crate::number::Digits;
use crate::scalar::Relation;
use std::collections::BTreeMap;

enum Lower {
    Order(Id, bool),
    Formula(Op, Id, Id),
}

#[derive(Default)]
struct Wire {
    domain: Domain,
    incoming: Vec<Lower>,
    pending: usize,
    users: Vec<Id>,
}

fn width(pool: &Pool, w: Word) -> usize {
    match pool.digits(w) {
        Digits::Inline(_) => 1,
        Digits::Pooled(xs) => xs.len().div_ceil(8),
    }
}

pub(super) fn propose(
    s: &State,
    q: &Query,
    pool: &mut Pool,
    left: &mut usize,
) -> Option<Vec<(Id, Word)>> {
    let mut scan = Scan::new(s, left);
    let mut graph = BTreeMap::<Id, Wire>::new();
    let mut ordered = false;
    for &job in &s.delayed {
        scan.pay(1)?;
        let Goal::Run(id) = job else { return None };
        let id = scan.root(id)?;
        let (out, bound) = match &s.heap[id] {
            Term::Define(z, call) => {
                let eq = Equation::from_anf(&s.heap, *z, *call)?;
                if eq.sort != Sort::Nat || eq.op == Op::Sub {
                    return None;
                }
                let [x, y, z] = eq.ports;
                (
                    scan.root(z)?,
                    Lower::Formula(eq.op, scan.root(x)?, scan.root(y)?),
                )
            }
            Term::Call(name, _) if id == q.root && name == "$values" => continue,
            Term::Call(name, args) => match Relation::guard(name, args)? {
                Relation::Domain(Sort::Nat, _) => continue,
                Relation::Different(Sort::Nat, [a, b]) => {
                    let (a, b) = (scan.root(a)?, scan.root(b)?);
                    let (id, pin) = match (&s.heap[a], &s.heap[b]) {
                        (Term::Free, Term::Num(n)) => (a, *n),
                        (Term::Num(n), Term::Free) => (b, *n),
                        _ => return None,
                    };
                    graph.entry(id).or_default().domain.exclude(&[pin]);
                    continue;
                }
                r @ (Relation::Less(Sort::Nat, [a, b]) | Relation::AtMost([a, b])) => {
                    ordered = true;
                    (
                        scan.root(b)?,
                        Lower::Order(scan.root(a)?, matches!(r, Relation::Less(..))),
                    )
                }
                _ => return None,
            },
            _ => return None,
        };
        let inputs = match bound {
            Lower::Order(a, _) => [Some(a), None],
            Lower::Formula(_, a, b) => [Some(a), Some(b)],
        };
        // Count both occurrences of a repeated operand. Each is
        // released by exactly one matching entry in the users list.
        for input in inputs.into_iter().flatten() {
            graph.entry(input).or_default().users.push(out);
            graph.entry(out).or_default().pending += 1;
        }
        graph.get_mut(&out)?.incoming.push(bound);
    }
    if !ordered || !super::within_limits(s.heap.len() + graph.len(), 0) {
        return None;
    }
    scan.pay(graph.len() + s.delayed.len())?;
    scan.closed(q, graph.keys().copied().collect())?;
    let mut ready = Vec::new();
    for (&id, w) in &mut graph {
        match s.heap[id] {
            Term::Free => w.domain.lower(pool, zero()),
            Term::Num(n) if !pool.negative(n) => w.domain = Domain::point(n),
            _ => return None,
        }
        if w.pending == 0 {
            ready.push(id);
        }
    }
    let mut proposal = Vec::new();
    let mut remaining = graph.len();
    while let Some(id) = ready.pop() {
        remaining -= 1;
        let mut domain = std::mem::take(&mut graph.get_mut(&id)?.domain);
        let mut computed = false;
        for bound in &graph[&id].incoming {
            let value = |i| graph[&i].domain.limits().0;
            match *bound {
                Lower::Order(a, strict) => {
                    let a = value(a)?;
                    scan.pay(width(pool, a) + 1)?;
                    domain.compare(pool, if strict { "<" } else { "<=" }, true, a);
                }
                Lower::Formula(op, a, b) => {
                    let (x, y) = (value(a)?, value(b)?);
                    let (m, n) = (width(pool, x), width(pool, y));
                    scan.pay(if op == Op::Mul {
                        m.checked_mul(n)?
                    } else {
                        m.max(n)
                    })?;
                    let value = op.eval(pool, x, y);
                    domain.lower(pool, value);
                    computed = true;
                }
            }
        }
        if domain.empty(pool) {
            return None;
        }
        if !computed && s.free(id) {
            // Move only input wires. Computed outputs must be obtained
            // from their defining goals on replay, even when a test asks
            // for a larger value than the computation currently supplies.
            let (lo, hi, excluded) = domain.extent();
            let mut candidate = lo?;
            if excluded != 0 {
                loop {
                    scan.pay(excluded + width(pool, candidate) + 1)?;
                    if domain.allows(pool, candidate) {
                        break;
                    }
                    if hi.is_some_and(|end| !pool.less(candidate, end)) {
                        return None;
                    }
                    pool.add(&mut candidate, one());
                }
                domain.lower(pool, candidate);
            }
            proposal.push((id, candidate));
        }
        let wire = graph.get_mut(&id)?;
        wire.domain = domain;
        for user in std::mem::take(&mut wire.users) {
            let cell = graph.get_mut(&user)?;
            cell.pending -= 1;
            if cell.pending == 0 {
                ready.push(user);
            }
        }
    }
    (remaining == 0 && !proposal.is_empty()).then_some(proposal)
}

#[cfg(test)]
mod tests {
    use super::super::{assignments, builtin, first_assignment};
    use super::*;

    #[test]
    fn speculative_words_do_not_escape_their_pool() {
        let mut p = Pool::new();
        let lower = p.integer(&"9".repeat(100));
        let nodes = vec![
            Term::Free,
            Term::Free,
            Term::Free,
            Term::Num(lower),
            Term::Call("*".into(), vec![0, 0]),
            Term::Define(2, 4),
            Term::Call("<".into(), vec![2, 1]),
            Term::Call("<".into(), vec![3, 0]),
            Term::Call(builtin::NATURAL.into(), vec![0]),
            Term::Call(builtin::NATURAL.into(), vec![1]),
            Term::Call("$values".into(), vec![0, 1]),
        ];
        let q = Query::new(nodes, (5..10).collect(), 10, false);
        let err = assignments(&q, &mut p, &mut 10000, |_, _, _| {
            panic!("unbounded traversal")
        })
        .unwrap_err();
        assert_eq!(err, "unresolved scalar assignment");
        let mark = p.mark();
        for accept in [false, true, false] {
            let mut called = 0;
            let result = first_assignment(&q, &mut p, &mut 10000, |p, row| {
                called += 1;
                assert_eq!(p.show(row[0].1), format!("1{}", "0".repeat(100)));
                assert_eq!(p.show(row[1].1), format!("1{}1", "0".repeat(199)));
                accept
            });
            assert_eq!(called, 1);
            assert_eq!(result.is_ok(), accept);
            assert_eq!(p.mark(), mark);
            assert_eq!(p.show(lower), "9".repeat(100));
        }
        assert_eq!(
            first_assignment(&q, &mut p, &mut 0, |_, _| unreachable!()).unwrap_err(),
            "assignment budget exhausted"
        );
        assert_eq!(p.mark(), mark);
    }
}

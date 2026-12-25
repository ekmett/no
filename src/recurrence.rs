// Recognize the exact pair of base facts and a guarded order-two additive
// recurrence. All locals must be fresh and every goal must be accounted for.
// Calls outside this fragment use ordinary clause resolution.
use crate::frontend::{builtin, Clause, Id, Program, Term};
use crate::number::{one, zero, Pool, Word};

fn literal(c: &Clause, id: Id) -> Option<Word> {
    if let Term::Num(v) | Term::Integer(v) = c.nodes[id] {
        Some(v)
    } else {
        None
    }
}
fn fresh(c: &Clause, i: Id, bound: &mut Vec<Id>) -> bool {
    if !matches!(c.nodes[i], Term::Free) || bound.contains(&i) {
        return false;
    }
    bound.push(i);
    true
}

// Consume only definitions actually used by this recurrence. An extra
// equation must still prevent acceleration, even if its output is unused.
fn take_definition(aliases: &mut Vec<(Id, Id)>, mut id: Id) -> Id {
    while let Some(i) = aliases.iter().position(|&(a, _)| a == id) {
        id = aliases.remove(i).1;
    }
    id
}

struct Recurrence {
    start: usize,
    seed: [Word; 2],
    modulus: Option<Word>,
    line: usize,
}
fn recognize(program: &Program, name: &str) -> Option<Recurrence> {
    let cs: Vec<_> = program
        .clauses
        .iter()
        .filter(|c| c.name == name && c.head.len() == 2)
        .collect();
    if cs.len() != 3 || !cs[0].body.is_empty() || !cs[1].body.is_empty() {
        return None;
    }
    let start = literal(cs[0], cs[0].head[0])?.index_value()?;
    let second = literal(cs[1], cs[1].head[0])?.index_value()?;
    if start.checked_add(1) != Some(second) {
        return None;
    }
    let seed = [
        literal(cs[0], cs[0].head[1])?,
        literal(cs[1], cs[1].head[1])?,
    ];
    let c = cs[2];
    let x = c.head[0];
    let y = c.head[1];
    let mut bound = Vec::new();
    if !fresh(c, x, &mut bound) || !fresh(c, y, &mut bound) || c.body.len() < 4 {
        return None;
    }
    let Term::Call(guard, g) = &c.nodes[c.body[0]] else {
        return None;
    };
    if guard != ">" || g.len() != 2 || g[0] != x || literal(c, g[1])?.index_value() != Some(second)
    {
        return None;
    }
    let mut prev = [None, None];
    let mut aliases = Vec::new();
    for &id in &c.body[1..c.body.len() - 1] {
        if let Term::Define(v, expr) = c.nodes[id] {
            if !fresh(c, v, &mut bound) {
                return None;
            }
            aliases.push((v, expr));
            continue;
        }
        let Term::Call(op, args) = &c.nodes[id] else {
            return None;
        };
        if args.len() != 2 {
            return None;
        }
        if op == "=" {
            if !fresh(c, args[0], &mut bound) {
                return None;
            }
            aliases.push((args[0], args[1]));
            continue;
        }
        if op != name || !fresh(c, args[1], &mut bound) {
            return None;
        }
        let idx = take_definition(&mut aliases, args[0]);
        let Term::Call(minus, sub) = &c.nodes[idx] else {
            return None;
        };
        if minus != "-" || sub.len() != 2 || sub[0] != x {
            return None;
        }
        let n = literal(c, sub[1])?.index_value()?;
        if !(1..=2).contains(&n) || prev[n - 1].is_some() {
            return None;
        }
        prev[n - 1] = Some(args[1]);
    }
    let Term::Call(op, a) = &c.nodes[*c.body.last()?] else {
        return None;
    };
    let (rhs, modulus) = match op.as_str() {
        "=" if a.len() == 2 && a[0] == y => (a[1], None),
        builtin::MOD if a.len() == 3 && a[2] == y => {
            let m = literal(c, a[1])?;
            if m.same(zero()) {
                return None;
            }
            (a[0], Some(m))
        }
        _ => return None,
    };
    let rhs = take_definition(&mut aliases, rhs);
    if !aliases.is_empty() {
        return None;
    }
    let Term::Call(plus, add) = &c.nodes[rhs] else {
        return None;
    };
    let u = prev[0]?;
    let v = prev[1]?;
    if plus != "+"
        || add.len() != 2
        || !((add[0] == u && add[1] == v) || (add[0] == v && add[1] == u))
    {
        return None;
    }
    Some(Recurrence {
        start,
        seed,
        modulus,
        line: c.line,
    })
}
fn dot(p: &mut Pool, mut a: Word, b: Word, mut c: Word, d: Word, m: Option<Word>) -> Word {
    p.mul(&mut a, b);
    p.mul(&mut c, d);
    p.add(&mut a, c);
    if let Some(q) = m {
        p.divide(a, q).unwrap().1
    } else {
        a
    }
}
fn product(p: &mut Pool, l: [Word; 4], r: [Word; 4], m: Option<Word>) -> [Word; 4] {
    let mut out = [zero(); 4];
    for i in 0..2 {
        for j in 0..2 {
            out[2 * i + j] = dot(p, l[2 * i], r[j], l[2 * i + 1], r[2 + j], m);
        }
    }
    out
}
pub fn accelerated(
    program: &Program,
    name: &str,
    index: usize,
    p: &mut Pool,
) -> Option<(Word, usize)> {
    let rec = recognize(program, name)?;
    let mut n = index.checked_sub(rec.start)?;
    if n < 2 || (rec.modulus.is_none() && n > 1_000_000) {
        return None;
    }
    let mut power = [zero(), one(), one(), one()];
    let mut result = [one(), zero(), zero(), one()];
    while n > 0 {
        if n & 1 == 1 {
            result = product(p, result, power, rec.modulus);
        }
        n >>= 1;
        if n > 0 {
            power = product(p, power, power, rec.modulus);
        }
    }
    Some((
        dot(
            p,
            result[0],
            rec.seed[0],
            result[1],
            rec.seed[1],
            rec.modulus,
        ),
        rec.line,
    ))
}

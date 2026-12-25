//! Single affine class of signed scalar witnesses. The existing forest
//! gives necessary bounds and exact changes of coordinates. Replay of
//! the original goals checks sufficiency before we draw a public rank.
use super::*;
use std::collections::BTreeSet;

pub(super) struct Line {
    views: Vec<(Id, affine::View)>,
    runs: RankedRuns,
    reverse: bool,
    probes: BTreeSet<usize>,
}

// Replay depends on signs, plus one LF tick per %inputs digit.
// All other numerals cost the same within each sign. On an affine
// view a fixed sign and digit count describe an interval, even when
// the legal ranks skip excluded values. Split only across profile
// changes and probe the first rank of each new profile.
fn profile_probes(
    runs: &RankedRuns,
    v: affine::View,
    input: bool,
    p: &mut Pool,
    probes: &mut BTreeSet<usize>,
    left: &mut usize,
) -> Option<()> {
    let mut profile = |i| {
        *left = left.checked_sub(1)?;
        let mark = p.mark();
        let root = runs.select(p, i);
        let n = v.eval(p, root);
        let negative = p.negative(n);
        let width = if input {
            p.show(n).len() - usize::from(negative)
        } else {
            0
        };
        p.rewind(mark);
        Some((negative, width))
    };
    let last = runs.len() - 1;
    let (first, end) = (profile(0)?, profile(last)?);
    if first == end {
        return Some(());
    }
    let mut todo = vec![(0, first, last, end)];
    while let Some((lo, a, hi, b)) = todo.pop() {
        if hi == lo + 1 {
            probes.insert(hi);
            continue;
        }
        let mid = lo + (hi - lo) / 2;
        let c = profile(mid)?;
        if a != c {
            todo.push((lo, a, mid, c));
        }
        if c != b {
            todo.push((mid, c, hi, b));
        }
    }
    Some(())
}

impl Line {
    pub(super) fn build(
        s: &State,
        program: &Program,
        p: &mut Pool,
        projection: &affine::Projection,
        args: &[Id],
        query: &Query,
        mut left: usize,
    ) -> Option<Self> {
        left = left
            .checked_sub(args.len())?
            .checked_sub(query.inputs().len())?;
        let all = query.all;
        let inputs: BTreeSet<_> = query.inputs().iter().map(|&i| s.get(i)).collect();
        let public = Coordinates::collect(&s.heap, args.iter().map(|&i| s.get(i)))?;
        // The first varying position determines the order of every
        // distinct key. The forest representative may run backwards.
        let (root, first, domain) = projection.coordinate(p, *public.slots.first()?);
        let runs = domain?.ranked_window(p)?;
        let last = runs.len().checked_sub(1)?;
        let mut probes = BTreeSet::new();
        if !all {
            probes.extend([0, last]);
        }
        let mut views = Vec::new();

        // Include all unbound cells, even a private proof argument or
        // a temporary used only by an intermediate computation.
        for (id, t) in s.heap.iter().enumerate() {
            if !matches!(t, Term::Free) {
                continue;
            }
            left = left.checked_sub(1)?;
            let (r, v, _) = projection.coordinate(p, id);
            if r != root {
                return None;
            }
            views.push((id, v));
            if all {
                continue;
            }
            profile_probes(&runs, v, inputs.contains(&id), p, &mut probes, &mut left)?;
        }

        // Each equality and inequality has an affine residual. If it
        // holds at both surviving endpoints it holds between them. A
        // disequality also needs its forbidden point absent from the runs.
        let mut definitions = 0;
        for &goal in &s.goals {
            left = left.checked_sub(1)?;
            let Goal::Run(i) = goal else { return None };
            let (op, xs) = match &s.heap[s.get(i)] {
                Term::Define(out, expr) => {
                    let eq = Equation::from_anf(&s.heap, *out, *expr)?;
                    if !matches!(eq.op, Op::Add | Op::Sub) {
                        return None;
                    }
                    definitions += 1;
                    continue;
                }
                Term::Call(f, xs) if !program.fused(f, xs.len()) => (scalar_op(f), xs.as_slice()),
                _ => return None,
            };
            match (op, xs) {
                (builtin::NATURAL | "$integer", [_]) | (builtin::BETWEEN, [_, _, _]) => (),
                ("=", [_, _]) => left = left.checked_sub(1)?,
                ("<" | "<=" | "!=", [a, b]) => {
                    let (x, y) = if s.free(*a) { (*a, *b) } else { (*b, *a) };
                    let Term::Num(value) = s.heap[s.get(y)] else {
                        return None;
                    };
                    if op == "!=" && s.free(x) {
                        let (_, v, _) = projection.coordinate(p, s.get(x));
                        let excluded = v.inverse(p).eval(p, value);
                        if runs.rank(p, excluded).is_some() {
                            return None;
                        }
                    }
                }
                _ => return None,
            }
        }
        let growth = views.len().checked_add(definitions)?;
        if definitions == 0 || !within_limits(s.heap.len().checked_add(growth)?, views.len()) {
            return None;
        }
        // A complete permutation rechecks every row. A first-only
        // request saves work only when its probes cost less.
        let checks = if all {
            runs.len()
        } else {
            let n = probes.len().checked_add(1)?;
            if n >= runs.len() {
                return None;
            }
            n
        };
        let work = views
            .len()
            .checked_add(s.goals.len())?
            .checked_add(query.inputs().len())?
            .checked_add(1)?;
        left.checked_sub(work.checked_mul(checks)?)?;
        Some(Self {
            views,
            runs,
            reverse: first.reflected,
            probes,
        })
    }

    pub(super) fn size(&self) -> usize {
        self.runs.len()
    }

    // The same reflection maps a public rank back to its root
    // and a root probe forward to the corresponding public rank.
    fn orient(&self, i: usize) -> usize {
        if self.reverse {
            self.size() - 1 - i
        } else {
            i
        }
    }

    pub(super) fn probes(&self) -> impl Iterator<Item = usize> + '_ {
        self.probes.iter().map(|&i| self.orient(i))
    }

    pub(super) fn bind(&self, row: &mut State, p: &mut Pool, index: usize) {
        let x = self.runs.select(p, self.orient(index));
        for &(id, v) in &self.views {
            row.heap[id] = Term::Num(v.eval(p, x));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{discovery, lf::Node, lf_parse};

    // A refused probe must leave the whole rank draw untouched. Use the
    // real isolated LF check, with an optional failure at a public value.
    fn select(text: &str, rank: usize, reject: Option<i64>) -> Option<(usize, Vec<i64>)> {
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut k, false).unwrap();
        let prog = parser.into_program().0;
        let q = &prog.queries[0];
        let mut p = k.pool().clone();
        let Census::Ranked(line) = census_plan(&prog, q, &mut p, false, Some((&k, 1_000_000)))
        else {
            return None;
        };
        let Shape::Line(_) = line.shape else {
            return None;
        };
        let mut count = None;
        let result = line.first(
            &prog,
            q,
            &mut p,
            |n| {
                assert!(rank < n);
                count = Some(n);
                rank
            },
            |_, claim, _| {
                let mut fields = Vec::new();
                lf_parse::read_answer(&mut k, q, claim, |k, g| {
                    k.visit_arguments(g, |pool, v| {
                        let (Node::Integer(x) | Node::Num(x)) = v else {
                            panic!("expected scalar")
                        };
                        fields.push(pool.show(x).parse::<i64>().unwrap());
                        Ok(())
                    })
                })?;
                fields.reverse();
                if fields.first().copied() == reject {
                    return Err("forced probe failure".to_string());
                }
                Ok(fields)
            },
        );
        if reject.is_some() {
            assert_eq!(count, None);
            assert_eq!(result, Err("forced probe failure".into()));
            return None;
        }
        let selected = result.unwrap();
        assert_eq!(selected.is_some(), count.is_some());
        count.zip(selected)
    }

    #[test]
    fn original_affine_ranks() {
        // The omitted implicit is the leading public coordinate. Both
        // orientations and exclusions must survive a nested addition.
        let source = "p : {0 i : int} -> int -> int -> type.
            c : pi (0 x y h : int). lt -7 x -> lt x 8 ->
            not (ne (int_add (int_add x 1) y) 3) -> ne x 0 -> ne y 1 ->
            not (ne (sub h y) 3) -> p {y} x y. %query p _ _.";
        for (rank, y) in (-5..=8).filter(|&y| y != 1 && y != 2).enumerate() {
            assert_eq!(select(source, rank, None), Some((12, vec![y, 2 - y, y])));
        }
        // All public signs are positive. Two hidden fields change signs
        // in opposite directions and zero alone has both widenings.
        let hidden = "p : int -> type. c : pi (0 x y z : int).
            lt 1 x -> lt x 20 -> not (ne (sub x y) 10) ->
            not (ne (int_add y z) 0) -> p x. %query p _.";
        assert_eq!(select(hidden, 0, None), Some((18, vec![2])));
        assert_eq!(select(hidden, 0, Some(10)), None);
        let hole = hidden.replace("-> p x.", "-> ne y 0 -> p x.");
        assert_eq!(select(&hole, 8, None), Some((17, vec![11])));
    }

    #[test]
    fn computed_affine_ranks() {
        // Only a=b=101 incurs six %inputs digits. Missing this interior
        // replay would allow an underfunded draw at either orientation.
        for fields in ["(int_add X 1) (int_add Y 1)", "(sub 1 X) (sub 1 Y)"] {
            let source = format!(
                "p : int -> int -> type = a b => lt -99 a & lt a 253 &
                not (ne (int_add a b) 202) & ne a 99. %query p {fields}."
            );
            assert_eq!(select(&source, 0, None), Some((350, vec![-98, 300])));
            assert_eq!(select(&source, 0, Some(101)), None);
        }
        // One computed output can occur at two different sorts.
        // Direct variables continue to require a single LF domain.
        let mixed = "p : nat -> int -> type = a b => lt a 32 & lt b 32. %query p ";
        assert_eq!(
            select(&format!("{mixed}(X+1) (add X 1)."), 9, None),
            Some((31, vec![10, 10]))
        );
        assert_eq!(select(&format!("{mixed}X X."), 0, None), None);
        for expression in ["(int_mul X X)", "(int_add X Y)", "(sub X X)"] {
            let source =
                format!("p : int -> type = a => lt -99 a & lt a 253. %query p {expression}.");
            assert_eq!(select(&source, 0, None), None);
        }
    }

    #[test]
    fn incomplete_affine_coverage() {
        let relation = "p : int -> int -> type = x y =>
            lt -16 x & lt x 16 & not (ne (int_add x y) 0)";
        for guard in [
            "not (ne (int_add x x) y)", // only the interior zero is legal
            "ne x y",                   // the interior zero is forbidden
            "lt (int_add 1 (int_mul x x)) 20",
            "not (lt x 0 & lt y 0)",
        ] {
            let source = format!("{relation} & {guard}. %query p _ _.");
            assert_eq!(select(&source, 0, None), None);
        }
        let hidden = "p : int -> type. c : pi (0 x y h : int).
            lt -5 x -> lt x 5 -> not (ne (int_add x y) 8) -> p x. %query p _.";
        assert_eq!(select(hidden, 0, None), None);
        let other = hidden.replace("-> p x.", "-> lt -2 h -> lt h 2 -> p x.");
        assert_eq!(select(&other, 0, None), None);
        let opaque = "q : int -> type. p : int -> type.
            c : pi (0 x y : int). lt -15 x -> lt x 15 ->
            not (ne (int_add x y) 8) -> q x -> p x. %query p _.";
        assert_eq!(select(opaque, 0, None), None);
    }
}

//! Products of independent affine classes of signed witnesses.
//! Each varying coordinate belongs to exactly one public digit.
//! The affine forest only supplies views. The actual goal ports
//! determine whether different classes can be replayed independently.
use super::*;
use std::collections::BTreeSet;

// Replay depends on signs, plus one LF tick per %inputs digit.
// All other numerals cost the same within each sign. On an affine
// view a fixed sign and digit count describe an interval, even when
// the legal ranks skip excluded values. Split only across profile
// changes and probe the first rank of each new profile.
pub(super) fn profile_probes(
    runs: &RankedRuns,
    v: Mapping,
    input: bool,
    p: &mut Pool,
    probes: &mut BTreeSet<usize>,
    left: &mut usize,
) -> Option<()> {
    let pivot = match v {
        Mapping::Affine(_) => 0,
        Mapping::Polynomial(f) => f.turn(runs, p, left)?,
    };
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
    // Each half is monotone. Start a new observation after a turn,
    // including a jump across removed ranks straddling the vertex.
    let mut todo = Vec::new();
    for (lo, stop) in [(0, pivot), (pivot, runs.len())] {
        if lo == stop {
            continue;
        }
        let hi = stop - 1;
        probes.insert(lo);
        let (first, end) = (profile(lo)?, profile(hi)?);
        if first != end {
            todo.push((lo, first, hi, end));
        }
    }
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

// A fixed scalar telescope incurs a constant charge plus separate
// charges for each literal read and each input digit. Vary one axis
// at a time from rank zero. Combine the most expensive legal profiles
// in a final real replay, without taking a product of profile sets.
pub(super) fn check_profiles(
    axes: &[Vec<usize>],
    mut replay: impl FnMut(usize) -> Result<Option<usize>, String>,
) -> Result<bool, String> {
    let Some(base) = replay(0)? else {
        return Ok(false);
    };
    let mut peak = base;
    let mut winner = 0;
    let mut joined = false;
    for ranks in axes {
        let mut best = base;
        let mut digit = 0;
        for &rank in ranks {
            let Some(cost) = replay(rank)? else {
                return Ok(false);
            };
            if cost > best {
                best = cost;
                digit = rank;
            }
        }
        if digit != 0 {
            joined |= winner != 0;
            winner += digit;
            let Some(cost) = peak.checked_add(best - base) else {
                return Ok(false);
            };
            peak = cost;
        }
    }
    Ok(!joined || replay(winner)? == Some(peak))
}

impl Product {
    pub(super) fn affine(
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
        let public = Coordinates::collect(&s.heap, args.iter().map(|&i| s.get(i)))?;
        let mut positions = BTreeMap::new();
        let mut axes = Vec::new();
        let mut size = 1usize;
        // Every digit is oriented by its first public occurrence.
        // A later copy or reflection cannot break a tie on that digit.
        for id in public.slots {
            let (root, v, domain) = projection.coordinate(p, id);
            if positions.contains_key(&root) {
                continue;
            }
            let runs = domain?.ranked_window(p)?;
            size = size.checked_mul(runs.len())?;
            positions.insert(root, axes.len());
            axes.push(Axis {
                root,
                runs,
                reverse: v.reflected,
            });
        }
        // A completely excluded axis has no rank, even in a full
        // permutation. Let the census establish the empty answer.
        if axes.is_empty() || size == 0 {
            return None;
        }
        let inputs: BTreeSet<_> = query.inputs().iter().map(|&i| s.get(i)).collect();
        let mut profiles = Vec::new();
        if !query.all {
            for axis in &axes {
                profiles.push(BTreeSet::from([0, axis.runs.len() - 1]));
            }
        }
        let mut derived = Vec::new();
        // Include every intermediate and hidden variable. A root
        // without a public pivot stays with the ordinary solver.
        for (id, t) in s.heap.iter().enumerate() {
            if !matches!(t, Term::Free) {
                continue;
            }
            left = left.checked_sub(1)?;
            let (root, v, _) = projection.coordinate(p, id);
            let &axis = positions.get(&root)?;
            if id != root {
                derived.push((id, root, Mapping::Affine(v)));
            }
            if !query.all {
                profile_probes(
                    &axes[axis].runs,
                    Mapping::Affine(v),
                    inputs.contains(&id),
                    p,
                    &mut profiles[axis],
                    &mut left,
                )?;
            }
        }

        // Scalar fields and the LF telescope were checked before entry.
        // Require each active computation, guard and equality to have
        // a single owner after head matching, independently of bounds.
        let independent = |p: &mut Pool, xs: &[Id]| -> Option<()> {
            let mut owner = None;
            for &i in xs {
                let id = s.get(i);
                match s.heap[id] {
                    Term::Num(_) => (),
                    Term::Free => {
                        let root = projection.coordinate(p, id).0;
                        if *owner.get_or_insert(root) != root {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }
            Some(())
        };
        // Each residual is now univariate and affine. Equalities and
        // inequalities need both surviving endpoints. A disequality
        // must also exclude its forbidden point from the runs.
        let mut definitions = 0;
        for &goal in &s.goals {
            left = left.checked_sub(1)?;
            let Goal::Run(i) = goal else {
                return None;
            };
            let (op, xs) = match &s.heap[s.get(i)] {
                Term::Define(out, expr) => {
                    let eq = Equation::from_anf(&s.heap, *out, *expr)?;
                    if !matches!(eq.op, Op::Add | Op::Sub) {
                        return None;
                    }
                    independent(p, &eq.ports)?;
                    definitions += 1;
                    continue;
                }
                Term::Call(f, xs) if !program.fused(f, xs.len()) => (scalar_op(f), xs.as_slice()),
                _ => return None,
            };
            independent(p, xs)?;
            match (op, xs) {
                (builtin::NATURAL | "$integer", [_]) | (builtin::BETWEEN, [_, _, _]) => (),
                ("=", [_, _]) => left = left.checked_sub(1)?,
                ("<" | "<=" | "!=", [a, b]) => {
                    let (x, y) = if s.free(*a) { (*a, *b) } else { (*b, *a) };
                    let Term::Num(value) = s.heap[s.get(y)] else {
                        return None;
                    };
                    if op == "!=" && s.free(x) {
                        let (root, v, _) = projection.coordinate(p, s.get(x));
                        let excluded = v.inverse(p).eval(p, value);
                        if axes[*positions.get(&root)?]
                            .runs
                            .rank(p, excluded)
                            .is_some()
                        {
                            return None;
                        }
                    }
                }
                _ => return None,
            }
        }
        let cells = derived.len().checked_add(axes.len())?;
        let growth = cells.checked_add(definitions)?;
        if !within_limits(s.heap.len().checked_add(growth)?, cells) {
            return None;
        }
        let work = cells
            .checked_add(s.goals.len())?
            .checked_add(query.inputs().len())?
            .checked_add(1)?;
        Self::finish(axes, derived, profiles, size, work, left)
    }

    pub(super) fn finish(
        axes: Vec<Axis>,
        derived: Vec<(Id, Id, Mapping)>,
        profiles: Vec<BTreeSet<usize>>,
        size: usize,
        work: usize,
        left: usize,
    ) -> Option<Self> {
        let (envelope, checks) = if profiles.is_empty() {
            (Envelope::Full, size)
        } else {
            let mut stride = size;
            let mut probes = Vec::new();
            let mut checks = 2usize; // the reference and the selected rank
            let mut varying = 0;
            for (axis, set) in axes.iter().zip(profiles) {
                stride /= axis.runs.len();
                let ranks: Vec<_> = set
                    .into_iter()
                    .map(|i| axis.orient(i) * stride)
                    .filter(|&i| i != 0)
                    .collect();
                checks = checks.checked_add(ranks.len())?;
                if !ranks.is_empty() {
                    varying += 1;
                }
                probes.push(ranks);
            }
            checks = checks.checked_add(usize::from(varying > 1))?;
            if checks >= size {
                (Envelope::Full, size)
            } else {
                (Envelope::Profiles(probes), checks)
            }
        };
        left.checked_sub(work.checked_mul(checks)?)?;
        Some(Self {
            axes,
            derived,
            size,
            envelope,
        })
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
        if matches!(line.product.envelope, Envelope::Corner(_)) {
            return None;
        }
        let full = matches!(line.product.envelope, Envelope::Full);
        let mut seen = BTreeSet::new();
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
                let (_, cost) = lf_parse::measured_answer(&mut k, q, &claim, |k, g| {
                    k.visit_arguments(g, |pool, v| {
                        let (Node::Integer(x) | Node::Num(x)) = v else {
                            panic!("expected scalar")
                        };
                        fields.push(pool.show(x).parse::<i64>().unwrap());
                        Ok(())
                    })
                })?;
                fields.reverse();
                if full {
                    assert!(seen.insert(fields.clone()));
                }
                if fields.first().copied() == reject {
                    return Err("forced probe failure".to_string());
                }
                Ok((fields, cost))
            },
        );
        if reject.is_some() {
            assert_eq!(count, None);
            assert_eq!(result, Err("forced probe failure".into()));
            return None;
        }
        let selected = result.unwrap();
        if full && count.is_some() {
            assert_eq!(Some(seen.len()), count);
        }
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
    fn interleaved_axes() {
        // The first pivot is implicit. Each axis has a reflected
        // observation or input, with witnesses in a different order.
        let text = "p : {0 t : int} -> int -> int -> int -> type.
            c : pi (0 b d a c : int). lt -3 a -> lt a 4 -> lt -2 b -> lt b 4 ->
                not (ne (int_add a c) 7) -> not (ne (sub b d) 4) ->
                ne c 5 -> ne d -4 -> p {c} d a b.
            %query p (sub 2 X) (int_add U 3) (int_add V 1).";
        let mut rank = 0;
        for a in (-2..=3).rev().filter(|&a| a != 2) {
            for b in (-1..=3).filter(|&b| b != 0) {
                assert_eq!(
                    select(text, rank, None),
                    Some((20, vec![7 - a, b - 4, a, b]))
                );
                rank += 1;
            }
        }
        // No computation may couple separate roots, even with finite
        // public bounds on every argument and no hidden variable.
        let linked = "p : int -> int -> int -> type = a b c =>
            lt -5 a & lt a 5 & lt -5 b & lt b 5 & lt -5 c & lt c 5 &
            not (ne (int_add a b) c). %query p _ _ _.";
        assert_eq!(select(linked, 0, None), None);
    }

    #[test]
    fn measured_corner() {
        // Independent marginals peak away from the reference.
        let ranks = [vec![3, 6], vec![1, 2]];
        let cost = |i| i / 3 + 2 * (i % 3);
        let mut seen = false;
        assert!(check_profiles(&ranks, |i| {
            seen |= i == 8;
            Ok(Some(cost(i)))
        })
        .unwrap());
        assert!(seen);
        // Mismatch or inconclusive arithmetic must leave the ordinary
        // census available. A genuine LF refusal must be propagated.
        assert!(!check_profiles(&ranks, |i| Ok(Some(cost(i) + usize::from(i == 8)))).unwrap());
        assert!(!check_profiles(&ranks, |i| Ok((i != 8).then_some(cost(i)))).unwrap());
        assert!(check_profiles(&ranks, |i| if i == 8 {
            Err("refused".to_string())
        } else {
            Ok(Some(cost(i)))
        })
        .is_err());
    }

    #[test]
    fn curved_observations() {
        // Every sign is constant. Only x=21 makes the second original
        // input three digits wide. Check that trial before drawing.
        let peak = "p : int -> int -> type = x y => lt 11 x & lt x 31 &
            not (ne y (int_mul x (sub 42 x))). %query p (int_add X 1) (int_add Y 341).";
        assert_eq!(select(peak, 0, None), Some((19, vec![12, 360])));
        assert_eq!(select(peak, 0, Some(21)), None);
        // A gap across a vertex removes both endpoints of the equal
        // plateau. A nearby unattainable value removes neither.
        let twin = peak
            .replace("42 x", "43 x")
            .replace("31 &", "31 & ne y 462 &");
        assert_eq!(select(&twin, 9, None), Some((17, vec![23, 460])));
        assert_eq!(
            select(&twin.replace("462", "461"), 9, None),
            Some((19, vec![21, 462]))
        );
        // The visible affine pivot must precede the square for the
        // rank to be an increasing order on the public key.
        let ordered = "p : int -> int -> type = x y => lt y 16. %query p X (int_mul X X).";
        assert_eq!(select(ordered, 0, None), Some((7, vec![-3, 9])));
        assert_eq!(
            select(
                "p : int -> int -> type = y x => lt y 16.
            %query p (int_mul X X) X.",
                0,
                None
            ),
            None
        );
        // A tiny support may require every profile. The helper also
        // checks that no witness is replayed twice in that case.
        let pair = "p : int -> type = x => not (ne (int_mul (int_add x x) (int_add x 2)) 0).
            %query p _.";
        assert_eq!(select(pair, 1, None), Some((2, vec![0])));
        assert_eq!(select(pair, 0, Some(0)), None);
    }

    #[test]
    fn incomplete_affine_coverage() {
        let relation = "p : int -> int -> type = x y =>
            lt -16 x & lt x 16 & not (ne (int_add x y) 0)";
        let bounded = format!("{relation} & lt (int_add 1 (int_mul x x)) 20. %query p _ _.");
        assert_eq!(select(&bounded, 0, None), Some((9, vec![-4, 4])));
        for guard in [
            "not (ne (int_add x x) y)", // only the interior zero is legal
            "ne x y",                   // the interior zero is forbidden
            "lt (int_mul x (int_mul x x)) 20",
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

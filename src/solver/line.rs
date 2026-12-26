//! Cost envelopes and public ranks of independent scalar components.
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
    // All entries are legal ranks. Once every rank has a replay,
    // no later field can add a new one, even at a quadratic turn.
    if probes.len() == runs.len() {
        return Some(());
    }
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
        if lo == hi {
            continue;
        }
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
            for (axis, set) in axes.iter().zip(profiles) {
                stride /= axis.runs.len();
                let ranks: Vec<_> = set
                    .into_iter()
                    .map(|i| i * stride)
                    .filter(|&i| i != 0)
                    .collect();
                checks = checks.checked_add(ranks.len())?;
                if !ranks.is_empty() {
                    probes.push(ranks);
                }
            }
            checks = checks.checked_add(usize::from(probes.len() > 1))?;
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
        let source = "p : {0 i : int} -> int -> int -> type\n\
            c : pi (0 x y h : int). lt -7 x -> lt x 8 ->
              not (ne (int_add (int_add x 1) y) 3) -> ne x 0 -> ne y 1 ->
              not (ne (sub h y) 3) -> p {y} x y\n\
            %query p _ _";
        for (rank, y) in (-5..=8).filter(|&y| y != 1 && y != 2).enumerate() {
            assert_eq!(select(source, rank, None), Some((12, vec![y, 2 - y, y])));
        }
        // All public signs are positive. Two hidden fields change signs
        // in opposite directions and zero alone has both widenings.
        let hidden = "p : int -> type\n\
            c : pi (0 x y z : int).
              lt 1 x -> lt x 20 -> not (ne (sub x y) 10) ->
              not (ne (int_add y z) 0) -> p x\n\
            %query p _";
        assert_eq!(select(hidden, 0, None), Some((18, vec![2])));
        assert_eq!(select(hidden, 0, Some(10)), None);
        let hole = hidden.replace("-> p x", "-> ne y 0 -> p x");
        assert_eq!(select(&hole, 8, None), Some((17, vec![11])));
    }

    #[test]
    fn computed_affine_ranks() {
        // Only a=b=101 incurs six %inputs digits. Missing this interior
        // replay would allow an underfunded draw at either orientation.
        for fields in ["(int_add X 1) (int_add Y 1)", "(sub 1 X) (sub 1 Y)"] {
            let source = format!(
                "p : int -> int -> type = a b => lt -99 a & lt a 253 &
                  not (ne (int_add a b) 202) & ne a 99\n\
                %query p {fields}"
            );
            assert_eq!(select(&source, 0, None), Some((350, vec![-98, 300])));
            assert_eq!(select(&source, 0, Some(101)), None);
        }
        // One computed output can occur at two different sorts.
        // Direct variables continue to require a single LF domain.
        let mixed = "p : nat -> int -> type = a b => lt a 32 & lt b 32\n%query p ";
        assert_eq!(
            select(&format!("{mixed}(X+1) (add X 1)"), 9, None),
            Some((31, vec![10, 10]))
        );
        assert_eq!(select(&format!("{mixed}X X"), 0, None), None);
        for expression in ["(int_mul X X)", "(int_add X Y)", "(sub X X)"] {
            let source =
                format!("p : int -> type = a => lt -99 a & lt a 253\n%query p {expression}");
            assert_eq!(select(&source, 0, None), None);
        }
    }

    #[test]
    fn singleton_private_components() {
        // h² = 9, h ≠ -3. The reflected alias z stays between x and
        // y on the proof spine. Only x = y = 101 has six input digits.
        let text = include_str!("private_spine.no");
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(text).unwrap();
        parser.run(&mut k, false).unwrap();
        let program = parser.into_program().0;
        let q = &program.queries[0];
        let mut pool = k.pool().clone();
        let Census::Ranked(mut plan) =
            census_plan(&program, q, &mut pool, true, Some((&k, 1_000_000)))
        else {
            panic!("private singleton did not rank")
        };
        let mut claim = lf_parse::Modules::default()
            .statement(text, 1_000_000)
            .unwrap();
        let mut expected = Vec::new();
        assert_eq!(plan.size(), 15);
        for (rank, x) in (95..110).enumerate() {
            let y = 202 - x;
            let original = format!("%check (c {{3}} {x} -2 {y} decide decide decide decide decide decide) : (p {x} {y})\n\
                %inputs {} {}",x-1,y-1);
            let mark = pool.mark();
            let (issued, _) = plan
                .row(&program, q, &mut pool, rank, &mut expected)
                .unwrap();
            pool.rewind(mark);
            let graph = claim.compile_proof(&issued).unwrap();
            assert_eq!(graph, claim.compile_proof(&original).unwrap());
            assert_eq!(claim.replay(&graph), Ok(1));
        }
        assert_eq!(select(text, 0, None), Some((15, vec![95, 107])));
        assert_eq!(select(text, 0, Some(101)), None);
        // A second private value or a mixed restriction cannot be
        // discharged by selecting a single fixed completion.
        assert_eq!(select(&text.replace("ne h -3 ->", ""), 0, None), None);
        assert_eq!(
            select(&text.replace("-> p x y", "-> ne z x -> p x y"), 0, None),
            None
        );
        let wide = text.replace(
            "not (ne (int_mul h h) 9)",
            &format!("lt -1 h -> lt h {}", "9".repeat(90)),
        );
        assert_eq!(select(&wide, 0, None), None);
    }

    #[test]
    fn interleaved_axes() {
        // The first pivot is implicit. Each axis has a reflected
        // observation or input, with witnesses in a different order.
        let text = "p : {0 t : int} -> int -> int -> int -> type\n\
            c : pi (0 b d a c : int). lt -3 a -> lt a 4 -> lt -2 b -> lt b 4 ->
              not (ne (int_add a c) 7) -> not (ne (sub b d) 4) ->
              ne c 5 -> ne d -4 -> p {c} d a b\n\
            %query p (sub 2 X) (int_add U 3) (int_add V 1)";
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
              not (ne (int_add a b) c)\n\
            %query p _ _ _";
        assert_eq!(select(linked, 0, None), None);
    }

    #[test]
    fn pinned_components() {
        // Fixing z leaves two independent products, with signed
        // hidden inputs and later visible observations on each.
        let text = "p : int -> int -> int -> int -> int -> type = a b x y z =>
              not (ne x (int_mul a (sub a z))) & not (ne y (int_mul b (sub b z))) &
              lt x 8 & lt y 15\n\
            %query p (sub 1 A) (int_add B 1) (sub 2 X) (int_add Y 4) 2";
        for i in [0, 5, 13, 20, 34] {
            let a = (i / 7) as i64 - 1;
            let b = (i % 7) as i64 - 2;
            assert_eq!(
                select(text, i, None),
                Some((35, vec![a, b, a * (a - 2), b * (b - 2), 2]))
            );
        }
        // Even though the extra guard always holds, reading both
        // components in one arithmetic expression requires search.
        let coupled = text.replace("lt x 8", "lt x 8 & lt (int_add x y) 16");
        assert_eq!(select(&coupled, 0, None), None);
        // A closed producer has no public pivot and its terminal
        // output has no readers. The private argument is still fixed.
        let single = "p : int -> int -> type\n\
            c : pi (0 x z h : int).
              lt (int_mul x x) 10 -> not (ne h (int_mul z z)) -> p x z\n\
            %query p _ 2";
        assert_eq!(select(single, 1, None), Some((7, vec![-2, 2])));
        let open = single.replace("not (ne h (int_mul z z))", "lt -2 h -> lt h 2");
        assert_eq!(select(&open, 0, None), None);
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
              not (ne y (int_mul x (sub 42 x)))\n\
            %query p (int_add X 1) (int_add Y 341)";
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
        let ordered = "p : int -> int -> type = x y => lt y 16\n%query p X (int_mul X X)";
        assert_eq!(select(ordered, 0, None), Some((7, vec![-3, 9])));
        assert_eq!(
            select(
                "p : int -> int -> type = y x => lt y 16\n\
                %query p (int_mul X X) X",
                0,
                None
            ),
            None
        );
        // A tiny support may require every profile. The helper also
        // checks that no witness is replayed twice in that case.
        let pair = "p : int -> type = x => not (ne (int_mul (int_add x x) (int_add x 2)) 0)\n\
            %query p _";
        assert_eq!(select(pair, 1, None), Some((2, vec![0])));
        assert_eq!(select(pair, 0, Some(0)), None);

        // Both ranks of x already have probes. The larger independent
        // axis keeps the draw on the profile path. Refusing the other
        // x rank must still stop it before any randomness is consumed.
        let covered = "p : int -> int -> nat -> type = x y n =>
              lt -2 x & lt x 1 & not (ne y (int_mul x x)) & lt n 1000\n\
            %query p _ _ _";
        assert_eq!(select(covered, 0, None), Some((2000, vec![-1, 1, 0])));
        assert_eq!(select(covered, 0, Some(0)), None);
    }

    #[test]
    fn incomplete_affine_coverage() {
        let relation = "p : int -> int -> type = x y =>
            lt -16 x & lt x 16 & not (ne (int_add x y) 0)";
        let bounded = format!("{relation} & lt (int_add 1 (int_mul x x)) 20\n%query p _ _");
        assert_eq!(select(&bounded, 0, None), Some((9, vec![-4, 4])));
        // The same exact restriction handles linear equalities and
        // differences, including an interior singleton or one hole.
        let same = format!("{relation} & not (ne (int_add x x) y)\n%query p _ _");
        assert_eq!(select(&same, 0, None), Some((1, vec![0, 0])));
        let distinct = format!("{relation} & ne x y\n%query p _ _");
        assert_eq!(select(&distinct, 15, None), Some((30, vec![1, -1])));
        for guard in ["lt (int_mul x (int_mul x x)) 20", "not (lt x 0 & lt y 0)"] {
            let source = format!("{relation} & {guard}\n%query p _ _");
            assert_eq!(select(&source, 0, None), None);
        }
        let hidden = "p : int -> type\n\
            c : pi (0 x y h : int).
              lt -5 x -> lt x 5 -> not (ne (int_add x y) 8) -> p x\n\
            %query p _";
        assert_eq!(select(hidden, 0, None), None);
        let other = hidden.replace("-> p x", "-> lt -2 h -> lt h 2 -> p x");
        assert_eq!(select(&other, 0, None), None);
        let opaque = "q : int -> type\n\
            p : int -> type\n\
            c : pi (0 x y : int). lt -15 x -> lt x 15 ->
              not (ne (int_add x y) 8) -> q x -> p x\n\
            %query p _";
        assert_eq!(select(opaque, 0, None), None);
    }
}

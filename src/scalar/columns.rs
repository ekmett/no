//! Compare the component tables with the defining relations at the
//! original wire IDs. The oracle also enumerates computed destinations.
//! No inverse solver, producer order, or column layout enters the oracle.
use super::*;
use crate::{discovery, lf::Kernel};

const BITS: usize = 2;
const SIDE: usize = 1 << BITS;

fn accepts(r: Relation, v: &[usize]) -> bool {
    match r {
        Relation::Domain(..) => true,
        Relation::Between([l, h, x]) => v[l] <= v[x] && v[x] <= v[h],
        Relation::Equal([a, b]) => v[a] == v[b],
        Relation::Different(_, [a, b]) => v[a] != v[b],
        Relation::Less(_, [a, b]) => v[a] < v[b],
        Relation::AtMost([a, b]) => v[a] <= v[b],
        Relation::Define(eq) => {
            let [x, y, z] = eq.ports.map(|i| v[i]);
            match eq.op {
                Op::Add => x + y == z,
                Op::Sub => z + y == x,
                Op::Mul => x * y == z,
            }
        }
    }
}

fn models(g: &Graph<'_>, factors: &[usize], pins: &[Option<Word>]) -> Vec<Vec<usize>> {
    let mut step = vec![];
    let mut cells = vec![0; g.wires.len()];
    for (i, w) in g.wires.iter().enumerate() {
        if let Source::Constant(n) = w.source {
            cells[i] = n.index_value().unwrap();
        } else if factors
            .iter()
            .any(|&f| g.factors[f].relation.ports().contains(&i))
        {
            if let Some(n) = pins[i] {
                cells[i] = n.index_value().unwrap();
            } else {
                step.push(i);
            }
        }
    }
    let mut out = Vec::new();
    for mut rank in 0..SIDE.pow(step.len() as u32) {
        for &i in &step {
            cells[i] = rank % SIDE;
            rank /= SIDE;
        }
        if factors
            .iter()
            .all(|&i| accepts(g.factors[i].relation, &cells))
        {
            out.push(cells.clone());
        }
    }
    out
}

fn unpack(row: &[Word]) -> Vec<usize> {
    row.iter().map(|w| w.index_value().unwrap()).collect()
}

// Project validated original assignments through the same public set
// of choice wires. Keep duplicates, including zero-column tuples.
fn table(g: &Graph<'_>, part: &[usize], pins: &[Option<Word>], piece: &Piece, rows: &Rows) {
    let mut ids: Vec<_> = piece.choices[..piece.width].iter().map(|c| c.2).collect();
    let mut expected: Vec<_> = models(g, part, pins)
        .iter()
        .map(|m| ids.iter().map(|&i| m[i]).collect::<Vec<_>>())
        .collect();
    assert_eq!(rows.values.len(), rows.count * piece.width);
    let mut actual: Vec<_> = (0..rows.count)
        .map(|k| unpack(&rows.values[k * piece.width..(k + 1) * piece.width]))
        .collect();
    ids.sort_unstable();
    let choices: Vec<_> = g
        .wires
        .iter()
        .enumerate()
        .filter_map(|(i, w)| {
            (matches!(w.source, Source::Choice)
                && pins[i].is_none()
                && part
                    .iter()
                    .any(|&f| g.factors[f].relation.ports().contains(&i)))
            .then_some(i)
        })
        .collect();
    assert_eq!(ids, choices);
    actual.sort_unstable();
    expected.sort_unstable();
    assert_eq!(actual, expected);
}

#[test]
fn two_boundaries_pay_for_their_projection() {
    // Neither boundary alone separates. Include hidden choices and
    // compare planning plus enumeration with bare DFS.
    let text = "%rule r : between 0 1 S -> between 0 1 T ->
          between 0 5 A -> A!=S -> A!=T ->
          between 0 5 B -> B!=S -> B!=T ->
          between 0 5 C -> C!=S -> C!=T -> q S T\n\
        %query q _ _";
    let mut k = Kernel::new(100_000);
    let mut parser = discovery::parser(text).unwrap();
    parser.run(&mut k, false).unwrap();
    let graph = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
    assert!(cuts::cuts(&graph, |_| false).is_empty());
    let mut direct = 100_000;
    let mut expected = vec![];
    graph
        .complete(
            &mut k.pool().clone(),
            16,
            &graph.query(),
            &mut direct,
            |_, row| expected.push(unpack(row)),
        )
        .unwrap();
    let mut p = k.pool().clone();
    let mut auto = 100_000;
    let mut plan = graph.automatic(&mut p, 16, &[], &mut auto).unwrap();
    let mut rows = vec![];
    plan.enumerate(&[], true, &mut auto, |_, row| rows.push(unpack(row)))
        .unwrap();
    rows.sort();
    expected.sort();
    assert_eq!(rows.len(), 2 * (125 + 64));
    assert_eq!(rows, expected);
    assert!(auto > direct, "planning and enumeration must beat bare DFS");
}

#[test]
fn wide_pair_preserves_escaped_words_and_late_pins() {
    let n = |i| format!("1{}{i}", "0".repeat(59));
    let text = format!(
        "%rule r : between {lo} {end} S -> between {lo} {end} T ->
          between {lo} {hi} A -> S<A -> A!=T ->
          between {lo} {hi} B -> B!=S -> T<B -> q S T A B\n\
        %query q _ _ _ _",
        lo = n(0),
        end = n(2),
        hi = n(7)
    );
    let mut k = Kernel::new(100_000);
    let mut parser = discovery::parser(&text).unwrap();
    parser.run(&mut k, false).unwrap();
    let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
    let mut p = k.pool().clone();
    let mark = p.mark();
    let narrow = g.automatic(&mut p, 128, &[], &mut 1000).unwrap();
    assert!(narrow.wire().is_none());
    let mut plan = g.automatic(&mut p, 208, &[], &mut 1000).unwrap();
    assert!(matches!(plan.method, cuts::Plan::Pair(_)));
    assert_eq!(plan.pool.mark(), mark);
    let overflow = "1".to_owned() + &"0".repeat(64);
    assert!(plan
        .enumerate(&[(2, &overflow)], false, &mut 1000, |_, _| unreachable!())
        .is_err());
    assert_eq!(plan.pool.mark(), mark);
    let decode = |p: &Pool, row: &[Word]| {
        g.boundary
            .iter()
            .map(|&id| p.show(row[id]))
            .collect::<Vec<_>>()
    };
    let mut left = 100_000;
    let mut first = vec![];
    plan.enumerate(&[], false, &mut left, |p, row| first.push(decode(p, row)))
        .unwrap();
    let mut expected = vec![];
    for s in 0..=2 {
        for t in 0..=2 {
            for a in (s + 1..=7).filter(|&a| a != t) {
                for b in (t + 1..=7).filter(|&b| b != s) {
                    expected.push(vec![n(s), n(t), n(a), n(b)]);
                }
            }
        }
    }
    let mut sorted = first.clone();
    sorted.sort();
    assert_eq!(sorted, expected);
    // Interrupt a fresh traversal after the visitor retained its prefix.
    let mut pool = k.pool().clone();
    let mut retry = g.automatic(&mut pool, 208, &[], &mut 1000).unwrap();
    let mut saved = Vec::new();
    let mut short = 100_000 - left - 1;
    assert!(retry
        .enumerate(&[], true, &mut short, |_, row| saved.push(row.to_vec()))
        .is_err());
    assert!(!saved.is_empty() && saved.len() < first.len());
    for arg in [0, 1, 2] {
        let mut pinned = vec![];
        retry
            .enumerate(&[(arg, &n(1))], false, &mut 100_000, |p, row| {
                pinned.push(decode(p, row))
            })
            .unwrap();
        pinned.sort();
        assert_eq!(
            pinned,
            expected
                .iter()
                .filter(|r| r[arg] == n(1))
                .cloned()
                .collect::<Vec<_>>()
        );
    }
    for (row, original) in saved.iter().zip(first) {
        assert_eq!(decode(retry.pool, row), original);
    }
}

#[test]
fn shared_inputs_follow_original_wires() {
    // H connects both arms after S is removed. Supplying H under
    // either alias leaves independent choices and a guard on H alone.
    let source = "\n%rule f : between 0 3 H -> H != 2 ->
          between 0 3 A -> between 0 3 B -> A<H -> A+B=S ->
          between 0 3 U -> between 0 3 V -> U<H -> U+V=S ->
          between 2 2 S -> join S H H\n\
        %query join _ P P";
    let mut k = Kernel::new(100_000);
    let mut parser = discovery::parser(source).unwrap();
    parser.run(&mut k, false).unwrap();
    let g = Graph::lower(&parser.program, &parser.program.queries[0], 100_000).unwrap();
    let [s, h, alias] = g.boundary[..] else {
        unreachable!()
    };
    assert_eq!(h, alias);
    assert!(g.partition(s).is_err());
    let batch = [
        vec![(1, "1")],
        vec![(2, "3")],
        vec![(1, "0")],
        vec![(2, "2")],
    ];
    let mut pool = k.pool().clone();
    let mut plan = g.automatic(&mut pool, BITS, &batch, &mut 100_000).unwrap();
    let cuts::Plan::Cut(join) = &plan.method else {
        unreachable!()
    };
    assert_eq!(plan.wire(), Some(s));
    assert_eq!(join.required.len(), 1);
    assert_eq!(join.required[&h].len(), 2);
    assert!(join
        .pieces
        .iter()
        .all(|p| p.choices.iter().all(|&(_, _, id)| id != h)));
    let factors: Vec<_> = (0..g.factors.len()).collect();
    // Use the compiled plan again with the shared input missing,
    // then restore the same IDs in a different order.
    for &edit in &[
        Some((1, "1")),
        Some((2, "3")),
        Some((1, "0")),
        Some((2, "2")),
        None,
        Some((2, "3")),
        Some((1, "1")),
    ] {
        let mut pins = vec![None; g.wires.len()];
        pins[h] = edit.map(|(_, v)| Word::small(v.parse().unwrap()));
        let mut expected = models(&g, &factors, &pins);
        expected.sort_unstable();
        let mut actual = Vec::new();
        let report = plan
            .enumerate(edit.as_slice(), false, &mut 100_000, |_, row| {
                actual.push(unpack(row))
            })
            .unwrap();
        assert_eq!(report.components == 0, edit.is_none());
        actual.sort_unstable();
        assert_eq!(actual, expected);
    }
}

#[test]
fn original_columns() {
    // The head sum must agree with its pre-bound destination. In the
    // second query the square is the only producer of that destination.
    // I is a private operand first encountered after the slot for S-I.
    for args in ["S S P", "(P*P) (P*P) P"] {
        let text = format!(
            "%rule split : between 0 3 S -> between 0 2 P ->
              between 0 1 X -> X<H -> between 0 3 T ->
              S-I<3 -> between 0 3 I -> join (X+T) S P X T H\n\
            %query join {args} _ _ _"
        );
        let mut k = Kernel::new(100_000);
        let mut parser = discovery::parser(&text).unwrap();
        parser.run(&mut k, false).unwrap();
        let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let [cut, alias, p, x, t, h] = g.boundary[..] else {
            unreachable!()
        };
        assert_eq!(cut, alias);
        let all: Vec<_> = (0..g.factors.len()).collect();
        let parts = g.partition(cut).unwrap();
        let (guards, parts) = parts.split_last().unwrap();
        let mut pieces: Vec<_> = parts
            .iter()
            .map(|part| Piece::new(&g, part, cut, |_, _| false))
            .collect();
        let mut pool = k.pool().clone();
        let mut hot_pool = k.pool().clone();
        let mut hot = g.separator(&mut hot_pool, BITS, 0, &mut 100_000).unwrap();
        let mut empty = false;
        let mut unit = false;
        let mut clamped = false;
        // Adding and removing X and T changes the stored prefixes. H
        // can be observed at a smaller bound than its actual live value.
        for edit in [
            &[(5, 3)][..],
            &[(5, 3), (3, 1)],
            &[(5, 3), (3, 0), (4, 1)],
            &[(5, 2), (3, 1), (4, 0)],
            &[(5, 2)],
            &[(5, 1)],
            &[(4, 0), (5, 3)],
            &[(5, 0)],
            &[(5, 3)],
        ] {
            let mut pins = vec![None; g.wires.len()];
            for &(arg, n) in edit {
                pins[g.boundary[arg]] = Some(Word::small(n));
            }
            let mut expected = models(&g, &all, &pins);
            expected.sort_unstable();
            let inputs = observe(&g, cut, &mut pool, &pins, &mut 100_000).unwrap();
            clamped |= inputs[h] != pins[h];
            for piece in &mut pieces {
                piece
                    .classify(&inputs, &g, &pool, true, &mut 100_000)
                    .unwrap();
                piece.condition(&inputs);
            }
            let mut joined = vec![];
            for s in 0..SIDE {
                let value = Word::small(s);
                let mut fixed = pins.clone();
                fixed[cut] = Some(value);
                let live: Vec<_> = fixed
                    .iter()
                    .enumerate()
                    .filter_map(|(i, n)| {
                        n.filter(|_| matches!(g.wires[i].source, Source::Choice))
                            .map(|v| (i, v))
                    })
                    .collect();
                let mut products = vec![live];
                for (part, piece) in parts.iter().zip(&mut pieces) {
                    let (rows, _) = piece
                        .solve(&mut pool, value, BITS, &mut 100_000, None)
                        .unwrap();
                    table(&g, part, &fixed, piece, &rows);
                    empty |= piece.width == 0 && rows.count == 0;
                    unit |= piece.width == 0 && rows.count == 1;
                    let mut next = vec![];
                    for old in products {
                        for i in 0..rows.count {
                            let mut tuple = old.clone();
                            for (j, &(_, _, wire)) in
                                piece.choices[..piece.width].iter().enumerate()
                            {
                                tuple.push((wire, rows.values[i * piece.width + j]));
                            }
                            next.push(tuple);
                        }
                    }
                    products = next;
                }
                if !g.permits(&mut pool, guards, cut, value, &pins) {
                    continue;
                }
                for tuple in products {
                    let row = g
                        .reconstruct(&mut pool, tuple.iter().rev().copied(), BITS)
                        .unwrap();
                    assert!(row[cut] == value && row[h] == pins[h].unwrap());
                    joined.push(unpack(&row));
                }
            }
            joined.sort_unstable();
            assert_eq!(joined, expected, "{args} {edit:?}");
            let bindings: Vec<_> = edit.iter().map(|&(i, n)| (i, n.to_string())).collect();
            let live: Vec<_> = bindings.iter().map(|(i, n)| (*i, n.as_str())).collect();
            let mut actual = vec![];
            hot.enumerate(&live, false, &mut 100_000, |_, row| {
                actual.push(unpack(row))
            })
            .unwrap();
            actual.sort_unstable();
            assert_eq!(actual, expected, "{args} {edit:?}");
        }
        assert!(empty && unit && clamped);

        // S=0, I=1 would pass S-I<3 on signed values, but a negative
        // intermediate cannot be represented by the natural record.
        let mut sample: Vec<_> = g
            .choices()
            .iter()
            .map(|&i| (i, if i == h { Word::small(3) } else { zero() }))
            .collect();
        assert!(g
            .reconstruct(&mut pool, sample.iter().copied(), BITS)
            .is_some());
        // The cut must be present exactly once for an input, never for
        // a computed wire, even if its asserted value would agree.
        let extra = sample.iter().copied().chain([(cut, zero())]);
        assert!(g.reconstruct(&mut pool, extra, BITS).is_none());
        let bad = |i, n| {
            sample
                .iter()
                .map(move |&(j, v)| (j, if i == j { Word::small(n) } else { v }))
        };
        let hidden = sample
            .iter()
            .find(|(i, _)| !g.boundary.contains(i))
            .unwrap()
            .0;
        for id in [hidden, x, t] {
            assert!(g.reconstruct(&mut pool, bad(id, 1), BITS).is_none());
        }
        if matches!(g.wires[cut].source, Source::Result(_)) {
            assert!(g.reconstruct(&mut pool, bad(p, 2), BITS).is_none());
            sample.retain(|&(id, _)| id != p);
            assert!(g.reconstruct(&mut pool, sample, BITS).is_none());
        }
    }
}

// Close adjacency on factors only, independently of the wire walk.
// Deleting S leaves L and H connected through one between occurrence.
// Deleting S from its two emitted gates would lose that connection.
#[test]
fn original_incidence() {
    for (arg, computed) in [("_", false), ("(W*W)", true)] {
        let text = format!(
            "%rule split : between L H S -> between 1 3 S -> between 1 3 S ->
              natural U -> S!=2 -> S=T*T -> join S L H T\n\
            %query join {arg} _ _ _"
        );
        let mut kernel = Kernel::new(10_000);
        let mut parser = discovery::parser(&text).unwrap();
        parser.run(&mut kernel, false).unwrap();
        let g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
        let [s, l, h, _] = g.boundary[..] else {
            unreachable!()
        };
        let n = g.factors.len();
        let reads = |i: usize| g.factors[i].relation.ports();
        assert!(g
            .factors
            .iter()
            .any(|f| matches!(f.relation, Relation::Between(ids) if ids == [l, h, s])));
        assert!(g.factors.iter().any(|f| {
            matches!(f.relation, Relation::Domain(_, [i]) if !g.boundary.contains(&i))
        }));
        assert_eq!(matches!(g.wires[s].source, Source::Result(_)), computed);
        let parts = g.partition(s).unwrap();
        let guards = parts.last().unwrap();
        assert_eq!(
            guards
                .iter()
                .filter(|&&i| matches!(g.factors[i].relation, Relation::Between(_)))
                .count(),
            2
        );
        let mut pool = kernel.pool().clone();
        for key in 0..SIDE {
            assert_eq!(
                g.permits(&mut pool, guards, s, Word::small(key), &[]),
                matches!(key, 1 | 3)
            );
        }
        for (x, wire) in g.wires.iter().enumerate() {
            let mut edges = wire.incident.clone();
            edges.sort_unstable();
            let expected: Vec<_> = (0..n).filter(|&i| reads(i).contains(&x)).collect();
            assert_eq!(edges, expected);
            if matches!(wire.source, Source::Constant(_)) {
                continue;
            }
            let local = |&v: &usize| v != x && !matches!(g.wires[v].source, Source::Constant(_));
            let mut reach = vec![vec![false; n]; n];
            for (i, row) in reach.iter_mut().enumerate() {
                for (j, cell) in row.iter_mut().enumerate() {
                    *cell = reads(i).iter().any(|v| local(v) && reads(j).contains(v));
                }
            }
            for k in 0..n {
                for i in 0..n {
                    for j in 0..n {
                        reach[i][j] |= reach[i][k] && reach[k][j];
                    }
                }
            }
            let touch = |i: usize| reach[i][i] && reads(i).contains(&x);
            let useful = (0..n).any(|i| touch(i) && (0..n).any(|j| touch(j) && !reach[i][j]));
            let parts = g.partition(x);
            assert_eq!(parts.is_ok(), useful);
            if let Ok(parts) = parts {
                let guard = parts.len() - 1;
                let mut owner = vec![None; n];
                for (b, factors) in parts.iter().enumerate() {
                    assert!(b == guard || !factors.is_empty());
                    for &i in factors {
                        assert!(owner[i].replace(b).is_none());
                    }
                }
                for (i, row) in reach.iter().enumerate() {
                    let b = owner[i].unwrap();
                    assert_eq!(b == guard, !row[i]);
                    for (j, &linked) in row.iter().enumerate() {
                        assert_eq!(b != guard && owner[j] == Some(b), linked);
                    }
                }
            }
        }
    }
}

// The addition can be visited before the square on the same input.
// The newly written square is then responsible for waking the sum.
#[test]
fn original_notifications() {
    let text = "%rule bounded : S<5 -> pair S X\n%query pair ((X*X)+X) X";
    let mut kernel = Kernel::new(10_000);
    let mut parser = discovery::parser(text).unwrap();
    parser.run(&mut kernel, false).unwrap();
    let mut g = Graph::lower(&parser.program, &parser.program.queries[0], 1000).unwrap();
    let mut pool = kernel.pool().clone();
    let [sum, x] = g.boundary[..] else {
        unreachable!()
    };
    let Source::Result(add) = g.wires[sum].source else {
        unreachable!()
    };
    let Relation::Define(eq) = g.factors[add].relation else {
        unreachable!()
    };
    let square = eq.ports[..2].iter().copied().find(|&i| i != x).unwrap();
    for early in [false, true] {
        g.wires[x]
            .incident
            .sort_unstable_by_key(|&i| (i == add) != early);
        for n in 0..8 {
            let row = g.reconstruct(&mut pool, [(x, Word::small(n))], 3);
            let actual = row.map(|r| unpack(&[r[sum], r[x], r[square]]));
            let expected = (n * n + n < 5).then_some(vec![n * n + n, n, n * n]);
            assert_eq!(actual, expected);
        }
    }
    g.wires[square].incident.retain(|&i| i != add);
    assert!(g.reconstruct(&mut pool, [(x, Word::small(1))], 3).is_none());
    assert!(Graph::default()
        .reconstruct(&mut pool, [], 0)
        .unwrap()
        .is_empty());
}

#[cfg(feature = "bench")]
#[path = "../../tests/bench/components.rs"]
mod components;

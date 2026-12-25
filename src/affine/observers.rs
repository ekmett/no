//! A reversible alternative to rebuilding the signed forest at every choice.
//! Use real delayed equations, domain projection, and original coordinates.
use super::*;
use crate::scalar::Sort;

type Watch = (Id, View);

#[derive(Clone, Copy)]
enum List {
    Listener(usize),
    Pair(usize),
}
type Readers = (List, View);

enum Undo {
    Insert(Id),
    Link(Id),
    Readers(Id, Option<Readers>),
}

#[derive(Default)]
struct Trail {
    forest: Forest,
    lists: BTreeMap<Id, Readers>,
    pairs: Vec<[Readers; 2]>,
    listeners: usize,
    undo: Vec<Undo>,
}

#[derive(Clone, Copy)]
struct Mark {
    undo: usize,
    fixed: usize,
    pairs: usize,
    listeners: usize,
}

fn identity() -> View {
    View::translation(zero())
}

impl Trail {
    fn mark(&self) -> Mark {
        Mark {
            undo: self.undo.len(),
            fixed: self.forest.fixed.len(),
            pairs: self.pairs.len(),
            listeners: self.listeners,
        }
    }

    // find never compresses paths. In reverse link order the child still
    // has its pre-join size and the parent is a root again. The caller
    // owns the integer arena and rewinds it after restoring these views.
    fn rollback(&mut self, mark: Mark) {
        while self.undo.len() > mark.undo {
            match self.undo.pop().unwrap() {
                Undo::Insert(x) => {
                    let last = self.forest.nodes.remove(&x).unwrap();
                    assert_eq!(self.forest.slots.pop().unwrap().id, x);
                    assert_eq!(last, self.forest.slots.len());
                }
                Undo::Link(x) => {
                    let i = self.forest.nodes[&x];
                    let n = &mut self.forest.slots[i];
                    let (parent, size) = (n.parent, n.size);
                    n.parent = i;
                    n.edge = identity();
                    self.forest.slots[parent].size -= size;
                }
                Undo::Readers(x, Some(old)) => {
                    self.lists.insert(x, old);
                }
                Undo::Readers(x, None) => {
                    self.lists.remove(&x);
                }
            }
        }
        self.forest.fixed.truncate(mark.fixed);
        self.pairs.truncate(mark.pairs);
        self.listeners = mark.listeners;
    }

    // Joining two nonempty lists allocates one pair, regardless of their lengths.
    fn append(&mut self, root: Id, readers: Readers) {
        let head = self.lists.entry(root);
        match head {
            std::collections::btree_map::Entry::Vacant(slot) => {
                self.undo.push(Undo::Readers(root, None));
                slot.insert(readers);
            }
            std::collections::btree_map::Entry::Occupied(mut slot) => {
                let old = slot.insert((List::Pair(self.pairs.len()), identity()));
                self.undo.push(Undo::Readers(root, Some(old)));
                self.pairs.push([old, readers]);
            }
        }
    }

    fn register(&mut self, p: &mut Pool, (x, h): Watch) {
        let (root, f) = self.forest.find(p, x);
        self.append(root, (List::Listener(self.listeners), h.compose(p, f)));
        self.listeners += 1;
    }

    fn link(&mut self, s: &State, p: &mut Pool, eq: Equation) -> Result<(), ()> {
        if let Some(edge) = Forest::edge(s, p, eq) {
            self.relate(p, edge)?;
        }
        Ok(())
    }

    fn relate(&mut self, p: &mut Pool, (x, h, y): (Id, View, Id)) -> Result<(), ()> {
        if !self.forest.nodes.contains_key(&x) {
            self.undo.push(Undo::Insert(x));
        }
        if x != y && !self.forest.nodes.contains_key(&y) {
            self.undo.push(Undo::Insert(y));
        }
        if let Some(child) = self.forest.relate(p, x, h, y)? {
            self.undo.push(Undo::Link(child));
            if let Some(readers) = self.lists.remove(&child) {
                self.undo.push(Undo::Readers(child, Some(readers)));
                let node = &self.forest.slots[self.forest.nodes[&child]];
                // child = edge(parent), hence edge = d⁻¹ for d : old → new.
                // Only the top tag changes. Later joins act on the right too.
                let (list, h) = readers;
                self.append(
                    self.forest.slots[node.parent].id,
                    (list, h.compose(p, node.edge)),
                );
            }
        }
        Ok(())
    }

    // A skew list can be arbitrarily deeper than the union-by-size forest.
    fn visit(&self, p: &mut Pool, mut read: impl FnMut(&mut Pool, Id, usize, View)) {
        let mut todo = vec![];
        for (&root, &head) in &self.lists {
            todo.push(head);
            while let Some((list, f)) = todo.pop() {
                match list {
                    List::Listener(i) => read(p, root, i, f),
                    List::Pair(i) => {
                        for (part, h) in self.pairs[i] {
                            todo.push((part, h.compose(p, f)));
                        }
                    }
                }
            }
        }
    }

    fn force(&self, p: &mut Pool, roots: &Domains, bounds: &Domains) -> Vec<Domain> {
        let mut out = vec![Domain::default(); self.listeners];
        self.visit(p, |p, root, i, f| {
            if let Some(d) = roots.get(&root).or_else(|| bounds.get(&root)) {
                out[i].intersect_image(p, f, d);
            }
        });
        out
    }
}

// Independent dense control. Pull every original wire through find,
// including wires without any explicit endpoint or exclusion.
fn dense_domains(forest: &Forest, p: &mut Pool, bounds: &Domains) -> Result<Domains, ()> {
    let mut roots = Domains::new();
    for &id in forest.nodes.keys() {
        let (root, view) = forest.find(p, id);
        let d = roots.entry(root).or_default();
        if let Some(source) = bounds.get(&id) {
            let inverse = view.inverse(p);
            d.intersect_image(p, inverse, source);
        }
    }
    forest.finish(p, roots)
}

// Re-evaluate each original read h(x) against the freshly rebuilt forest.
fn eager(
    forest: &Forest,
    roots: &Domains,
    p: &mut Pool,
    bounds: &Domains,
    watches: &[Watch],
) -> Vec<Domain> {
    let mut out = vec![Domain::default(); watches.len()];
    for (d, &(x, h)) in out.iter_mut().zip(watches) {
        let (root, f) = forest.find(p, x);
        if let Some(source) = roots.get(&root).or_else(|| bounds.get(&root)) {
            let read = h.compose(p, f);
            d.intersect_image(p, read, source);
        }
    }
    out
}

fn changes(old: &[Domain], new: &[Domain]) -> Vec<usize> {
    assert_eq!(old.len(), new.len());
    (0..old.len()).filter(|&i| old[i] != new[i]).collect()
}

fn checked(
    trail: &Trail,
    s: &State,
    p: &mut Pool,
    bounds: &Domains,
    equations: &[Equation],
    watches: &[Watch],
) -> Vec<Domain> {
    let proj = Projection::collect(s, p, bounds, equations).unwrap();
    let dense = dense_domains(&proj.forest, p, bounds).unwrap();
    assert!(dense == proj.roots);
    let expected = eager(&proj.forest, &dense, p, bounds, watches);
    let roots = trail.forest.root_domains(p, bounds).unwrap();
    let got = trail.force(p, &roots, bounds);
    assert!(
        changes(&expected, &got).is_empty(),
        "mismatched listeners {:?}",
        changes(&expected, &got)
    );
    got
}

fn state(n: usize) -> State {
    State {
        heap: vec![Term::Free; n],
        ..State::default()
    }
}

// x = h(y) as a signed delayed equation.
fn equation(s: &mut State, x: Id, h: View, y: Id) -> Equation {
    Equation {
        op: if h.reflected { Op::Add } else { Op::Sub },
        sort: Sort::Int,
        ports: [x, y, s.push(Term::Num(h.offset))],
    }
}

#[test]
fn listeners_survive_reparenting_and_restore() {
    let p = &mut Pool::new();
    let s = &mut state(7);
    let mut bounds = Domains::new();
    bounds.entry(0).or_default().lower(p, zero()); // w ≥ 0
    let id = identity();
    let minus_three = View::translation(p.integer("-3"));
    let edges = [
        equation(s, 0, View::reflection(Word::small(3)), 1), // w = 3 - v
        equation(s, 1, minus_three, 2),                      // v = x - 3, larger left root
        equation(s, 3, id, 4),
        equation(s, 5, id, 6),
        equation(s, 4, id, 6),
        equation(s, 1, minus_three, 6), // new representative = v + 3
        equation(s, 1, View::reflection(Word::small(2)), 1), // fix v = 1
    ];
    let watches = [(0, id), (1, id), (2, minus_three), (0, id)];
    let mut trail = Trail::default();
    for &w in &watches[..2] {
        trail.register(p, w);
    }
    for &eq in &edges[..2] {
        trail.link(s, p, eq).unwrap();
    }
    let early = trail.mark();
    for &w in &watches[2..] {
        trail.register(p, w);
    }
    let before = checked(&trail, s, p, &bounds, &edges[..2], &watches);
    assert!(!before[1].bounded_below());
    assert!(before[1].allows(p, Word::small(3)));
    assert!(!before[1].allows(p, Word::small(4)));
    assert!(before[2] == before[1] && before[3] == before[0]);
    let late = trail.mark();
    for &eq in &edges[2..6] {
        trail.link(s, p, eq).unwrap();
    }
    let moved = checked(&trail, s, p, &bounds, &edges[..6], &watches);
    assert!(changes(&before, &moved).is_empty());
    trail.link(s, p, edges[6]).unwrap();
    let fixed = checked(&trail, s, p, &bounds, &edges, &watches);
    assert_eq!(changes(&moved, &fixed), [0, 1, 2, 3]);
    for (d, x) in fixed.iter().zip([2, 1, 1, 2]) {
        let w = d.window(p).unwrap();
        assert!(w.base == Word::small(x) && w.len() == 1);
    }
    trail.rollback(late);
    assert!(before == checked(&trail, s, p, &bounds, &edges[..2], &watches));
    trail.rollback(early);
    assert!(before[..2] == checked(&trail, s, p, &bounds, &edges[..2], &watches[..2]));
}

#[test]
fn observers_follow_both_inverse_links_and_rollback() {
    // Register every listener before any union. Build two separate
    // queues and attach first one, then the other, by varying sizes.
    let p = &mut Pool::new();
    let watch = [
        (0, identity()),
        (1, View::translation(Word::small(4))),
        (2, View::reflection(Word::small(2))),
        (3, identity()),
        (1, identity()),
    ];
    for larger_left in [false, true] {
        let mut trail = Trail::default();
        for &w in &watch {
            trail.register(p, w);
        }
        // x = a + 2, b = 5 - y. One more identity link determines
        // which concatenation moves with the smaller component.
        trail
            .relate(p, (0, View::translation(Word::small(2)), 2))
            .unwrap();
        trail
            .relate(p, (3, View::reflection(Word::small(5)), 1))
            .unwrap();
        trail
            .relate(p, (4, identity(), if larger_left { 2 } else { 1 }))
            .unwrap();
        let mark = trail.mark();
        let words = p.mark();
        for sign in [-1, 1] {
            let relation = View {
                reflected: sign < 0,
                offset: Word::small(3),
            };
            trail.relate(p, (0, relation, 1)).unwrap();
            let expected_root = if larger_left { 2 } else { 1 };
            assert_eq!(trail.forest.find(p, 0).0, expected_root);
            // A late registration must agree with the one installed
            // before the join, whether this wire is a root or a child.
            trail.register(p, (1, identity()));
            let mut bounds = Domains::new();
            let x = bounds.entry(0).or_default();
            x.lower(p, Word::small(10));
            x.upper(p, Word::small(13));
            // Y contributes only an exclusion, ruling out X = 11.
            let hole = p.integer(&(sign * 8).to_string());
            bounds.entry(1).or_default().exclude(&[hole]);
            let roots = trail.forest.root_domains(p, &bounds).unwrap();
            let got = trail.force(p, &roots, &bounds);
            assert_eq!(got.len(), watch.len() + 1);
            for (i, d) in got.iter().enumerate() {
                // Independent signed arithmetic in original coordinates.
                let mut want = [10, 12, 13].map(|x: i32| {
                    let y = sign * (x - 3);
                    [x, y + 4, 2 - (x - 2), 5 - y, y, y][i]
                });
                want.sort_unstable();
                let win = d.window(p).unwrap();
                assert_eq!(win.len(), want.len());
                for (off, value) in win.offsets().into_iter().zip(want) {
                    let mut seen = win.base;
                    p.add(&mut seen, Word::small(off));
                    assert_eq!(p.show(seen), value.to_string());
                }
            }
            // One-sided information must move to the opposite endpoint
            // on reflection. No implicit lower bound is an observation.
            let mut one_side = Domains::new();
            one_side.entry(0).or_default().lower(p, Word::small(10));
            let roots = trail.forest.root_domains(p, &one_side).unwrap();
            let moved = trail.force(p, &roots, &one_side);
            assert_eq!(moved[1].bounded_below(), sign > 0);
            assert_eq!(moved[1].bounded_above(), sign < 0);
            let (lo, hi) = moved[1].limits();
            assert_eq!(p.show(lo.or(hi).unwrap()), (4 + sign * 7).to_string());
            trail.rollback(mark);
            assert_eq!(trail.listeners, watch.len());
            assert_ne!(trail.forest.find(p, 0).0, trail.forest.find(p, 1).0);
            p.rewind(words);
        }
    }
}

#[test]
fn recycled_slots_keep_the_new_source_label_and_pooled_value() {
    let mut pool = Pool::new();
    let mut trail = Trail::default();
    let anchor = 17;
    trail.register(&mut pool, (anchor, identity()));
    let before = trail.mark();
    let checkpoint = pool.mark();

    // Reuse both the forest positions and the integer arena while
    // changing which original coordinate determines the branch order.
    for (id, token) in [(usize::MAX - 1, "7".repeat(90)), (2, "5".repeat(100))] {
        let offset = pool.integer(&token);
        trail
            .relate(&mut pool, (id, View::translation(offset), anchor))
            .unwrap();
        trail.register(&mut pool, (id, identity()));
        let mut bounds = Domains::new();
        bounds.entry(anchor).or_default().lower(&pool, zero());
        bounds.entry(anchor).or_default().upper(&pool, one());
        let roots = trail.forest.root_domains(&mut pool, &bounds).unwrap();
        let reads = trail.force(&mut pool, &roots, &bounds);
        assert_eq!(pool.show(reads[1].limits().0.unwrap()), token);
        let mut projection = Projection {
            forest: std::mem::take(&mut trail.forest),
            roots,
            #[cfg(all(test, feature = "bench"))]
            leased: false,
        };
        let (chosen, window) = projection.refine(&mut pool, None).unwrap().unwrap();
        assert_eq!(chosen, anchor.min(id));
        assert_eq!(window.len(), 2);
        assert!(window.base == if chosen == anchor { zero() } else { offset });

        // An existing selection keeps its own coordinate and direction.
        let selected = anchor.max(id);
        let (kept, window) = projection
            .refine_domains(&mut pool, &projection.roots, Some(selected))
            .unwrap()
            .unwrap();
        assert_eq!(kept, selected);
        assert!(window.base == if kept == anchor { zero() } else { offset });

        // A tighter domain can also belong to a projected, unlinked ID.
        let mut projected = projection.roots.clone();
        projected.insert(usize::MAX, Domain::point(one()));
        let (next, _) = projection
            .refine_domains(&mut pool, &projected, None)
            .unwrap()
            .unwrap();
        assert_eq!(next, usize::MAX);
        trail.forest = std::mem::take(&mut projection.forest);
        trail.rollback(before);
        pool.rewind(checkpoint);
        assert!(trail.forest.nodes.is_empty() && trail.forest.slots.is_empty());
    }
}

#[test]
fn signed_windows_match_assignments() {
    let p = &mut Pool::new();
    let mut bounds = Domains::new();
    let x = bounds.entry(0).or_default();
    x.lower(p, zero());
    x.exclude(&[one()]);
    let z = bounds.entry(2).or_default();
    let lo = p.integer("-4");
    z.lower(p, lo);
    z.upper(p, Word::small(4));
    let watches = [(0, identity()), (1, identity()), (2, identity())];

    // Each triple is uniquely determined by z, whence by any original input.
    for (a, b) in [(-1, -1), (-1, 1), (1, -1), (1, 1)] {
        for (c, d) in [(-1, -1), (-1, 1), (1, -1), (1, 1)] {
            let s = &mut state(3);
            let mut view = |sign, k: i32| View {
                reflected: sign < 0,
                offset: p.integer(&k.to_string()),
            };
            let eqs = [equation(s, 0, view(a, b), 1), equation(s, 1, view(c, d), 2)];
            let mut trail = Trail::default();
            for &w in &watches {
                trail.register(p, w);
            }
            for eq in eqs {
                trail.link(s, p, eq).unwrap();
            }
            let got = checked(&trail, s, p, &bounds, &eqs, &watches);
            let mut triples = vec![];
            for z in -4..=4 {
                let y = c * z + d;
                let x = a * y + b;
                if x >= 0 && x != 1 {
                    triples.push([x, y, z]);
                }
            }
            for (i, domain) in got.iter().enumerate() {
                let w = domain.window(p).unwrap();
                let mut expected: Vec<_> = triples.iter().map(|t| t[i]).collect();
                expected.sort_unstable();
                assert_eq!(w.len(), expected.len());
                for (offset, value) in w.offsets().into_iter().zip(expected) {
                    let mut n = w.base;
                    p.add(&mut n, Word::small(offset));
                    assert_eq!(p.show(n), value.to_string());
                }
            }
        }
    }
}

#[test]
fn fixed_root_moves_and_failed_siblings_leave_no_facts() {
    let p = &mut Pool::new();
    let s = &mut state(3);
    let wide = p.integer(&"9".repeat(100));
    let watches = [(0, identity()), (1, View::translation(wide))];
    let mut trail = Trail::default();
    for w in watches {
        trail.register(p, w);
    }
    let bounds = Domains::new();
    let initial = trail.mark();
    for h in [View::translation(one()), View::reflection(p.integer("-3"))] {
        let bad = equation(s, 0, h, 0);
        assert!(Projection::collect(s, p, &bounds, &[bad]).is_err());
        assert!(trail.link(s, p, bad).is_err());
        trail.rollback(initial);
    }
    let eqs = [
        equation(s, 0, View::reflection(p.integer("-2")), 0),
        equation(s, 2, identity(), 1),
        equation(s, 0, View::translation(wide), 1),
    ];
    for eq in eqs {
        trail.link(s, p, eq).unwrap();
    }
    let fixed = checked(&trail, s, p, &bounds, &eqs, &watches);
    for domain in &fixed {
        let w = domain.window(p).unwrap();
        assert_eq!(p.show(w.base), "-1");
        assert_eq!(w.len(), 1);
    }
    trail.rollback(initial);
    let unrestricted = checked(&trail, s, p, &bounds, &[], &watches);
    assert!(unrestricted.iter().all(|d| !d.bounded_below()));
}

#[cfg(feature = "bench")]
mod timing {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Method {
        Rebuild,
        Find,
        Relocate,
    }

    fn compare(balanced: bool, siblings: usize, copies: usize) {
        use std::hint::black_box;
        use std::time::Instant;
        const N: usize = 256;
        let s = &mut state(N);
        let bounds = &mut Domains::new();
        let pool = Pool::new();
        let input = bounds.entry(0).or_default();
        input.lower(&pool, zero());
        input.upper(&pool, Word::small(10));
        input.exclude(&[one()]);
        let watches: Vec<_> = (0..copies)
            .flat_map(|k| {
                let h = View {
                    reflected: k % 2 == 1,
                    offset: Word::small(k),
                };
                (0..N).map(move |i| (i, h))
            })
            .collect();
        let view = |i| View {
            reflected: i % 3 != 0,
            offset: Word::small(i % 7 + 3),
        };
        // Two balanced halves or one long chain of appends and a fresh variable.
        let mut equations = vec![];
        if balanced {
            let mut step = 1;
            while step < N / 2 {
                for i in (0..N).step_by(2 * step) {
                    equations.push(equation(s, i + step - 1, view(i + step), i + 2 * step - 1));
                }
                step *= 2;
            }
        } else {
            for i in 1..N - 1 {
                equations.push(equation(s, i, view(i), i - 1));
            }
        }
        let last = equations.len();
        let alternatives: Vec<_> = (0..siblings)
            .map(|i| {
                equation(
                    s,
                    0,
                    View {
                        reflected: i % 2 == 1,
                        offset: Word::small(i + 3),
                    },
                    N - 1,
                )
            })
            .collect();
        equations.push(alternatives[0]);

        let mut run = |method: Method, check: bool| {
            let p = &mut Pool::new();
            let start = Instant::now();
            let mut trail = Trail::default();
            if method == Method::Relocate {
                for &watch in &watches {
                    trail.register(p, watch);
                }
            }
            let registered = start.elapsed().as_nanos();
            let t = Instant::now();
            if method != Method::Rebuild {
                for &eq in &equations[..last] {
                    trail.link(s, p, eq).unwrap();
                }
            }
            let mark = trail.mark();
            let numbers = p.mark();
            let mut links = t.elapsed().as_nanos();
            let (mut project, mut reads, mut undo) = (0, 0, 0);
            for &eq in &alternatives {
                equations[last] = eq;
                let t = Instant::now();
                let fresh;
                let roots;
                let (forest, domains) = if method == Method::Rebuild {
                    fresh = Projection::collect(s, p, bounds, &equations).unwrap();
                    project += t.elapsed().as_nanos();
                    (&fresh.forest, &fresh.roots)
                } else {
                    trail.link(s, p, eq).unwrap();
                    links += t.elapsed().as_nanos();
                    let t = Instant::now();
                    roots = trail.forest.root_domains(p, bounds).unwrap();
                    project += t.elapsed().as_nanos();
                    (&trail.forest, &roots)
                };
                let t = Instant::now();
                let out = if method == Method::Relocate {
                    trail.force(p, domains, bounds)
                } else {
                    eager(forest, domains, p, bounds, &watches)
                };
                if check {
                    let rebuilt = Projection::collect(s, p, bounds, &equations).unwrap();
                    assert!(out == eager(&rebuilt.forest, &rebuilt.roots, p, bounds, &watches));
                }
                black_box(out);
                reads += t.elapsed().as_nanos();
                let t = Instant::now();
                trail.rollback(mark);
                p.rewind(numbers);
                undo += t.elapsed().as_nanos();
            }
            drop(trail);
            [
                registered,
                links,
                project,
                reads,
                undo,
                start.elapsed().as_nanos(),
            ]
        };

        let methods = [Method::Rebuild, Method::Find, Method::Relocate];
        for method in methods {
            run(method, true);
        }
        let mut samples: [Vec<_>; 3] = Default::default();
        for i in 0..9 {
            for j in 0..3 {
                let k = (i + j) % 3;
                samples[k].push(run(methods[k], false));
            }
        }
        for (method, mut rows) in methods.into_iter().zip(samples) {
            rows.sort_unstable_by_key(|row| row[5]);
            let [registered, links, project, reads, undo, total] = rows[4];
            let shape = if balanced { "balanced" } else { "skew" };
            println!("{shape},{siblings},{copies},{method:?},{registered},{links},{project},{reads},{undo},{total}");
        }
    }

    #[test]
    #[ignore = "timing comparison"]
    fn affine_cost() {
        println!("shape,siblings,reads_per_id,method,register_ns,link_ns,project_ns,read_ns,rollback_ns,total_ns");
        for balanced in [false, true] {
            for siblings in [1, 16] {
                for copies in [1, 8] {
                    compare(balanced, siblings, copies);
                }
            }
        }
    }
}

#[cfg(feature = "bench")]
#[path = "search.rs"]
pub(super) mod search;

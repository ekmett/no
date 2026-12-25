//! Each edge records child = view(parent), with an exact integer isometry.
//! The forest only refines a choice. Binding one original coordinate lets
//! the ordinary solver recover the others and check every original goal.
//! Nothing is written to the heap or checkpoints, so restoring a branch
//! and collecting again gives exactly the forest of its active equations.
use super::{
    one, zero, BTreeMap, Candidates, Domain, Domains, Equation, Id, Op, Pool, State, Term, Window,
    Word,
};

#[path = "affine/comparisons.rs"]
mod comparisons;
#[path = "affine/products.rs"]
mod products;

// The sparse probe and ordinary search share every choice up to
// this boundary. Only the solver can inspect the remaining goals.
pub(super) enum Arithmetic {
    Choice(Id, Candidates),
    Suspended(Projection, usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct View {
    pub reflected: bool,
    offset: Word,
}

pub(super) fn negate(p: &mut Pool, n: Word) -> Word {
    let mut x = zero();
    p.sub(&mut x, n);
    x
}

impl View {
    pub(crate) fn translation(offset: Word) -> Self {
        Self {
            reflected: false,
            offset,
        }
    }
    fn reflection(offset: Word) -> Self {
        Self {
            reflected: true,
            offset,
        }
    }
    pub(super) fn unit(p: &mut Pool, slope: Word, offset: Word) -> Option<Self> {
        if slope == one() {
            Some(Self::translation(offset))
        } else if p.negative(slope) && slope == negate(p, one()) {
            Some(Self::reflection(offset))
        } else {
            None
        }
    }

    // An identity imposes no restriction. A nontrivial translation
    // has no fixed point. A reflection can have one integral midpoint.
    pub(crate) fn fixed(self, p: &mut Pool) -> Result<Option<Word>, ()> {
        if !self.reflected {
            return if self.offset == zero() {
                Ok(None)
            } else {
                Err(())
            };
        }
        let (point, rest) = p.divide(self.offset, Word::small(2)).unwrap();
        if rest == zero() {
            Ok(Some(point))
        } else {
            Err(())
        }
    }

    // Reversing bits sends residue i to 63-i. One more position
    // realizes negation before applying the translation.
    pub(crate) fn residues(self, p: &Pool, mask: u64) -> u64 {
        let shift = p.residue64(self.offset);
        if self.reflected {
            mask.reverse_bits().rotate_left(shift + 1)
        } else {
            mask.rotate_left(shift)
        }
    }

    pub(crate) fn offset(self) -> Word {
        self.offset
    }

    pub fn eval(self, p: &mut Pool, x: Word) -> Word {
        let mut n = self.offset;
        if self.reflected {
            p.sub(&mut n, x);
        } else {
            p.add(&mut n, x);
        }
        n
    }
    pub(crate) fn interval(self, p: &mut Pool, (lo, hi): (Word, Word)) -> (Word, Word) {
        let (a, b) = if self.reflected { (hi, lo) } else { (lo, hi) };
        (self.eval(p, a), self.eval(p, b))
    }

    pub(crate) fn inverse(self, p: &mut Pool) -> Self {
        if self.reflected {
            self
        } else {
            Self::translation(negate(p, self.offset))
        }
    }
    // If y = f(x) = ±(x-u), x*y=z iff (2*x-u)² = u² ± 4*z.
    pub(super) fn discriminant(self, p: &mut Pool, mut z: Word) -> (Word, Word) {
        let u = self.inverse(p).eval(p, zero());
        let mut disc = u;
        p.mul(&mut disc, u);
        p.mul(&mut z, Word::small(4));
        if self.reflected {
            p.sub(&mut disc, z);
        } else {
            p.add(&mut disc, z);
        }
        (u, disc)
    }
    // See AffineView.View.roots_iff. Keep the two original x values,
    // even when an interval spanning them would be far too wide.
    fn product_roots(self, p: &mut Pool, d: &Domain, z: Word) -> Candidates {
        let (u, disc) = self.discriminant(p, z);
        let mut roots = vec![];
        if let Some(r) = p.square_root(disc) {
            for mut n in [negate(p, r), r] {
                p.add(&mut n, u);
                let (x, rest) = p.divide(n, Word::small(2)).unwrap();
                if rest == zero() && d.allows(p, x) && !roots.contains(&x) {
                    roots.push(x);
                }
            }
        }
        Candidates::Roots(roots)
    }

    // f⁻¹ ∘ g. Subtract the offsets directly so a large negative
    // intermediate does not have to be interned in the pool.
    fn relative(self, p: &mut Pool, g: Self) -> Self {
        let (mut n, d) = if self.reflected {
            (self.offset, g.offset)
        } else {
            (g.offset, self.offset)
        };
        p.sub(&mut n, d);
        Self {
            reflected: self.reflected != g.reflected,
            offset: n,
        }
    }

    // (f ∘ g)(x) = f(g(x)).
    fn compose(self, p: &mut Pool, g: Self) -> Self {
        Self {
            reflected: self.reflected != g.reflected,
            offset: self.eval(p, g.offset),
        }
    }
}

struct Node {
    id: Id,
    parent: usize,
    edge: View,
    size: usize,
}

// Keep original wire order for iteration and choice. Once a coordinate
// is registered, following an edge needs only its index in this forest.
#[derive(Default)]
struct Forest {
    nodes: BTreeMap<Id, usize>,
    slots: Vec<Node>,
    fixed: Vec<(Id, Word)>,
}

impl Forest {
    fn build(s: &State, p: &mut Pool, equations: &[Equation]) -> Result<Self, ()> {
        let mut forest = Forest::default();
        for (i, &eq) in equations.iter().enumerate() {
            if let Some((a, h, b)) = Forest::edge(s, p, eq) {
                forest.reserve_for(equations.len() - i);
                forest.relate(p, a, h, b)?;
            }
        }
        Ok(forest)
    }

    // Each remaining equation can introduce at most two coordinates.
    // Near the end of a batch, bound the last allocation by that many
    // slots instead of doubling the vector for one more endpoint.
    fn reserve_for(&mut self, remaining: usize) {
        let cap = self.slots.capacity();
        if cap - self.slots.len() < 2 && 2 * remaining < cap {
            self.slots.reserve_exact(2 * remaining);
        }
    }

    fn insert(&mut self, id: Id) -> usize {
        let slots = &mut self.slots;
        *self.nodes.entry(id).or_insert_with(|| {
            let i = slots.len();
            slots.push(Node {
                id,
                parent: i,
                edge: View::translation(zero()),
                size: 1,
            });
            i
        })
    }

    fn find(&self, p: &mut Pool, id: Id) -> (Id, View) {
        let Some(&i) = self.nodes.get(&id) else {
            return (id, View::translation(zero()));
        };
        self.find_from(p, i)
    }

    fn find_from(&self, p: &mut Pool, i: usize) -> (Id, View) {
        let (root, view) = self.walk(p, i);
        (self.slots[root].id, view)
    }

    // Union by size bounds each read by log₂(number of registered
    // wires). Leave parent links intact for rollback.
    fn follow(&self, mut i: usize, mut visit: impl FnMut(View)) -> usize {
        while self.slots[i].parent != i {
            let node = &self.slots[i];
            visit(node.edge);
            i = node.parent;
        }
        i
    }

    fn polarity(&self, id: Id, slot: Option<usize>) -> (Id, bool) {
        let Some(i) = slot else {
            return (id, false);
        };
        let mut reflected = false;
        let root = self.follow(i, |h| reflected ^= h.reflected);
        (self.slots[root].id, reflected)
    }

    fn walk(&self, p: &mut Pool, i: usize) -> (usize, View) {
        let mut view = View::translation(zero());
        let root = self.follow(i, |h| view = view.compose(p, h));
        (root, view)
    }

    // A successful union reports the original wire of the root that
    // acquired a parent. No local indices escape the projection.
    fn relate(&mut self, p: &mut Pool, x: Id, h: View, y: Id) -> Result<Option<Id>, ()> {
        let x = self.insert(x);
        let y = self.insert(y);
        let (mut a, f) = self.walk(p, x);
        let (mut b, g) = self.walk(p, y);
        // f(a) = h(g(b)) iff a = (f⁻¹ ∘ h ∘ g)(b).
        let mut edge = f.inverse(p).compose(p, h).compose(p, g);
        if a == b {
            if let Some(point) = edge.fixed(p)? {
                self.fixed.push((self.slots[a].id, point));
            }
            return Ok(None);
        }
        if self.slots[a].size > self.slots[b].size {
            std::mem::swap(&mut a, &mut b);
            edge = edge.inverse(p);
        }
        let size = self.slots[a].size;
        self.slots[b].size += size;
        let child = &mut self.slots[a];
        child.parent = b;
        child.edge = edge;
        Ok(Some(child.id))
    }

    // One known summand, difference, or sum determines the entire map
    // between the other two coordinates. Multiplication must be invertible.
    fn edge(s: &State, p: &mut Pool, equation: Equation) -> Option<(Id, View, Id)> {
        Self::edge_terms(p, equation, equation.ports.map(|i| &s.heap[i]))
    }

    fn edge_terms(
        p: &mut Pool,
        equation: Equation,
        [a, b, c]: [&Term; 3],
    ) -> Option<(Id, View, Id)> {
        use Term::{Free, Num};
        let (pos, k) = match [a, b, c] {
            [Num(k), Free, Free] => (0, k),
            [Free, Num(k), Free] => (1, k),
            [Free, Free, Num(k)] => (2, k),
            _ => return None,
        };
        equation.pivot(p, pos, *k)
    }

    fn root_domains(&self, p: &mut Pool, bounds: &Domains) -> Result<Domains, ()> {
        let mut roots = BTreeMap::new();
        // Every representative needs an entry, even an unbounded
        // one fixed by a reflected cycle. Other coordinates contribute
        // only explicit endpoints and exclusions, never their origin.
        for (&id, &i) in &self.nodes {
            let Some(d) = bounds.get(&id).filter(|d| d.constrains_image()) else {
                if i == self.slots[i].parent {
                    roots.entry(id).or_insert_with(Domain::default);
                }
                continue;
            };
            let (root, view) = self.find_from(p, i);
            let inverse = view.inverse(p);
            roots
                .entry(root)
                .or_default()
                .intersect_image(p, inverse, d);
        }
        self.finish(p, roots)
    }

    fn finish(&self, p: &mut Pool, mut roots: Domains) -> Result<Domains, ()> {
        // A root fixed by a reflection may have been attached again.
        for &(id, value) in &self.fixed {
            let (root, view) = self.find(p, id);
            let n = view.inverse(p).eval(p, value);
            let d = roots.get_mut(&root).unwrap();
            d.lower(p, n);
            d.upper(p, n);
        }
        if roots.values().any(|d| d.empty(p)) {
            return Err(());
        }
        Ok(roots)
    }
}

impl Equation {
    // Read left = view(right) given the value at one original port.
    // Keeping positions separate allows equal IDs at different ports.
    pub(crate) fn pivot(self, p: &mut Pool, pos: usize, k: Word) -> Option<(Id, View, Id)> {
        let [x, y, z] = self.ports;
        Some(match (self.op, pos) {
            (Op::Add, 0) => (z, View::translation(k), y),
            (Op::Add, 1) => (z, View::translation(k), x),
            (Op::Add, 2) => (x, View::reflection(k), y),
            (Op::Sub, 0) => (z, View::reflection(k), y),
            (Op::Sub, 1) => (x, View::translation(k), z),
            (Op::Sub, 2) => (x, View::translation(k), y),
            (Op::Mul, 0 | 1) => (z, View::unit(p, k, zero())?, self.ports[1 - pos]),
            _ => return None,
        })
    }

    fn view_from(self, p: &mut Pool, fixed: [Option<Word>; 3], id: Id) -> Option<(Id, View)> {
        let terms = fixed.map(|n| n.map_or(Term::Free, Term::Num));
        let (x, h, y) = Forest::edge_terms(p, self, terms.each_ref())?;
        if id == x {
            return Some((y, h.inverse(p)));
        }
        if id == y {
            return Some((x, h));
        }
        None
    }

    // A unit link keeps the width. It also determines the offset and
    // direction of a possible motion in an original private coordinate.
    pub(crate) fn image(
        self,
        p: &mut Pool,
        fixed: [Option<Word>; 3],
        id: Id,
        value: Word,
    ) -> Option<(Id, Word, bool)> {
        let (peer, view) = self.view_from(p, fixed, id)?;
        Some((peer, view.eval(p, value), view.reflected))
    }

    // Transport an interval between the two free ports of the same
    // signed link used by the solver. Keep the original wire labels.
    pub(crate) fn transport(
        self,
        p: &mut Pool,
        fixed: [Option<Word>; 3],
        id: Id,
        span: (Word, Word),
    ) -> Option<(Id, (Word, Word))> {
        let (peer, view) = self.view_from(p, fixed, id)?;
        Some((peer, view.interval(p, span)))
    }
}

#[derive(Default)]
pub(super) struct Projection {
    forest: Forest,
    roots: BTreeMap<Id, Domain>,
    #[cfg(all(test, feature = "bench"))]
    leased: bool,
}

impl Projection {
    pub(super) fn coordinate(&self, p: &mut Pool, id: Id) -> (Id, View, Option<&Domain>) {
        let (root, view) = self.forest.find(p, id);
        (root, view, self.roots.get(&root))
    }

    // Reduce each edge before composing. Even pooled offsets cost a
    // single low-limb read and never allocate an intermediate integer.
    fn reduced(&self, p: &Pool, slot: usize) -> (Id, bool, u32) {
        let mut flip = false;
        let mut offset = 0u32;
        let root = self.forest.follow(slot, |h| {
            let k = p.residue64(h.offset);
            offset = if flip {
                offset.wrapping_sub(k)
            } else {
                offset.wrapping_add(k)
            };
            flip ^= h.reflected;
        });
        (self.forest.slots[root].id, flip, offset & 63)
    }

    pub(super) fn residue_view(&self, p: &Pool, id: Id) -> Option<(Id, bool, u32)> {
        Some(self.reduced(p, *self.forest.nodes.get(&id)?))
    }

    // Only signed outputs can contribute to the root meet. Group by
    // input roots without reading offsets until we have a match.
    pub(super) fn product_roots(&self, x: Id, y: Id, output: Option<Id>) -> Option<[Id; 2]> {
        let f = &self.forest;
        if output.is_some_and(|z| !f.nodes.contains_key(&z)) {
            return None;
        }
        let root = |i| f.polarity(i, f.nodes.get(&i).copied()).0;
        let (a, b) = (root(x), root(y));
        (a != b).then_some([a.min(b), a.max(b)])
    }

    // For x=f(r), y=g(r), return the sign and shift of g ∘ f⁻¹.
    pub(super) fn residue_link(&self, p: &Pool, x: Id, y: Id) -> Option<(bool, u32)> {
        if x == y {
            return Some((false, 0));
        }
        let nodes = &self.forest.nodes;
        let (i, j) = (*nodes.get(&x)?, *nodes.get(&y)?);
        let (r, a, left) = self.reduced(p, i);
        let (s, b, right) = self.reduced(p, j);
        if r != s {
            return None;
        }
        let shift = if a != b {
            right.wrapping_add(left)
        } else {
            right.wrapping_sub(left)
        };
        Some((a != b, shift & 63))
    }

    // If z=k*x and z=f(r) for a signed unit-affine view, then
    // r ≡ f⁻¹(0) modulo |k|. Query the representative in place.
    pub(super) fn forced_product(
        &self,
        s: &State,
        p: &mut Pool,
        bounds: &Domains,
        equations: &[Equation],
        mut starters: Option<super::residues::Products>,
    ) -> Result<Option<(Id, Word)>, ()> {
        for (i, eq) in equations.iter().enumerate() {
            let &Equation {
                op,
                ports: [x, y, z],
                ..
            } = eq;
            if op != Op::Mul || !s.free(z) {
                continue;
            }
            if let Some(table) = starters.as_mut() {
                table.note(s, [x, y, z], i);
            }
            let (left, right) = (s.free(x), s.free(y));
            if left == right {
                // Every unseeded product mask contains zero. At an
                // unlinked output these masks cannot contradict.
                if let (true, Some(table)) = (left, starters.as_mut()) {
                    if let Some(view) = self.residue_view(p, z) {
                        if let Some((flip, shift)) = self.residue_link(p, x, y) {
                            let mask = op.linked_residues(u64::MAX, u64::MAX, flip, shift);
                            table.meet(view, mask)?;
                        }
                    }
                }
                continue;
            }
            let Some(k) = s.num(if left { y } else { x }, p) else {
                continue;
            };
            if k == zero() || k == one() || (p.negative(k) && k == negate(p, one())) {
                continue;
            }
            let (root, view) = self.forest.find(p, z);
            let linked = self.roots.get(&root);
            if let (Some(table), Some(_)) = (starters.as_mut(), linked) {
                // An odd scale permutes all residues modulo 64.
                let low = p.residue64(k);
                if low & 1 == 0 {
                    let mask = op.wire_residues(1 << low, u64::MAX, false);
                    table.meet((root, view.reflected, p.residue64(view.offset)), mask)?;
                }
            }
            let Some(domain) = linked.or_else(|| bounds.get(&root)) else {
                continue;
            };
            let origin = view.inverse(p).eval(p, zero());
            if let Some(r) = domain.unique_residue(p, origin, k)? {
                return Ok(Some((z, view.eval(p, r))));
            }
        }
        if let Some(table) = starters {
            table.finish(s, p, equations, self)?;
        }
        Ok(None)
    }

    pub fn collect(
        s: &State,
        p: &mut Pool,
        bounds: &Domains,
        equations: &[Equation],
    ) -> Result<Self, ()> {
        #[cfg(all(test, feature = "bench"))]
        if let Some(result) = observers::search::collect(s, p, bounds, equations) {
            return result;
        }
        let forest = Forest::build(s, p, equations)?;
        let roots = forest.root_domains(p, bounds)?;
        Ok(Self {
            forest,
            roots,
            #[cfg(all(test, feature = "bench"))]
            leased: false,
        })
    }

    // Calculate the true lower endpoint before the untyped enumerator
    // falls back to zero. Only negative values could be lost by default.
    // Keeping an existing nonnegative range preserves its decoder edges.
    pub fn recover_lower_bounds(&self, p: &mut Pool, bounds: &mut Domains) {
        for (&id, &slot) in &self.forest.nodes {
            let Some(d) = bounds.get_mut(&id) else {
                continue;
            };
            if d.defaults_to_zero() {
                let (root, view) = self.forest.find_from(p, slot);
                if let Some(low) = self.roots[&root].image_low(p, view) {
                    if p.negative(low) {
                        d.lower(p, low);
                    }
                }
            }
        }
    }

    // Consider only explicit windows and break ties in source order.
    fn consider(
        p: &mut Pool,
        best: &mut Option<(Id, Window)>,
        id: Id,
        d: &Domain,
    ) -> Result<(), ()> {
        if d.empty(p) {
            return Err(());
        }
        if !d.bounded_below() {
            return Ok(());
        }
        if let Some(w) = d.window(p) {
            if w.len() == 0 {
                return Err(());
            }
            if best
                .as_ref()
                .is_none_or(|(prior, old)| (w.len(), id) < (old.len(), *prior))
            {
                *best = Some((id, w));
            }
        }
        Ok(())
    }

    pub fn refine(
        &self,
        p: &mut Pool,
        best: Option<(Id, Window)>,
    ) -> Result<Option<(Id, Window)>, ()> {
        let Some((id, old)) = best else {
            return self.refine_domains(p, &self.roots, None);
        };
        // Only plain DFS submits an existing choice. Refine it first
        // and keep it on ties, including ties with a reflected view.
        let choice = self
            .refine_domains(p, &self.roots, Some(id))?
            .unwrap_or((id, old));
        if self.roots.len() == 1 && self.forest.nodes.contains_key(&id) {
            return Ok(Some(choice));
        }
        let mut limit = choice.1.len();
        let mut winners = Vec::new();
        for (&root, d) in &self.roots {
            let Some(n) = d.compact_holes(p, choice.1.len()) else {
                continue;
            };
            if n == 0 {
                return Err(());
            }
            if n < limit {
                winners.clear();
                limit = n;
            }
            if n == limit {
                winners.push(root);
            }
        }
        if winners.is_empty() {
            return Ok(Some(choice));
        }
        // Root iteration sorted the tied winners. Select by original
        // wire order, then translate just this one domain back.
        for (&wire, &slot) in &self.forest.nodes {
            let root = self.forest.polarity(wire, Some(slot)).0;
            if winners.binary_search(&root).is_ok() {
                return self.refine_domains(p, &self.roots, Some(wire));
            }
        }
        Ok(Some(choice))
    }

    fn refine_domains(
        &self,
        p: &mut Pool,
        domains: &Domains,
        selected: Option<Id>,
    ) -> Result<Option<(Id, Window)>, ()> {
        // Keep the selected coordinate and direction. With no individual
        // finite choice, measure each component in its least original ID,
        // independently of union order or parent orientation.
        let mut answer = None;
        let mut consider = |id, view, d: &Domain, p: &mut Pool| {
            let mut local = Domain::default();
            local.intersect_image(p, view, d);
            Self::consider(p, &mut answer, id, &local)
        };
        if let Some(id) = selected {
            if let Some(&slot) = self.forest.nodes.get(&id) {
                let (root, view) = self.forest.find_from(p, slot);
                if let Some(domain) = domains.get(&root) {
                    consider(id, view, domain, p)?;
                }
            }
            return Ok(answer);
        }
        let mut seen = std::collections::BTreeSet::new();
        for (&id, &slot) in &self.forest.nodes {
            if seen.len() == domains.len() {
                break;
            }
            // Repeated roots need no signed offset or temporary pool words.
            let root = self.forest.polarity(id, Some(slot)).0;
            let Some(domain) = domains.get(&root) else {
                continue;
            };
            if seen.insert(root) {
                let (_, view) = self.forest.walk(p, slot);
                consider(id, view, domain, p)?;
            }
        }
        // A comparison may involve an unlinked original wire. Its
        // representative and its least original ID coincide.
        if seen.len() != domains.len() {
            for (&id, domain) in domains {
                if !seen.contains(&id) {
                    Self::consider(p, &mut answer, id, domain)?;
                }
            }
        }
        Ok(answer)
    }
}

#[test]
fn compact_competitors_keep_ties_and_original_orientation() {
    let p = &mut Pool::new();
    let interval = |lo, hi| {
        let mut d = Domain::default();
        d.lower(p, Word::small(lo));
        d.upper(p, Word::small(hi));
        d
    };
    let bounds = Domains::from([(1, interval(1, 4)), (2, interval(1, 4))]);
    let incumbent = interval(1, 3);
    for swap in [false, true] {
        let mut q = Projection::default();
        let mut ds = bounds.clone();
        for (i, j) in [(2, 3), (1, 4)] {
            let (x, y) = if swap { (j, i) } else { (i, j) };
            q.forest
                .relate(p, x, View::reflection(Word::small(5)), y)
                .unwrap();
            ds.entry(j).or_default().exclude(&[one()]);
        }
        q.roots = q.forest.root_domains(p, &ds).unwrap();
        let pick = |q: &Projection, p: &mut Pool| {
            let choice = incumbent.window(p).unwrap();
            q.refine(p, Some((0, choice))).unwrap().unwrap()
        };
        assert_eq!(pick(&q, p).0, 0);
        for j in [3, 4] {
            ds.get_mut(&j).unwrap().exclude(&[Word::small(3)]);
        }
        q.roots = q.forest.root_domains(p, &ds).unwrap();
        let (id, w) = pick(&q, p);
        assert_eq!(id, 1);
        assert!(w.base == one());
        assert_eq!(w.offsets(), [0, 2]);
    }
}

#[test]
fn reduced_links_agree_with_exact_views() {
    let p = &mut Pool::new();
    let mut q = Projection::default();
    let huge = p.integer(&format!("-1{}7", "0".repeat(100)));
    // Two reflected paths and a separate component. Both orientations
    // and every endpoint pair must agree with the full integer views.
    for (x, h, y) in [
        (0, View::reflection(huge), 1),
        (2, View::translation(Word::small(3)), 3),
        (1, View::reflection(Word::small(5)), 3),
        (4, View::translation(huge), 5),
    ] {
        q.forest.relate(p, x, h, y).unwrap();
    }
    for x in 0..6 {
        for y in 0..6 {
            let (a, f) = q.forest.find(p, x);
            let (b, g) = q.forest.find(p, y);
            let expected = (a == b).then(|| {
                let inverse = f.inverse(p);
                let h = g.compose(p, inverse);
                (h.reflected, p.residue64(h.offset))
            });
            assert_eq!(q.residue_link(p, x, y), expected);
        }
    }
}

#[cfg(test)]
#[path = "affine/observers.rs"]
mod observers;

#[cfg(all(test, feature = "bench"))]
pub(super) use observers::search::note_choice;

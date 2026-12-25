//! Revalidate an exact component table under changed comparison bounds.
//! Work, including any calculation of a missing guard argument, stays
//! within one local query setup. Discard a partial result on failure.
use super::*;

// Classify only movements justified for every key here. Other comparison
// changes can depend on the owning table's current separator value.
pub(super) fn classify(
    graph: &Graph,
    p: &Pool,
    v: Id,
    old: Option<Word>,
    new: Option<Word>,
    prior: Change,
    budget: &mut usize,
) -> Result<Change, String> {
    let Some(a) = old else {
        return Ok(if prior == Change::Compare {
            prior
        } else {
            Change::MorePins
        });
    };
    let Some(b) = new else {
        return Ok(Change::Other);
    };
    let rises = p.less(a, b);
    let tighter = |x, y| (x != v || rises) && (y != v || !rises);
    let edges = &graph.wires[v].incident;
    spend(budget, edges.len())?;
    let mut change = if prior == Change::Same {
        Change::Narrower
    } else {
        prior
    };
    for &i in edges {
        match graph.factors[i].relation {
            Relation::Domain(..) => {}
            Relation::Less(_, [x, y]) | Relation::AtMost([x, y]) if tighter(x, y) => {}
            Relation::Between([lo, hi, x]) if tighter(lo, x) && tighter(x, hi) => {}
            Relation::Define(_) => return Ok(Change::Other),
            _ => change = Change::Compare,
        }
    }
    Ok(change)
}

// Filtering runs before the local query is rebound. A cut read always
// uses the entry's own key, even if the last solve used a different one.
struct Filter<'a, 'g> {
    piece: &'a Piece,
    graph: &'a Graph<'g>,
    pins: &'a [Option<Word>],
    cut: Id,
    key: Option<Word>,
    work: usize,
    scratch: usize,
}

#[derive(Clone, Copy)]
enum Input {
    Fixed(Word),
    Stored(usize),
    Derived(usize),
}

enum Load {
    Ready(Input),
    Need(usize),
}

struct Operation {
    wire: Id,
    op: Op,
    args: [Input; 2],
    value: Word,
}

impl Input {
    fn read(self, row: &[Word], steps: &[Operation]) -> Word {
        match self {
            Self::Fixed(v) => v,
            Self::Stored(i) => row[i],
            Self::Derived(i) => steps[i].value,
        }
    }
}

// The peer values on which the old and new tests disagree. Strictness
// and the changed port determine which endpoint belongs to an interval.
enum Window {
    Points(Word, Word),
    Span((Word, Word)),
}

impl Window {
    fn bounds(&self) -> (Word, Word) {
        match *self {
            Self::Points(a, b) | Self::Span((a, b)) => (a, b),
        }
    }
}

enum Review {
    Stable,
    Filter,
}

impl Filter<'_, '_> {
    fn charge(&mut self, cost: usize) -> Option<()> {
        self.work = self.work.checked_sub(cost)?;
        Some(())
    }

    // Visit a single chain of actual equalities and affine producers.
    // Only constants and this table's cut can supply a fixed port.
    // The setup allowance also bounds walks around equality cycles.
    fn disjoint(&mut self, p: &mut Pool, mut id: Id, mut question: Window) -> Option<()> {
        let graph = self.graph;
        let cut = self.cut;
        let key = self.key;
        let fixed = |i: Id| {
            if i == cut {
                key
            } else if let Source::Constant(k) = graph.wires[i].source {
                Some(k)
            } else {
                None
            }
        };
        let mut previous = None;
        loop {
            let edges = &graph.wires[id].incident;
            self.charge(edges.len())?;
            let mut d = crate::solver::Domain::default();
            d.lower(p, zero());
            let mut next = None;
            let mut left = true;
            let mut right = true;
            let (lo, hi) = question.bounds();
            for &i in edges {
                let r = graph.factors[i].relation;
                match r {
                    Relation::Equal([x, y]) => {
                        let peer = if x == id { y } else { x };
                        if let Some(k) = fixed(peer) {
                            d.lower(p, k);
                            d.upper(p, k);
                        } else if peer != id && Some(peer) != previous {
                            next.get_or_insert(peer);
                        }
                    }
                    Relation::Different(_, [x, y]) => {
                        if let Some(k) = fixed(if x == id { y } else { x }) {
                            left &= lo != k;
                            right &= hi != k;
                        }
                    }
                    _ => cuts::constrain(&mut d, p, id, r, fixed),
                }
            }
            match question {
                Window::Points(..) => match (left && d.allows(p, lo), right && d.allows(p, hi)) {
                    (false, false) => return Some(()),
                    (false, true) => question = Window::Points(hi, hi),
                    (true, false) => question = Window::Points(lo, lo),
                    _ => {}
                },
                Window::Span(..) => {
                    d.lower(p, lo);
                    d.upper(p, hi);
                    if d.empty(p) || (lo == hi && !left) {
                        return Some(());
                    }
                    question = Window::Span(d.endpoints()?);
                }
            }
            if let Source::Result(i) = graph.wires[id].source {
                let Relation::Define(eq) = graph.factors[i].relation else {
                    return None;
                };
                if let Some((peer, bounds)) =
                    eq.transport(p, eq.ports.map(fixed), id, question.bounds())
                {
                    if Some(peer) != previous {
                        previous = Some(id);
                        id = peer;
                        question = match question {
                            Window::Points(..) => Window::Points(bounds.0, bounds.1),
                            Window::Span(..) => Window::Span(bounds),
                        };
                        continue;
                    }
                }
            }
            previous = Some(id);
            id = next?;
        }
    }

    // A moved peer can be another pin, including another occurrence
    // of v. A newly supplied peer already has its final value on the
    // matching fiber. Other rows will be removed by fix.
    fn review(&mut self, p: &mut Pool, v: Id, old: Word, r: Relation) -> Option<Review> {
        if let Relation::Between([lo, hi, x]) = r {
            let l = self.review(p, v, old, Relation::AtMost([lo, x]))?;
            let h = self.review(p, v, old, Relation::AtMost([x, hi]))?;
            return Some(match (l, h) {
                (Review::Stable, Review::Stable) => Review::Stable,
                _ => Review::Filter,
            });
        }
        let &[x, y] = r.ports() else {
            return matches!(r, Relation::Domain(..)).then_some(Review::Stable);
        };
        if v != x && v != y {
            return Some(Review::Stable);
        }
        let peer = if x == v { y } else { x };
        let new = self.pins[v]?;
        let fixed = if peer == v {
            Some((old, new))
        } else if peer == self.cut {
            Some((self.key?, self.key?))
        } else if let Source::Constant(k) = self.graph.wires[peer].source {
            Some((k, k))
        } else if let Some(n) = self.pins[peer] {
            let frozen = &self.piece.choices[self.piece.width..];
            self.charge(frozen.len())?;
            let prev = frozen.iter().find_map(|&(_, local, i)| {
                if i == peer {
                    if let Term::Num(k) = self.piece.query.nodes[local] {
                        return Some(k);
                    }
                }
                None
            });
            Some((prev.unwrap_or(n), n))
        } else {
            None
        };
        if let Some((a, b)) = fixed {
            let args = |value, k| {
                if x == v {
                    [value, k, zero()]
                } else {
                    [k, value, zero()]
                }
            };
            let was = r.holds(p, args(old, a));
            let now = r.holds(p, args(new, b));
            return match (was, now) {
                (false, true) => None,
                (true, false) => Some(Review::Filter),
                _ => Some(Review::Stable),
            };
        }
        let rise = p.less(old, new);
        let (mut lo, mut hi) = if rise { (old, new) } else { (new, old) };
        let question = match r {
            Relation::Less(..) | Relation::AtMost(..) => {
                if rise == (x == v) {
                    return Some(Review::Filter);
                }
                if matches!(r, Relation::Less(..)) == (x == v) {
                    p.add(&mut lo, crate::number::one());
                } else {
                    p.sub(&mut hi, crate::number::one());
                }
                Window::Span((lo, hi))
            }
            Relation::Equal(_) | Relation::Different(..) => Window::Points(lo, hi),
            _ => return None,
        };
        self.disjoint(p, peer, question)?;
        Some(Review::Stable)
    }

    fn lookup(&mut self, id: Id, steps: &[Operation]) -> Option<Load> {
        // Check changed guards on the old columns first. A newly
        // supplied coordinate still reads its value from the row.
        let mut pin = self.pins[id];
        if matches!(self.piece.change, Change::MorePins | Change::Compare) && pin.is_some() {
            let old = &self.piece.choices[self.piece.width..];
            self.charge(old.len())?;
            if !old.iter().any(|&(_, _, v)| v == id) {
                pin = None;
            }
        }
        let source = if id == self.cut {
            Input::Fixed(self.key?)
        } else if let Some(n) = pin {
            Input::Fixed(n)
        } else {
            match self.graph.wires[id].source {
                Source::Constant(n) => Input::Fixed(n),
                Source::Choice => {
                    self.charge(self.piece.width)?;
                    Input::Stored(
                        self.piece.choices[..self.piece.width]
                            .iter()
                            .position(|&(_, _, wire)| wire == id)?,
                    )
                }
                Source::Result(i) => {
                    self.charge(steps.len())?;
                    match steps.iter().position(|s| s.wire == id) {
                        Some(j) => Input::Derived(j),
                        None => return Some(Load::Need(i)),
                    }
                }
            }
        };
        Some(Load::Ready(source))
    }

    // Follow the original producer pointers. Every dependency must be
    // earlier than its user. Repeated ports share a single operation.
    fn operand(&mut self, id: Id, steps: &mut Vec<Operation>, n: usize) -> Option<Input> {
        let mut at = match self.lookup(id, steps)? {
            Load::Ready(value) => return Some(value),
            Load::Need(k) => k,
        };
        let mut stack = Vec::new();
        'visit: loop {
            self.charge(1)?;
            if n.checked_mul(steps.len() + stack.len() + 2)? > self.work {
                return None; // no room for the operations and final guard
            }
            let Relation::Define(eq) = self.graph.factors[at].relation else {
                return None;
            };
            let mut args = [Input::Fixed(zero()); 2];
            for (dst, &x) in args.iter_mut().zip(&eq.ports) {
                match self.lookup(x, steps)? {
                    Load::Ready(value) => *dst = value,
                    Load::Need(prior) => {
                        if prior >= at {
                            return None;
                        }
                        stack.push(at);
                        self.observe(steps, &stack);
                        at = prior;
                        continue 'visit;
                    }
                }
            }
            // Reserve only the next slot. Moving the earlier entries
            // costs at most the scan already charged by lookup.
            steps.reserve_exact(1);
            steps.push(Operation {
                wire: eq.ports[2],
                op: eq.op,
                args,
                value: zero(),
            });
            self.observe(steps, &stack);
            let Some(parent) = stack.pop() else {
                return Some(Input::Derived(steps.len() - 1));
            };
            at = parent;
        }
    }

    fn observe(&mut self, steps: &Vec<Operation>, stack: &Vec<usize>) {
        self.scratch = self
            .scratch
            .max(stack.capacity() * size_of::<usize>() + steps.capacity() * size_of::<Operation>());
    }

    // A successful pass leaves the exact rows in their old column
    // layout. If even one changed read is unavailable, discard the
    // table, including any partially compacted prefix.
    fn apply(&mut self, p: &mut Pool, rows: &mut Rows) -> Option<()> {
        let width = self.piece.width;
        let pinned = &self.piece.choices[width..];
        self.charge(pinned.len())?;
        for &(_, local, v) in pinned {
            let Term::Num(old) = self.piece.query.nodes[local] else {
                return None;
            };
            if self.pins[v] == Some(old) {
                continue;
            }
            for &i in &self.graph.wires[v].incident {
                let r = self.graph.factors[i].relation;
                // Review even an empty table. Another comparison may
                // have admitted a witness absent from every old row.
                if self.piece.change == Change::Compare
                    && (matches!(self.review(p, v, old, r)?, Review::Stable) || rows.count == 0)
                {
                    continue;
                }
                let mut args = [Input::Fixed(zero()); 3];
                let mut steps = Vec::new();
                self.charge(r.ports().len())?;
                for (arg, &id) in args.iter_mut().zip(r.ports()) {
                    *arg = self.operand(id, &mut steps, rows.count)?;
                }
                self.charge(rows.count.checked_mul(steps.len() + 1)?)?;
                let mut kept = 0;
                for index in 0..rows.count {
                    let base = index * width;
                    let row = &rows.values[base..base + width];
                    for j in 0..steps.len() {
                        let [x, y] = steps[j].args.map(|input| input.read(row, &steps));
                        steps[j].value = evaluate(p, steps[j].op, x, y)?;
                    }
                    if r.holds(p, args.map(|input| input.read(row, &steps))) {
                        if index > kept {
                            self.charge(width)?;
                            rows.values.copy_within(base..base + width, kept * width);
                        }
                        kept += 1;
                    }
                }
                rows.count = kept;
                if kept == 0 {
                    *rows = Rows::default();
                    if self.piece.change != Change::Compare {
                        return Some(());
                    }
                }
            }
        }
        if rows.count == 0 {
            return Some(());
        }
        let width = if matches!(self.piece.change, Change::MorePins | Change::Compare) {
            self.fix(rows)?
        } else {
            width
        };
        let size = rows.count * width;
        if size < rows.values.len() {
            rows.values.truncate(size);
            rows.values.shrink_to_fit();
        }
        Some(())
    }

    // Visit fixed columns in the same descending order as condition.
    // Swapping the last active column into the erased slot leaves every
    // lower address intact for the remaining tests. The output prefix
    // never reaches the old tail cell before it is read.
    fn fix(&mut self, rows: &mut Rows) -> Option<usize> {
        let mut width = self.piece.width;
        self.charge(width)?;
        for at in (0..width).rev() {
            let Some(value) = self.pins[self.piece.choices[at].2] else {
                continue;
            };
            self.charge(rows.count)?;
            let last = width - 1;
            let mut kept = 0;
            for i in 0..rows.count {
                let src = i * width;
                if rows.values[src + at] != value {
                    continue;
                }
                let dst = kept * last;
                if dst != src {
                    self.charge(last)?;
                    rows.values.copy_within(src..src + last, dst);
                }
                if at != last {
                    self.charge(1)?;
                    rows.values[dst + at] = rows.values[src + last];
                }
                kept += 1;
            }
            rows.count = kept;
            width = last;
            if kept == 0 {
                break;
            }
        }
        Some(width)
    }
}

pub(super) struct Check {
    pub(super) complete: bool,
    pub(super) spent: usize,
    pub(super) scratch: usize,
}

pub(super) fn filter(
    piece: &Piece,
    graph: &Graph,
    pins: &[Option<Word>],
    (cut, key): (Id, Option<Word>),
    p: &mut Pool,
    rows: &mut Rows,
) -> Check {
    let setup = piece.query.nodes.len();
    let mut filter = Filter {
        piece,
        graph,
        pins,
        cut,
        key,
        work: setup,
        scratch: 0,
    };
    Check {
        complete: filter.apply(p, rows).is_some(),
        spent: setup - filter.work,
        scratch: filter.scratch,
    }
}

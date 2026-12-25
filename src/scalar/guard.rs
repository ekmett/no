//! Revalidate an exact component table under changed comparison bounds.
//! Work, including any calculation of a missing guard argument, stays
//! within one local query setup. Discard a partial result on failure.
use super::*;

pub(super) fn narrows(
    graph: &Graph,
    p: &Pool,
    v: Id,
    old: Option<Word>,
    new: Option<Word>,
    budget: &mut usize,
) -> Result<bool, String> {
    let Some(a) = old else { return Ok(true) };
    let Some(b) = new else { return Ok(false) };
    // For either x < y or x ≤ y, tightening can only raise x or lower y.
    let rises = p.less(a, b);
    let tighter = |x, y| (x != v || rises) && (y != v || !rises);
    let edges = &graph.wires[v].incident;
    spend(budget, edges.len())?;
    Ok(edges.iter().all(|&i| match graph.factors[i].relation {
        Relation::Domain(..) => true,
        Relation::Less(_, [x, y]) | Relation::AtMost([x, y]) => tighter(x, y),
        Relation::Between([lo, hi, x]) => tighter(lo, x) && tighter(x, hi),
        _ => false,
    }))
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

impl Filter<'_, '_> {
    fn charge(&mut self, cost: usize) -> Option<()> {
        self.work = self.work.checked_sub(cost)?;
        Some(())
    }

    fn lookup(&mut self, id: Id, steps: &[Operation]) -> Option<Load> {
        // Check changed guards on the old columns first. A newly
        // supplied coordinate still reads its value from the row.
        let mut pin = self.pins[id];
        if self.piece.change == Change::MorePins && pin.is_some() {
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
            if matches!(self.piece.query.nodes[local], Term::Num(old) if self.pins[v] == Some(old))
            {
                continue;
            }
            for &i in &self.graph.wires[v].incident {
                let r = self.graph.factors[i].relation;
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
                    return Some(());
                }
            }
        }
        let width = if self.piece.change == Change::MorePins {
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

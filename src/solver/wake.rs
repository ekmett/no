//! Early contradictions at ordinary DFS splits. This index is advisory:
//! each rejection re-reads the live delayed job and its current roots.
//! No scheduled work, binding or proof obligation moves across a split.
use super::{capacity, scalar_op, Aggregate, Goal, Id, Program, State, Term};
use std::rc::Rc;

// One word of reader bits per bucket. Congruent slots can only cause
// an extra inspection. Don't index jobs beyond that first word.
const WIDTH: usize = u64::BITS as usize;

#[derive(Clone)]
struct Readers {
    slots: [u64; WIDTH],
    largest: Id,
    active: u64,
}

#[derive(Clone, Default)]
pub(super) struct Watch {
    readers: Option<Rc<Readers>>,
    edits: usize,
    jobs: u8,
    pinned: u64,
    declined: bool,
}

// Limit each inspection to one word's worth of steps, including all
// link hops and pair comparisons. An incomplete row cannot reject.
struct Probe<'a> {
    s: &'a State,
    left: &'a mut usize,
    credit: usize,
}

impl Probe<'_> {
    fn pay(&mut self, n: usize) -> Result<(), ()> {
        self.credit = self.credit.checked_sub(n).ok_or(())?;
        *self.left = self.left.checked_sub(n).ok_or(())?;
        Ok(())
    }

    fn root(&mut self, mut id: Id) -> Result<Id, ()> {
        loop {
            self.pay(1)?;
            match self.s.heap[id] {
                Term::Link(next) => id = next,
                _ => return Ok(id),
            }
        }
    }

    fn over_capacity(
        &mut self,
        prog: &Program,
        job: Goal,
        ports: &mut Vec<Id>,
    ) -> Result<bool, ()> {
        self.pay(1)?;
        ports.clear();
        let Goal::Run(i) = job else { return Ok(false) };
        let Term::Call(name, args) = &self.s.heap[i] else {
            return Ok(false);
        };
        let limit;
        if args.len() == 2 && scalar_op(name) == "!=" || prog.fused(name, args.len()) {
            limit = 1;
            self.pay(args.len())?;
            ports.extend_from_slice(args);
        } else if let Some(op) = prog.aggregate(name, args.len()) {
            limit = match op {
                Aggregate::AllDifferent | Aggregate::Permutation => 1,
                Aggregate::AtMost => {
                    let root = self.root(args[0])?;
                    let Term::Num(k) = self.s.heap[root] else {
                        return Ok(false);
                    };
                    let Some(k) = k.index_value() else {
                        return Ok(false);
                    };
                    k
                }
            };
            let mut xs = *args.last().unwrap();
            loop {
                let id = self.root(xs)?;
                match self.s.heap[id] {
                    Term::Nil(_) => break,
                    Term::Cons(_, x, t) => {
                        ports.push(x);
                        xs = t;
                    }
                    _ => {
                        ports.clear();
                        return Ok(false);
                    }
                }
            }
        } else {
            return Ok(false);
        }
        if limit >= ports.len() {
            ports.clear();
            return Ok(false);
        }
        for id in ports.iter_mut() {
            *id = self.root(*id)?;
            if !matches!(self.s.heap[*id], Term::Free | Term::Num(_)) {
                ports.clear();
                return Ok(false);
            }
        }
        let heap = &self.s.heap;
        capacity::excess(ports, limit, |&a, &b| {
            self.pay(1).ok()?;
            Some(match (&heap[a], &heap[b]) {
                (Term::Num(x), Term::Num(y)) => x == y,
                (Term::Free, Term::Free) => a == b,
                _ => false,
            })
        })
        .ok_or(())
    }
}

impl Watch {
    // Restoring the last sibling can lower the trail boundary. In that
    // case writes to younger cells no longer leave edits, so reconsider
    // every active reader. Otherwise visit just the new edit suffix.
    fn dirty(&mut self, s: &State, left: &mut usize) -> Result<u64, ()> {
        let (boundary, edits) = s.changes();
        let Some(index) = &self.readers else {
            return Ok(0);
        };
        if boundary <= index.largest {
            return Ok(index.active);
        }
        let changed = edits.get(self.edits..).ok_or(())?;
        if changed.len() > WIDTH {
            return Err(());
        }
        *left = left.checked_sub(changed.len()).ok_or(())?;
        // An unpinned row has already checked every free root's
        // multiplicity. Binding one of them to a number cannot increase
        // it. A link, two changes or an earlier pin can cause a clash.
        let mut changed_rows = 0;
        let mut inspect = self.pinned;
        for &(id, _) in changed {
            if id <= index.largest {
                let rows = index.slots[id % WIDTH];
                inspect |= if matches!(s.heap[id], Term::Num(_)) {
                    changed_rows & rows
                } else {
                    rows
                };
                changed_rows |= rows;
            }
        }
        self.pinned |= changed_rows;
        Ok(changed_rows & inspect)
    }

    fn check(&mut self, s: &State, prog: &Program, left: &mut usize) -> Result<bool, ()> {
        let mut dirty = self.dirty(s, left)?;
        let count = s.delayed.len().min(WIDTH);
        for i in self.jobs as usize..count {
            dirty |= 1 << i;
        }
        let mut ports = Vec::new();
        while dirty != 0 {
            let i = dirty.trailing_zeros() as usize;
            dirty &= dirty - 1;
            let mut probe = Probe {
                s,
                left,
                credit: WIDTH,
            };
            let job = *s.delayed.get(i).ok_or(())?;
            if probe.over_capacity(prog, job, &mut ports)? {
                return Ok(true);
            }
            // Register the latest representative after a link. A stale
            // subscription is harmless because the check reads fresh roots.
            for &id in &ports {
                if !s.free(id) {
                    self.pinned |= 1 << i;
                    continue;
                }
                self.register(id, i, left)?;
            }
        }
        self.edits = s.changes().1.len();
        self.jobs = count as u8;
        Ok(false)
    }

    fn register(&mut self, id: Id, i: usize, left: &mut usize) -> Result<(), ()> {
        let mask = 1u64 << i;
        if self
            .readers
            .as_ref()
            .is_some_and(|r| r.slots[id % WIDTH] & mask != 0 && id <= r.largest)
        {
            return Ok(());
        }
        if self
            .readers
            .as_ref()
            .is_none_or(|r| Rc::strong_count(r) > 1)
        {
            *left = left.checked_sub(WIDTH).ok_or(())?;
        }
        let r = Rc::make_mut(self.readers.get_or_insert_with(|| {
            Rc::new(Readers {
                slots: [0; WIDTH],
                largest: 0,
                active: 0,
            })
        }));
        r.slots[id % WIDTH] |= mask;
        r.largest = r.largest.max(id);
        r.active |= mask;
        Ok(())
    }

    pub(super) fn conflict(&mut self, s: &State, prog: &Program, left: &mut usize) -> bool {
        if self.declined {
            return false;
        }
        self.check(s, prog, left).unwrap_or_else(|_| {
            // Do not pay for the same overlong prefix at the next split.
            self.declined = true;
            false
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::{one, zero, Branch, Pool, Step};

    #[test]
    fn agrees_with_distinct_cells_and_counts_on_simple_rows() {
        let mut p = Pool::new();
        let mut prog = Program::default();
        prog.aggregates
            .extend([Aggregate::AllDifferent, Aggregate::AtMost]);
        let mut s = State {
            heap: vec![
                Term::Free,
                Term::Free,
                Term::Num(zero()),
                Term::Num(one()),
                Term::Num(one()),
            ],
            ..State::default()
        };
        for i in 0..125 {
            s.heap.truncate(5);
            let ports = vec![i % 5, i / 5 % 5, i / 25];
            let fails = matches!(s.cells(&ports, false, &mut p), Step::Fail);
            // Keys 0 and 1 denote distinct free wires, keys 2 and 3
            // denote the two numbers, with 1 stored twice.
            let mut counts = [0; 4];
            for &id in &ports {
                counts[id.min(3)] += 1;
            }
            let largest = counts.into_iter().max().unwrap();
            let list = s.cons(ports);
            s.delayed = vec![Goal::Run(
                s.push(Term::Call("allDifferent".into(), vec![list])),
            )];
            assert_eq!(Watch::default().conflict(&s, &prog, &mut 1000), fails);
            for k in 0..=4 {
                let bound = s.push(Term::Num(crate::number::Word::small(k)));
                let goal = s.push(Term::Call("atMost".into(), vec![bound, list]));
                s.delayed[0] = Goal::Run(goal);
                assert_eq!(Watch::default().conflict(&s, &prog, &mut 1000), largest > k);
            }
        }
    }

    #[test]
    fn a_second_pin_or_a_link_can_overfill_a_row() {
        let mut prog = Program::default();
        prog.aggregates.push(Aggregate::AtMost);
        let mut s = State::default();
        let mut p = Pool::new();
        let k = s.push(Term::Num(crate::number::Word::small(2)));
        let x = s.push(Term::Free);
        let y = s.push(Term::Free);
        let list = s.cons(vec![x, x, y]);
        let goal = s.push(Term::Call("atMost".into(), vec![k, list]));
        s.delayed.push(Goal::Run(goal));
        let mut parent = Watch::default();
        assert!(!parent.conflict(&s, &prog, &mut 1000));
        let saved = Branch::save(&mut s);
        let mut child = parent.clone();
        s.structural_equal(x, k, &mut p);
        assert!(!child.conflict(&s, &prog, &mut 1000));
        s.structural_equal(y, k, &mut p);
        assert!(child.conflict(&s, &prog, &mut 1000));
        saved.restore(&mut s);
        let _sibling = Branch::save(&mut s);
        s.structural_equal(x, y, &mut p);
        assert!(parent.conflict(&s, &prog, &mut 1000));
    }

    #[test]
    fn colliding_readers_follow_links_and_restore_sibling_slots() {
        let prog = Program::default();
        let mut p = Pool::new();
        let mut s = State::default();
        let x = s.push(Term::Free);
        s.heap.resize(WIDTH, Term::Pending);
        let y = s.push(Term::Free);
        let a = s.push(Term::Num(zero()));
        let b = s.push(Term::Num(one()));
        let lhs = s.push(Term::Call("ne".into(), vec![x, a]));
        let rhs = s.push(Term::Call("ne".into(), vec![y, b]));
        s.delayed = vec![Goal::Run(lhs), Goal::Run(rhs)];
        let mut parent = Watch::default();
        assert!(!parent.conflict(&s, &prog, &mut 1000));
        let saved = Branch::save(&mut s);
        let mut child = parent.clone();
        let local = s.push(Term::Free);
        s.structural_equal(x, b, &mut p);
        s.structural_equal(y, local, &mut p);
        assert!(!child.conflict(&s, &prog, &mut 1000));
        s.structural_equal(local, b, &mut p);
        assert!(child.conflict(&s, &prog, &mut 1000));
        saved.restore(&mut s);
        assert_eq!(s.push(Term::Num(one())), local);
        s.structural_equal(x, local, &mut p);
        s.structural_equal(y, a, &mut p);
        assert!(!parent.conflict(&s, &prog, &mut 1000));
    }

    #[test]
    fn interrupted_check_never_reports_a_conflict_or_retries() {
        let prog = Program::default();
        let mut s = State::default();
        let x = s.push(Term::Num(zero()));
        let id = s.push(Term::Call("ne".into(), vec![x, x]));
        s.delayed = vec![Goal::Run(id)];
        let mut left = 100;
        assert!(Watch::default().conflict(&s, &prog, &mut left));
        for mut budget in 0..100 - left {
            let mut w = Watch::default();
            assert!(!w.conflict(&s, &prog, &mut budget));
            let mut more = 100;
            assert!(!w.conflict(&s, &prog, &mut more));
            assert_eq!(more, 100);
        }
    }
}

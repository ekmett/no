//! Schedule the ordered solver's live subtrees. An ordinary split already
//! saves the exact continuation of its remaining children. On a yield,
//! detach the oldest such mark and keep the current path intact. The two
//! sets of remaining leaves are disjoint, including for query all.
use super::{wake::Watch, Branch, Choice, History, State};
use std::collections::VecDeque;

type Frame = (Branch, Choice, usize, Watch);

#[derive(Default)]
pub(super) struct Work {
    pub state: State,
    pub stack: Vec<Frame>,
    pub watched: Watch,
    pub suspended: usize,
    pub retry: bool,
    pub next: Option<(Choice, usize)>,
}

struct Saved {
    work: Work,
    slice: usize,
}

#[derive(Default)]
pub(super) struct Queue {
    ready: VecDeque<Saved>,
    pub heap: usize,
    pub pending: usize,
    initial: usize,
    since: usize,
    slice: usize,
    ceiling: usize,
    pub stop: usize,
}

impl Queue {
    pub fn new(initial: usize) -> Self {
        Self {
            initial,
            ..Self::default()
        }
    }

    pub fn split(&mut self, left: usize) {
        if self.slice == 0 {
            (self.slice, self.ceiling) = crate::decoder::allowance(self.initial - left);
            self.since = left;
        } else if self.slice < self.ceiling {
            self.slice = self.slice.saturating_mul(2).min(self.ceiling);
        }
        self.stop = self.since.saturating_sub(self.slice);
    }

    fn save(&mut self, work: Work, slice: usize) {
        self.heap += work.state.heap.len();
        self.pending += work.suspended + 1;
        self.ready.push_back(Saved { work, slice });
    }

    // Charge the visible prefix, undo suffix and shifting the live
    // stack. The parked job shares the same resource limits as its peers.
    pub fn charge(
        &self,
        state: &State,
        stack: &[Frame],
        suspended: usize,
        left: &mut usize,
    ) -> bool {
        let Some((branch, ..)) = stack.first() else {
            return true;
        };
        let (cells, copy) = match branch {
            Branch::Mark {
                heap,
                edits,
                indices,
                returned,
                calls,
                proofs,
                ..
            } => {
                let changes = state.changes().1.len() - edits;
                (*heap, heap + changes + indices + returned + calls + proofs)
            }
            Branch::Alignment(original) => (original.heap.len(), 0),
        };
        if !super::within_limits(
            self.heap + state.heap.len() + cells,
            self.pending + suspended + 1,
        ) {
            return false;
        }
        *left = left.saturating_sub(stack.len() + copy);
        *left > 0
    }

    pub fn park(&mut self, mut work: Work) {
        if !work.stack.is_empty() {
            let (mark, choice, i, _) = work.stack.remove(0);
            let suspended = match &choice {
                Choice::Clause { rules, .. } | Choice::Evidence { rules, .. } => rules.len() - i,
                _ => 1,
            };
            work.suspended -= suspended;
            let state = mark.fork(&work.state);
            // Deeper marks and their readers still refer to the original
            // edit offsets. Release the trail once none of them remain.
            if work.stack.is_empty() {
                work.state.history = History::Idle;
                work.watched = Watch::default();
            }
            self.save(
                Work {
                    state,
                    next: Some((choice, i)),
                    suspended,
                    ..Work::default()
                },
                self.slice,
            );
        }
        self.save(work, self.slice.saturating_mul(2));
    }

    pub fn next(&mut self, left: usize) -> Option<Work> {
        let Saved { work, slice } = self.ready.pop_front()?;
        self.heap -= work.state.heap.len();
        self.pending -= work.suspended + 1;
        self.slice = slice;
        self.since = left;
        self.stop = left.saturating_sub(slice);
        Some(work)
    }
}

impl Branch {
    // Equivalent to restoring this mark in a clone. Copy only the visible
    // prefix and undo writes to its cells. There is no enclosing mark in
    // the new subtree, so it starts with a fresh trail and reader table.
    fn fork(self, s: &State) -> State {
        let Self::Mark {
            heap,
            edits,
            indices,
            returned,
            calls,
            proofs,
            pending_proofs,
            goals,
            delayed,
            changed,
            ..
        } = self
        else {
            let Self::Alignment(original) = self else {
                unreachable!()
            };
            return *original;
        };
        let changes = &s.changes().1[edits..];
        let mut prefix = s.heap[..heap].to_vec();
        for (id, old) in changes.iter().rev() {
            if *id < heap {
                prefix[*id] = old.clone();
            }
        }
        State {
            heap: prefix,
            indices: s.indices[..indices].to_vec(),
            returned: s.returned[..returned].to_vec(),
            calls: s.calls[..calls].to_vec(),
            proofs: s.proofs[..proofs].to_vec(),
            plans: None,
            history: History::Idle,
            goals,
            delayed,
            changed,
            pending_proofs,
            reconstruct: s.reconstruct,
        }
    }
}

#[test]
fn detaching_an_outer_choice_preserves_inner_restores() {
    use super::Term;
    let mut state = State::default();
    let x = state.push(Term::Free);
    let root = Branch::save(&mut state);
    state.replace(x, Term::Pending);
    let y = state.push(Term::Free);
    let inner = Branch::save(&mut state);
    state.replace(x, Term::Link(y));
    state.replace(y, Term::Pending);
    let prefix = root.fork(&state);
    assert!(prefix.free(x));
    assert_eq!(prefix.heap.len(), 1);
    assert!(matches!(state.heap[x], Term::Link(i) if i==y));
    inner.restore(&mut state);
    assert!(matches!(state.heap[x], Term::Pending));
    assert!(state.free(y));
}

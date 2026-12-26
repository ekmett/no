//! Only the restored heap may be used by the solver.
use super::super::{builtin, Id, Program, State, Term};

// Record only immutable clause slots, after any query plan has been
// applied. Unification writes free roots. Callback expansion writes an
// Apply or a link to one, and the input guard rewrite writes INPUT_DOMAIN
// or a link to it. Neither can overwrite another call or an atom: a
// recorded slot is itself a root, even when links point to it. Argument
// IDs stay fixed as their targets change.
#[derive(Clone, Copy)]
pub(in crate::solver) struct Template {
    slot: Id,
    base: Id,
    rule: usize,
}

impl Template {
    pub(in crate::solver) fn record(
        records: &mut Vec<Self>,
        term: &Term,
        slot: Id,
        base: Id,
        rule: usize,
    ) {
        // Even a heap of empty slots could no longer fit past this point.
        if slot < super::limit() / size_of::<Term>()
            && matches!(term, Term::Atom(..) | Term::Call(..))
            && !matches!(term, Term::Call(name, _) if name == builtin::INPUT_DOMAIN)
            && payload(term) > size_of::<Self>()
        {
            records.push(Self { slot, base, rule });
        }
    }

    fn restore(&self, prog: &Program) -> Term {
        prog.clauses[self.rule].nodes[self.slot - self.base].shift(self.base)
    }
}

// Charge only initialized elements. Keep the layout query on the
// sized element type so this works on backends without slice layout.
fn copied_bytes<T>(xs: &[T]) -> usize {
    xs.len().saturating_mul(size_of::<T>())
}

fn payload(term: &Term) -> usize {
    match term {
        Term::Call(name, args) => name.len() + copied_bytes(args),
        Term::Apply(_, args) | Term::Scalar(_, args) => copied_bytes(args),
        Term::Atom(_, name) => name.len(),
        Term::Forced(info) => info.bytes(),
        Term::Free
        | Term::Link(_)
        | Term::Num(_)
        | Term::Integer(_)
        | Term::Pending
        | Term::Nil(_)
        | Term::Cons(..)
        | Term::Define(..)
        | Term::Dictionary(_)
        | Term::Calculate(..) => 0,
    }
}

// Heap slots from clause entries are appended in order. Use exactly
// the same traversal to charge a snapshot and to make its private copy.
fn slots(state: &State) -> impl Iterator<Item = Option<&Term>> {
    let mut templates = state.templates().iter().peekable();
    state.heap.iter().enumerate().map(move |(i, t)| {
        if templates.next_if(|x| x.slot == i).is_some() {
            None
        } else {
            Some(t)
        }
    })
}

// Empty template slots are internal to this type. In particular the
// enclosing cache cannot pass a partial heap to Choice::resume.
pub(super) struct Snapshot(State);

impl Snapshot {
    // State::clone copies only initialized elements. Plans are already held
    // by the query, and a Word refers to the same walk's integer pool.
    pub(super) fn remaining(state: &State, left: usize) -> Option<usize> {
        let State {
            plans: _,
            returned,
            pending_proofs,
            heap,
            history: _,
            indices,
            goals,
            delayed,
            changed: _,
            calls,
            proofs,
            reconstruct: _,
        } = state;
        let mut left = left.checked_sub(
            super::super::pending_bytes(pending_proofs)
                + copied_bytes(returned)
                + copied_bytes(heap)
                + copied_bytes(indices)
                + copied_bytes(goals)
                + copied_bytes(delayed)
                + copied_bytes(calls)
                + copied_bytes(proofs)
                + copied_bytes(state.templates()),
        )?;
        for term in slots(state).flatten() {
            left = left.checked_sub(payload(term))?;
        }
        for proof in proofs {
            left = left.checked_sub(proof.name.len() + copied_bytes(&proof.args))?;
        }
        Some(left)
    }

    pub(super) fn save(state: &State, prog: &Program) -> Self {
        if state.templates().is_empty() {
            return Self(state.clone());
        }
        for t in state.templates() {
            debug_assert!(state.heap[t.slot] == t.restore(prog));
        }
        Self(State {
            heap: slots(state)
                .map(|t| t.cloned().unwrap_or(Term::Free))
                .collect(),
            history: state.history.clone(),
            plans: state.plans.clone(),
            pending_proofs: state.pending_proofs.clone(),
            indices: state.indices.clone(),
            goals: state.goals.clone(),
            delayed: state.delayed.clone(),
            calls: state.calls.clone(),
            proofs: state.proofs.clone(),
            changed: state.changed,
            reconstruct: state.reconstruct,
            returned: state.returned.clone(),
        })
    }
    pub(super) fn restore(&self, prog: &Program) -> State {
        let mut state = self.0.clone();
        if let super::super::History::Templates(templates) = &state.history {
            for t in templates {
                state.heap[t.slot] = t.restore(prog);
            }
        }
        state
    }
}

#[test]
fn shifted_templates_and_rewritten_slots_round_trip() {
    use super::super::{zero, Clause, Goal, HeadIndex, Pool, Step};
    let mut prog = Program::default();
    prog.clauses.push(Clause {
        label: "r".into(),
        constructor: None,
        spine: vec![],
        name: "f".into(),
        head: vec![],
        indices: vec![(0, HeadIndex::NatType)],
        returned: Vec::new(),
        body: vec![],
        nodes: vec![
            Term::Atom(0, "n".repeat(8192)),
            Term::Free,
            Term::Num(zero()),
            Term::Call("$values".into(), vec![1; 2048]),
            Term::Apply(3, vec![2; 8]),
            Term::Call(builtin::INPUT_DOMAIN.into(), vec![0, 1]),
            Term::Link(4),
            Term::Link(5),
        ],
        line: 1,
    });
    let mut s = State::default();
    let mut p = Pool::new();
    super::Cache::new(true).track(&mut s);
    for _ in 0..2 {
        let base = s.heap.len();
        s.enter_rule(&prog, 0, &[], 0);
        assert!(matches!(
            s.structural_equal(base + 1, base + 2, &mut p),
            Step::Done
        ));
        // Expand each through an indirect link, then at the original slot.
        for i in [6, 7, 4, 5] {
            assert!(matches!(
                s.call(Goal::Run(base + i), &prog, &mut p, true, None),
                Step::Done
            ));
        }
        // The whole snapshot fits in less than the unshared payload alone.
        let payloads = s.heap.iter().map(payload).sum();
        assert!(Snapshot::remaining(&s, payloads).is_some());
        let snapshot = Snapshot::save(&s, &prog);
        let restored = snapshot.restore(&prog);
        assert!(restored.heap == s.heap);

        s = restored;
    }
}

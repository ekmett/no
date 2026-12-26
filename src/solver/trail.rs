//! Ordinary depth-first search owns one mutable branch. Decoder snapshots
//! have a different lifetime, and never share this undo log.
use super::{checkpoint, Goal, Id, State, Term};

#[derive(Clone, Default)]
pub(super) enum History {
    #[default]
    Idle,
    Templates(Vec<checkpoint::Template>),
    Search(Box<Trail>),
}

#[derive(Clone, Default)]
pub(super) struct Trail {
    boundary: usize,
    edits: Vec<(Id, Term)>,
}

impl State {
    pub(super) fn changes(&self) -> (usize, &[(Id, Term)]) {
        match &self.history {
            History::Search(log) => (log.boundary, &log.edits),
            _ => (0, &[]),
        }
    }
    pub(super) fn templates(&self) -> &[checkpoint::Template] {
        match &self.history {
            History::Templates(ts) => ts,
            _ => &[],
        }
    }

    // Only mutations below the newest boundary survive a truncation.
    pub(super) fn replace(&mut self, id: Id, term: Term) {
        let previous = std::mem::replace(&mut self.heap[id], term);
        if let History::Search(log) = &mut self.history {
            if id < log.boundary {
                log.edits.push((id, previous));
                #[cfg(all(test, feature = "bench"))]
                super::snapshots::update(|t| {
                    t.edits += 1;
                    t.peak_edits = t.peak_edits.max(log.edits.len());
                });
            }
        }
    }
}

pub(super) enum Branch {
    // A pending root alignment can replace and resize the original query.
    Alignment(Box<State>),
    Mark {
        boundary: usize,
        edits: usize,
        heap: usize,
        indices: usize,
        returned: usize,
        calls: usize,
        proofs: usize,
        pending_proofs: Option<std::sync::Arc<[usize]>>,
        goals: Vec<Goal>,
        delayed: Vec<Goal>,
        changed: bool,
    },
}

impl Branch {
    pub fn save(s: &mut State) -> Self {
        #[cfg(all(test, feature = "bench"))]
        super::snapshots::update(|t| {
            t.saved_goals += s.goals.len() + s.delayed.len();
            if s.plans.is_some() {
                t.alignment_slots += s.heap.len();
            }
        });
        if s.plans.is_some() {
            Self::Alignment(Box::new(s.clone()))
        } else {
            if matches!(s.history, History::Idle) {
                s.history = History::Search(Box::default());
            }
            let History::Search(log) = &mut s.history else {
                unreachable!()
            };
            let heap = s.heap.len();
            Self::Mark {
                boundary: std::mem::replace(&mut log.boundary, heap),
                edits: log.edits.len(),
                heap,
                indices: s.indices.len(),
                returned: s.returned.len(),
                calls: s.calls.len(),
                proofs: s.proofs.len(),
                pending_proofs: s.pending_proofs.clone(),
                goals: s.goals.clone(),
                delayed: s.delayed.clone(),
                changed: s.changed,
            }
        }
    }

    pub fn restore(self, s: &mut State) {
        #[cfg(all(test, feature = "bench"))]
        super::snapshots::update(|t| t.resumed += 1);
        match self {
            Self::Alignment(original) => *s = *original,
            Self::Mark {
                boundary,
                edits,
                heap,
                indices,
                returned,
                calls,
                proofs,
                pending_proofs,
                goals,
                delayed,
                changed,
            } => {
                let History::Search(log) = &mut s.history else {
                    unreachable!()
                };
                for (id, term) in log.edits.drain(edits..).rev() {
                    s.heap[id] = term;
                }
                log.boundary = boundary;
                s.heap.truncate(heap);
                s.indices.truncate(indices);
                s.returned.truncate(returned);
                s.calls.truncate(calls);
                s.proofs.truncate(proofs);
                s.pending_proofs = pending_proofs;
                s.goals = goals;
                s.delayed = delayed;
                s.changed = changed;
            }
        }
    }
}

#[test]
fn nested_marks_restore_each_version_and_discard_local_slots() {
    let mut s = State::default();
    let x = s.push(Term::Free);
    let outer = Branch::save(&mut s);
    let y = s.push(Term::Free);
    s.replace(x, Term::Link(y));
    let inner = Branch::save(&mut s);
    s.replace(x, Term::Pending);
    s.replace(x, Term::Free);
    s.replace(y, Term::Pending);
    inner.restore(&mut s);
    assert!(matches!(s.heap[x], Term::Link(id) if id == y));
    assert!(s.free(y));
    s.replace(x, Term::Pending);
    outer.restore(&mut s);
    assert!(s.heap.len() == 1 && s.free(x));
}

#[test]
fn each_alignment_starts_from_the_unexpanded_query() {
    use crate::{discovery, lf::Kernel, solver};

    let mut parser = discovery::parser(
        "box : type\n\
        pack : {0 i : nat} -> nat -> box\n\
        maker : type = nat -> box\n\
        p : {0 a : type} -> a -> nat -> type\n\
        wrong : p {maker} (pack {4}) 0\n\
        item : p {box} (pack {1} 3) 1\n\
        function : p {maker} (pack {3}) 2\n\
        %query all p (pack 3) _",
    )
    .unwrap();
    let mut kernel = Kernel::new(1_000_000);
    parser.run(&mut kernel, false).unwrap();
    let program = parser.into_program().0;
    let query = &program.queries[0];
    assert!(query.plans().is_some());
    let answers = solver::solve(
        &program,
        query,
        &mut kernel.pool().clone(),
        false,
        solver::Output::Search(&mut kernel),
        &mut 10_000,
    )
    .unwrap();
    let mut tags: Vec<_> = answers
        .lines()
        .map(|line| line.split_whitespace().last().unwrap())
        .collect();
    tags.sort_unstable();
    assert_eq!(tags, ["1", "2"]);
}

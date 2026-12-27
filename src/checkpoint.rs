//! Checkpoints for one immutable query, program, reconstruction mode and
//! integer pool. Randomness, frontier mass and step limits belong to the
//! caller. A path key consists of semantic choices, independent of its bits.
use super::{Candidates, Decoder, Id, Pool, Program, State};
#[path = "checkpoint/snapshot.rs"]
mod snapshot;
use snapshot::Snapshot;
pub(super) use snapshot::Template;
use std::collections::HashMap;

fn limit() -> usize {
    (1 << 19) * size_of::<usize>()
}

pub(super) enum Choice {
    Evidence {
        wire: Id,
        rules: Vec<usize>,
        pending: Option<std::sync::Arc<[usize]>>,
        depth: usize,
    },
    Constructor {
        wire: Id,
        rules: Vec<usize>,
    },
    Clause {
        goal: Id,
        args: Vec<Id>,
        rules: Vec<usize>,
    },
    Value {
        wire: Id,
        values: Candidates,
        lookup: Option<(Id, Vec<Id>)>,
    },
}
impl Choice {
    fn select(&self, prog: &Program, d: &mut Decoder, p: &mut Pool) -> Option<usize> {
        match self {
            Self::Constructor { rules, .. } => d.uniform(rules.len(), p),
            Self::Clause { rules, .. } | Self::Evidence { rules, .. } => {
                d.select(rules.len(), p, |i, _| prog.clauses[rules[i]].label.clone())
            }
            Self::Value { values, .. } => d.select(values.len(), p, |i, pool| {
                // The weight label is the value resume will assign. Only
                // its text escapes, so discard any temporary wide integer.
                let mark = pool.mark();
                let value = values.value(i, pool);
                let label = pool.show(value);
                pool.rewind(mark);
                label
            }),
        }
    }
    pub(super) fn resume(&self, prog: &Program, p: &mut Pool, state: &mut State, index: usize) {
        match self {
            Self::Evidence {
                wire,
                rules,
                pending,
                depth,
            } => {
                let rule = rules[index];
                if pending
                    .as_ref()
                    .is_some_and(|pending| pending.binary_search(&rule).is_ok())
                {
                    // Report this paid address as unresolved evidence.
                    // A later sibling resumes from before this assignment.
                    state.goals.push(super::Goal::Unresolved);
                    return;
                }
                let clause = &prog.clauses[rule];
                // Record the same selected proof and source line as an
                // ordinary premise. The parent keeps its value slot.
                let goal = state.push(super::Term::Call(clause.name.clone(), Vec::new()));
                if clause.spine.is_empty() {
                    state.assign_constructor(
                        *wire,
                        clause.constructor.as_ref().unwrap(),
                        Vec::new(),
                    );
                } else {
                    // Ordinary premise choices must fill the proof before
                    // its value can be linked into the parent's argument.
                    state.pending_proofs = pending.clone();
                    state
                        .goals
                        .push(super::Goal::ProofValue(*wire, state.proofs.len(), *depth));
                }
                state.enter_rule(prog, rule, &[], goal);
            }
            Self::Constructor { wire, rules } => {
                let rule = rules[index];
                let clause = &prog.clauses[rule];
                state.assign_constructor(*wire, clause.constructor.as_ref().unwrap(), Vec::new());
                if !clause.head.is_empty() {
                    state.goals.push(super::Goal::Subject(*wire, rule, true));
                }
            }
            Self::Clause { goal, args, rules } => state.enter_rule(prog, rules[index], args, *goal),
            Self::Value {
                wire,
                values,
                lookup,
            } => state.assign_choice(*wire, values.value(index, p), lookup.as_ref()),
        }
    }
    // Choices move into the cache, including unused vector capacity.
    fn bytes(&self) -> usize {
        fn reserved<T>(xs: &Vec<T>) -> usize {
            xs.capacity() * size_of::<T>()
        }
        match self {
            Self::Constructor { rules, .. } => reserved(rules),
            Self::Evidence { rules, pending, .. } => {
                reserved(rules) + super::pending_bytes(pending)
            }
            Self::Clause { args, rules, .. } => reserved(args) + reserved(rules),
            Self::Value { values, lookup, .. } => {
                let candidates = match values {
                    Candidates::Offsets(_, xs) => reserved(xs),
                    Candidates::Roots(xs) => reserved(xs),
                    Candidates::Runs(runs) => runs.cost() * size_of::<usize>(),
                    Candidates::Tied(groups) => reserved(groups),
                };
                candidates + lookup.as_ref().map_or(0, |(_, xs)| reserved(xs))
            }
        }
    }
}

struct Saved {
    // One word, included in remaining() via size_of::<Saved>().
    effort: usize,
    snapshot: Snapshot,
    choice: Choice,
    children: HashMap<usize, usize>,
}
pub struct Cache {
    pub(super) db: Option<super::db::Db>,
    nodes: Vec<Saved>,
    parent: Option<(usize, usize)>,
    pub hits: usize,
    left: usize,
}
impl Cache {
    pub fn new(enabled: bool) -> Self {
        Self {
            db: enabled.then(super::db::Db::default),
            nodes: Vec::new(),
            parent: None,
            hits: 0,
            left: if enabled { limit() } else { 0 },
        }
    }
    pub(super) fn track(&self, state: &mut State) {
        if self.left == 0 {
            state.history = super::History::Idle;
        } else if !matches!(state.history, super::History::Templates(_)) {
            state.history = super::History::Templates(Vec::new());
        }
    }
    pub fn counts(&self) -> (usize, usize, usize) {
        self.db
            .as_ref()
            .map_or((0, 0, 0), |db| (db.hits, db.checked, db.backdated))
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    // Decode through memoized decisions, copying only the last state.
    pub(super) fn start(
        &mut self,
        prog: &Program,
        p: &mut Pool,
        d: &mut Decoder,
        left: &mut usize,
    ) -> Option<State> {
        let mut id = 0;
        self.parent = None;
        loop {
            let entry = self.nodes.get(id)?;
            self.hits += 1;
            let i = entry.choice.select(prog, d, p)?;
            if let Some(&child) = entry.children.get(&i) {
                d.advance();
                id = child;
            } else {
                let mut state = entry.snapshot.restore(prog);
                entry.choice.resume(prog, p, &mut state, i);
                self.parent = Some((id, i));
                d.resume(left, entry.effort);
                return Some(state);
            }
        }
    }
    // Preflight fixed costs before inspecting nested allocations. Over
    // the walk, successful scans pay for every slot they visit and at
    // most one failing scan can spend the remaining allowance.
    // Include spare node slots. Each non-root node adds one child edge.
    // Allow six pairs per node for sparse buckets and control bytes.
    // HashMap layout and allocator rounding make this an estimate.
    fn remaining(&self, state: &State, choice: &Choice) -> Option<(usize, usize)> {
        let mut left = self.left.checked_sub(6 * size_of::<(usize, usize)>())?;
        let extra = if self.nodes.len() == self.nodes.capacity() {
            self.nodes.len().max(1)
        } else {
            0
        };
        left = left.checked_sub(extra * size_of::<Saved>())?;
        Some((
            Snapshot::remaining(state, left.checked_sub(choice.bytes())?)?,
            extra,
        ))
    }

    pub(super) fn choose(
        &mut self,
        prog: &Program,
        p: &mut Pool,
        d: &mut Decoder,
        state: &mut State,
        choice: Choice,
        fuel: &mut usize,
    ) -> bool {
        let selected = choice.select(prog, d, p);
        // A singleton subject can only resume deterministically.
        let forced = match &choice {
            Choice::Constructor { rules, .. } | Choice::Evidence { rules, .. } => rules.len() == 1,
            Choice::Clause { rules, .. } => d.ordinary() && rules.len() == 1,
            Choice::Value { values, .. } => d.ordinary() && values.len() == 1,
        };
        if forced {
            choice.resume(prog, p, state, 0);
            return true;
        }
        let effort = d.checkpoint(fuel);
        if let Some((left, extra)) = self.remaining(state, &choice) {
            self.left = left;
            self.nodes.reserve_exact(extra);
            let id = self.nodes.len();
            if let Some((parent, i)) = self.parent {
                self.nodes[parent].children.insert(i, id);
            }
            let snapshot = Snapshot::save(state, prog);
            if let Some(i) = selected {
                self.parent = Some((id, i));
                choice.resume(prog, p, state, i);
            }
            self.nodes.push(Saved {
                effort,
                snapshot,
                choice,
                children: HashMap::new(),
            });
        } else {
            // Do not attach a descendant by skipping an uncached edge.
            self.left = 0;
            state.history = super::History::Idle;
            if let Some(i) = selected {
                choice.resume(prog, p, state, i);
            }
        }
        selected.is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decoder::{explore, Mode, Walk};
    use crate::frontend::{Argument, Term};
    use crate::number::zero;

    fn address(bits: &str) -> Walk {
        Walk {
            mode: Mode::Address(bits.into()),
            finite: false,
            weights: HashMap::new(),
            seed: 0,
            adaptive: false,
            mutate: false,
            log: false,
            cold: false,
        }
    }

    #[test]
    fn resume_after_callback_expansion_matches_cold_prefixes() {
        use crate::{discovery, lf::Kernel, solver};

        // Each F application is rewritten in place. The enclosing term
        // keeps its original repeated ports through two clause choices,
        // a rejecting guard and, on surviving branches, a value choice.
        let mut parser = discovery::parser(
            "%rule a : bit 0 0 0 0\n\
            %rule b : bit 1 1 1 1\n\
            %rule step : F X X X X -> F Y Y Y Y -> between 1 2 Z ->
              X != Y -> pick F (ports X Y Z X Y Z)\n\
            %rule outer : pick bit T -> out T\n\
            %query all out _",
        )
        .unwrap();
        let mut kernel = Kernel::new(1_000_000);
        parser.run(&mut kernel, false).unwrap();
        let program = parser.into_program().0;
        let query = &program.queries[0];
        let mut pool = kernel.pool().clone();
        let mut cache = Cache::new(true);
        // Visit each prefix before its extensions, including pending
        // decisions. Compare the paid interval as well as the answer.
        for n in 1..16 {
            let walk = address(&format!("{n:b}")[1..]);
            let mut fresh = kernel.pool().clone();
            let mut probe = |cache: &mut Cache, pool: &mut Pool| {
                explore(&walk, pool, 10_000, true, None, |d, p, left| {
                    solver::probe(
                        &program,
                        query,
                        p,
                        d,
                        cache,
                        left,
                        solver::Output::Search(&mut kernel),
                    )
                })
                .unwrap()
            };
            let cold = probe(&mut Cache::new(false), &mut fresh);
            assert_eq!(probe(&mut cache, &mut pool), cold);
        }
        assert!(cache.hits > 0);
    }

    #[test]
    fn oversized_edge_still_decodes_and_blocks_descendants() {
        let walk = address("101");
        let program = Program::default();
        for case in 0..7 {
            let mut cache = Cache::new(true);
            cache.left = 4096;
            explore(&walk, &mut Pool::new(), 100, false, None, |d, p, _| {
                let mut large = State::default();
                let mut offsets = vec![0, 1];
                match case {
                    0 => large.heap.push(Term::Call("x".repeat(8192), vec![])),
                    1 => large.heap.push(Term::Apply(0, vec![0; 2048])),
                    2 => large.heap.push(Term::Atom(0, "x".repeat(8192))),
                    3 => large.proofs.push(super::super::Instance {
                        goal: 0,
                        name: "intro".into(),
                        args: vec![Argument::Decide; 2048],
                    }),
                    4 => offsets.reserve(2048),
                    5 => large.proofs.push(super::super::Instance {
                        goal: 0,
                        name: "p".repeat(8192),
                        args: vec![],
                    }),
                    _ => large.heap.push(Term::Call("f".into(), vec![0; 2048])),
                }
                for (mut state, xs, expected) in [
                    (State::default(), vec![0, 1], 1),
                    (large, offsets, 0),
                    (State::default(), vec![0, 1], 1),
                ] {
                    let choice = Choice::Value {
                        wire: 0,
                        values: Candidates::Offsets(zero(), xs),
                        lookup: None,
                    };
                    assert!(cache.choose(&program, p, d, &mut state, choice, &mut 0));
                    let Some(Term::Num(n)) = state.heap.last() else {
                        panic!()
                    };
                    assert_eq!(n.index_value(), Some(expected));
                }
                Ok(String::new())
            })
            .unwrap();
            assert_eq!(cache.len(), 1, "case {case}");
            assert!(cache.nodes[0].children.is_empty());
        }
    }
}

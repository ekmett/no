//! Checkpoints for one immutable query, program, reconstruction mode and
//! integer pool. Randomness, frontier mass and step limits belong to the
//! caller. A path key consists of semantic choices, independent of its bits.
use super::{Candidates, Decoder, HeadIndex, Id, Pool, Program, State};
use std::collections::HashMap;

pub(super) enum Choice {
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
            Self::Clause { rules, .. } => {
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
    fn resume(&self, prog: &Program, p: &mut Pool, state: &mut State, index: usize) {
        match self {
            Self::Clause { goal, args, rules } => {
                state.enter(&prog.clauses[rules[index]], args, *goal)
            }
            Self::Value {
                wire,
                values,
                lookup,
            } => state.assign_choice(*wire, values.value(index, p), lookup.as_ref()),
        }
    }
    fn cost(&self) -> usize {
        match self {
            Self::Clause { args, rules, .. } => args.len() + rules.len(),
            Self::Value { values, lookup, .. } => {
                values.cost() + lookup.as_ref().map_or(0, |(_, xs)| xs.len())
            }
        }
    }
}

struct Saved {
    state: State,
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
            left: if enabled { 1 << 19 } else { 0 },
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
    pub(super) fn start(&mut self, prog: &Program, p: &mut Pool, d: &mut Decoder) -> Option<State> {
        let mut id = 0;
        self.parent = None;
        loop {
            let entry = self.nodes.get(id)?;
            self.hits += 1;
            let i = entry.choice.select(prog, d, p)?;
            if let Some(&child) = entry.children.get(&i) {
                id = child;
            } else {
                let mut state = entry.state.clone();
                entry.choice.resume(prog, p, &mut state, i);
                self.parent = Some((id, i));
                return Some(state);
            }
        }
    }
    pub(super) fn choose(
        &mut self,
        prog: &Program,
        p: &mut Pool,
        d: &mut Decoder,
        state: &mut State,
        choice: Choice,
    ) -> bool {
        let selected = choice.select(prog, d, p);
        // Limit retained work in approximate words. Falling off this
        // budget changes only retention. No branch disappears.
        let cost = 32
            + choice.cost()
            + state.heap.len() * 8
            + state.indices.len() * size_of::<(Id, HeadIndex)>() / size_of::<usize>()
            + state.goals.len() * 3
            + state.delayed.len() * 3
            + state.calls.len() * 2
            + state.proofs.len() * 8;
        if self.left >= cost {
            self.left -= cost;
            let id = self.nodes.len();
            if let Some((parent, i)) = self.parent {
                self.nodes[parent].children.insert(i, id);
            }
            let saved = state.clone();
            if let Some(i) = selected {
                self.parent = Some((id, i));
                choice.resume(prog, p, state, i);
            }
            self.nodes.push(Saved {
                state: saved,
                choice,
                children: HashMap::new(),
            });
        } else {
            // Do not attach a descendant by skipping an uncached edge.
            self.left = 0;
            if let Some(i) = selected {
                choice.resume(prog, p, state, i);
            }
        }
        selected.is_some()
    }
}

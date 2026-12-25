//! Exact integer replay. In gate order, each reconstructed value stays
//! available until both its last read and its turn in declaration order.
//! Retained variables and constants already have durable storage.
#[cfg(test)]
use super::slot_tests::Access;
use super::{Element, Field, Layout, Tape, NONE, RADIX, ZERO};

type Observer<'a> = &'a mut dyn FnMut(usize, &[u64]);

pub(crate) struct Boundary<'a> {
    tape: Tape<'a>,
    compact: Vec<u64>,
    slots: Vec<u16>,
    peak: usize,
    #[cfg(test)]
    reads: Option<&'a std::cell::RefCell<super::Reads>>,
}

/// Only the input grammar and supplied limbs have been checked. The
/// inner boundary must not escape until all exact gates have succeeded.
pub(crate) struct Pending<'a>(Boundary<'a>);

impl<'a> Pending<'a> {
    pub(super) fn new(tape: Tape<'a>, compact: Vec<u64>) -> Result<Self, String> {
        if compact.len() != tape.supplied * (tape.graph.bits / 16)
            || compact.iter().any(|&v| v >= RADIX)
        {
            return Err("invalid compact values".into());
        }
        let (slots, peak) = tape.exact_slots();
        Ok(Self(Boundary {
            tape,
            compact,
            slots,
            peak,
            #[cfg(test)]
            reads: None,
        }))
    }

    #[cfg(test)]
    pub(crate) fn observe(&mut self, log: &'a std::cell::RefCell<super::Reads>) {
        let mut counts = log.borrow_mut();
        counts.supplied = self.0.compact.len() / (self.0.tape.graph.bits / 16);
        counts.peak = self.0.peak;
        counts.slots = self
            .0
            .slots
            .iter()
            .map(|&i| {
                if i == NONE {
                    self.0.peak
                } else {
                    usize::from(i)
                }
            })
            .collect();
        self.0.reads = Some(log);
    }

    #[cfg(test)]
    pub(crate) fn hashed(&self, id: usize, bytes: u64) {
        if let Some(log) = self.0.reads {
            let mut counts = log.borrow_mut();
            counts.hashed.push(id);
            counts.hash_bytes = bytes;
        }
    }

    pub fn tape(&self) -> &Tape<'a> {
        &self.0.tape
    }

    pub fn validate(self, observer: Option<Observer<'_>>) -> Result<Boundary<'a>, String> {
        self.0.walk::<true>(observer)?;
        Ok(self.0)
    }

    pub fn peak_words(&self) -> usize {
        self.0.peak_words()
    }
    pub fn index_bytes(&self) -> usize {
        self.0.index_bytes()
    }

    pub fn checked_inputs(self, emit: Observer<'_>) -> Result<(Tape<'a>, Vec<u64>), String> {
        self.0.collect::<true>(Some(emit))
    }

    /// Visit each active row immediately after its gate, before any
    /// subsequent gate can reuse these exact slots. The two observers
    /// have no control over validation. Discard their outputs on error.
    pub fn checked_rows(
        &self,
        f: &Field,
        layout: Layout,
        mut emit: impl FnMut(usize, &[u64]),
        push: &mut dyn FnMut([Element; 5]),
    ) -> Result<usize, String> {
        let tape = &self.0.tape;
        let mut live = vec![(NONE, ZERO); tape.live_slots()];
        let mut count = 0;
        self.0.walk_rows::<true>(Some(&mut emit), |i, replay| {
            if let Some(row) = tape.step(layout, i).row {
                #[cfg(test)]
                self.0.trace(Access::Row(i));
                push(f.gather(row, |id| {
                    let slot = usize::from(tape.wires[id].slot);
                    let (owner, value) = &mut live[slot];
                    let miss = usize::from(*owner) != id;
                    #[cfg(test)]
                    self.0.trace(Access::Field { id, slot, miss });
                    if miss {
                        *owner = id as u16;
                        *value = f.project(replay.word(id));
                        count += 1;
                        #[cfg(test)]
                        if let Some(log) = self.0.reads {
                            log.borrow_mut().projections.push(id);
                        }
                    }
                    *value
                }));
            }
        })?;
        Ok(count)
    }
}

impl<'a> Boundary<'a> {
    /// The prover collects the nonlinear cuts during its commitment walk.
    /// A verifier can keep just the transmitted words and replay scratch.
    pub fn into_tape(self, emit: Option<Observer<'_>>) -> (Tape<'a>, Vec<u64>) {
        self.collect::<false>(emit).expect("validated definitions")
    }

    fn collect<const CHECK: bool>(
        self,
        mut emit: Option<Observer<'_>>,
    ) -> Result<(Tape<'a>, Vec<u64>), String> {
        if self.tape.supplied == self.tape.slots {
            if CHECK || emit.is_some() {
                self.walk::<CHECK>(emit)?;
            }
            return Ok((self.tape, self.compact));
        }
        let mut inputs = Vec::with_capacity(self.tape.slots * (self.tape.graph.bits / 16));
        inputs.extend_from_slice(&self.compact);
        self.walk::<CHECK>(Some(|id, word: &[u64]| {
            if let Some(emit) = &mut emit {
                emit(id, word);
            }
            if self.tape.generated(id) && self.tape.retained(id) {
                inputs.extend_from_slice(word);
            }
        }))?;
        Ok((self.tape, inputs))
    }

    pub fn into_recipe(self) -> Tape<'a> {
        self.tape
    }

    pub fn tape(&self) -> &Tape<'a> {
        &self.tape
    }
    pub fn peak_words(&self) -> usize {
        self.peak
    }
    pub fn index_bytes(&self) -> usize {
        self.slots.capacity() * size_of::<u16>()
    }

    #[cfg(test)]
    fn trace(&self, access: Access) {
        if let Some(log) = self.reads {
            if let Some(trace) = &mut log.borrow_mut().cursor {
                trace.push(access);
            }
        }
    }

    fn replay(&self) -> Replay<'_> {
        Replay {
            boundary: self,
            values: vec![0; self.peak * (self.tape.graph.bits / 16)],
        }
    }

    // Both walks emit the entire available prefix before the next gate
    // can recycle a word. Only an already checked boundary can skip tests
    // and stop once all declarations are emitted.
    fn walk<const CHECK: bool>(
        &self,
        observer: Option<impl FnMut(usize, &[u64])>,
    ) -> Result<usize, String> {
        self.walk_rows::<CHECK>(observer, |_, _| {})
    }

    fn walk_rows<const CHECK: bool>(
        &self,
        observer: Option<impl FnMut(usize, &[u64])>,
        mut after_gate: impl FnMut(usize, &Replay<'_>),
    ) -> Result<usize, String> {
        let mut replay = self.replay();
        let mut pending = 0;
        if let Some(mut emit) = observer {
            // As in exact_slots, even the leading durable prefix is
            // released at the first gate. Each blocked declaration then
            // advances the cursor through its defining gate, if needed.
            let mut end = self.tape.graph.gates.len().min(1);
            for (id, wire) in self.tape.wires.iter().enumerate() {
                if self.slots[id] != NONE {
                    end = usize::from(wire.first) + 1;
                }
                while pending < end {
                    if CHECK || self.tape.definition(pending) {
                        replay.step(pending)?;
                        after_gate(pending, &replay);
                    }
                    pending += 1;
                }
                #[cfg(test)]
                self.trace(Access::Emit(id, pending));
                emit(id, replay.word(id));
            }
        }
        if CHECK {
            while pending < self.tape.graph.gates.len() {
                replay.step(pending)?;
                after_gate(pending, &replay);
                pending += 1;
            }
        }
        Ok(pending)
    }

    /// Reuse the checked boundary for a different nonce.
    pub fn visit(&self, mut emit: impl FnMut(&[u64])) {
        self.walk::<false>(Some(|_, word: &[u64]| emit(word)))
            .expect("validated definitions");
    }

    /// Materialize only for explicit column export and the Horner control.
    pub fn materialize(&self) -> Vec<Vec<u64>> {
        let mut words = Vec::with_capacity(self.tape.wires.len());
        self.visit(|w| words.push(w.to_vec()));
        words
    }

    /// The verifier projects checked integers at their gate occurrences.
    /// This does not use the prover's field replay or reverse accumulation.
    pub fn rows<'b>(
        &'b self,
        f: &'b Field,
        layout: Layout,
    ) -> impl Iterator<Item = [Element; 5]> + 'b {
        let mut replay = self.replay();
        self.tape.steps(layout).filter_map(move |step| {
            if self.tape.definition(step.index) {
                replay.step(step.index).expect("validated definition");
            }
            Some(f.gather(step.row?, |id| f.project(replay.word(id))))
        })
    }
}

impl Tape<'_> {
    #[cfg(test)]
    pub(super) fn projected_counts(&self, text: &str) -> Result<[usize; 2], String> {
        let f = Field::select(&[17; 32])?;
        let pending = Tape::compile(self.graph)?.pending(text)?;
        let count = |layout| pending.checked_rows(&f, layout, |_, _| {}, &mut |_| {});
        Ok([count(Layout::Expanded)?, count(Layout::Residual)?])
    }

    /// A wire can have a comparison after its final arithmetic use. The
    /// prover's field coloring does not account for such reads, or for a
    /// blocked hash prefix. Compute the integer coloring independently.
    pub(super) fn exact_slots(&self) -> (Vec<u16>, usize) {
        self.exact_slots_with(|_, _| {})
    }

    pub(super) fn exact_slots_with(
        &self,
        mut retire: impl FnMut(usize, usize),
    ) -> (Vec<u16>, usize) {
        let mut last = vec![NONE; self.wires.len()];
        for (i, g) in self.graph.gates.iter().enumerate() {
            for &id in g.reads() {
                last[id] = i as u16;
            }
        }
        let mut slots = vec![NONE; self.wires.len()];
        let mut free = Vec::new();
        let mut peak = 0;
        let mut next = 0;
        for (i, gate) in self.graph.gates.iter().enumerate() {
            if self.definition(i) {
                slots[gate.reads()[2]] = free.pop().unwrap_or_else(|| {
                    peak += 1;
                    peak - 1
                });
            }
            // Retire values already emitted. Repeated uses free a slot once.
            for &id in gate.reads() {
                if id < next && slots[id] != NONE && usize::from(last[id]) == i {
                    free.push(slots[id]);
                    retire(id, i);
                    last[id] = NONE;
                }
            }
            // Advance through all declarations now available, retiring
            // those whose only remaining observer was the hash.
            while let Some(wire) = self.wires.get(next) {
                if self.generated(next) {
                    if usize::from(wire.first) > i {
                        break;
                    }
                    if usize::from(last[next]) <= i {
                        free.push(slots[next]);
                        retire(next, i);
                    }
                }
                next += 1;
            }
        }
        (slots, usize::from(peak))
    }
}

struct Replay<'b> {
    boundary: &'b Boundary<'b>,
    values: Vec<u64>,
}
impl Replay<'_> {
    fn start(&self, id: usize) -> usize {
        usize::from(self.boundary.slots[id]) * (self.boundary.tape.graph.bits / 16)
    }
    fn word(&self, id: usize) -> &[u64] {
        let b = self.boundary;
        if b.slots[id] == NONE {
            b.tape.input(id, &b.compact)
        } else {
            let first = self.start(id);
            &self.values[first..first + b.tape.graph.bits / 16]
        }
    }
    fn step(&mut self, index: usize) -> Result<(), String> {
        let tape = &self.boundary.tape;
        #[cfg(test)]
        self.boundary.trace(Access::Gate(index));
        if let Some((id, out)) = tape.compact_step(index, |id| {
            #[cfg(test)]
            if let Some(log) = self.boundary.reads {
                log.borrow_mut().loads.push(id);
            }
            #[cfg(test)]
            self.boundary.trace(Access::Read(id));
            self.word(id)
        })? {
            let start = self.start(id);
            let n = tape.graph.bits / 16;
            self.values[start..start + n].copy_from_slice(&out[..n]);
            #[cfg(test)]
            self.boundary.trace(Access::Write(id));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::Tape;
    use crate::Plan;

    #[test]
    fn slot_tags_preserve_shared_reads_and_drop_unused_inputs() {
        let p = Plan::parse("NO-NAT-1 16\nv\nv\nv\nv\nv\nadd 0 1 2\nmul 2 2 3\neq 3 3\nlt 0 3\n")
            .unwrap();
        let tape = Tape::compile(&p).unwrap();
        assert_eq!(tape.projected_counts("$boundary 2 3 99").unwrap(), [4, 2]);
    }

    #[test]
    fn visit_stops_at_the_last_declaration_but_validation_continues() {
        assert!(Plan::parse("NO-NAT-1 16\nv\n").is_err());
        let leading = "eq 1 1\n".repeat(16_382);
        let header = "NO-NAT-1 16\nv\nv\nk 1\n";
        // Block declaration zero until the penultimate gate, and contrast
        // with the same definition immediately available at the first gate.
        for (src, data, visited, values) in [
            (
                format!("{header}{leading}add 1 2 0\neq 0 0\n"),
                "$boundary 3",
                16_383,
                vec![4, 3, 1],
            ),
            (
                format!("{header}add 1 2 0\n{leading}eq 0 0\n"),
                "$boundary 3",
                1,
                vec![4, 3, 1],
            ),
            (
                format!("{header}{leading}"),
                "$boundary 4 3",
                1,
                vec![4, 3, 1],
            ),
        ] {
            let plan = Plan::parse(&src).unwrap();
            let boundary = Tape::compile(&plan).unwrap().decode_boundary(data).unwrap();
            let mut out = Vec::new();
            let mut emit = |i: usize, word: &[u64]| {
                assert_eq!(i, out.len());
                out.push(word[0]);
            };
            assert_eq!(boundary.walk::<false>(Some(&mut emit)), Ok(visited));
            assert_eq!(out, values);
            assert_eq!(
                boundary.walk::<true>(Some(|_, _: &[u64]| ())),
                Ok(plan.gates.len())
            );
        }
    }

    #[test]
    fn any_failed_gate_invalidates_the_observation() {
        for (gates, prefix) in [("lt 1 1\nadd 1 2 0\n", 0), ("add 1 2 0\nlt 1 1\n", 3)] {
            let plan = Plan::parse(&format!("NO-NAT-1 16\nv\nv\nk 1\n{gates}")).unwrap();
            let mut count = 0;
            assert!(Tape::compile(&plan)
                .unwrap()
                .decode_and_visit("$boundary 3", |_, _| count += 1)
                .is_err());
            assert_eq!(count, prefix);
            assert!(Tape::compile(&plan)
                .unwrap()
                .decode_boundary("$boundary 3")
                .is_err());
        }
    }
}

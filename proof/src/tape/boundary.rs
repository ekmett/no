//! Exact integer replay. In gate order, each reconstructed value stays
//! available until both its last read and its turn in declaration order.
//! Retained variables and constants already have durable storage.
use super::{record, Element, Field, Gate, Layout, Tape, NONE, RADIX};

type Observer<'a> = &'a mut dyn FnMut(usize, &[u64]);

pub(crate) struct Boundary<'a> {
    tape: Tape<'a>,
    compact: Vec<u64>,
    slots: Vec<u16>,
    peak: usize,
}

impl<'a> Boundary<'a> {
    pub(super) fn checked(
        tape: Tape<'a>,
        compact: Vec<u64>,
        mut observer: Option<Observer<'_>>,
    ) -> Result<Self, String> {
        if compact.len() != tape.slots * (tape.graph.bits / 16)
            || compact.iter().any(|&v| v >= RADIX)
        {
            return Err("invalid compact values".into());
        }
        let (slots, peak) = tape.exact_slots();
        let boundary = Self {
            tape,
            compact,
            slots,
            peak,
        };
        let mut replay = boundary.replay();
        let mut next = 0;
        for (i, g) in boundary.tape.graph.gates.iter().enumerate() {
            if boundary.tape.definition(i) {
                replay.define(g)?;
            } else if !record::exact_at(g, |id| replay.word(id)) {
                return Err(g.error());
            }
            let Some(emit) = &mut observer else { continue };
            // Match exact_slots: emit this entire declaration prefix before
            // the following gate can recycle any of its completed words.
            while let Some(wire) = boundary.tape.wires.get(next) {
                if wire.input == NONE && usize::from(wire.first) > i {
                    break;
                }
                emit(next, replay.word(next));
                next += 1;
            }
        }
        debug_assert!(observer.is_none() || next == boundary.tape.wires.len());
        Ok(boundary)
    }

    pub fn into_tape(self) -> (Tape<'a>, Vec<u64>) {
        (self.tape, self.compact)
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

    fn replay(&self) -> Replay<'_> {
        Replay {
            boundary: self,
            values: vec![0; self.peak * (self.tape.graph.bits / 16)],
        }
    }

    /// An immutable checked boundary supports arbitrary subsequent nonces.
    /// Emit without waiting for the final gate, including unused input words.
    pub fn visit(&self, mut emit: impl FnMut(&[u64])) {
        let mut replay = self.replay();
        let mut pending = 0;
        for (id, wire) in self.tape.wires.iter().enumerate() {
            if wire.input == NONE {
                while pending <= usize::from(wire.first) {
                    if self.tape.definition(pending) {
                        replay
                            .define(&self.tape.graph.gates[pending])
                            .expect("validated definition");
                    }
                    pending += 1;
                }
            }
            emit(replay.word(id));
        }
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
            if step.definition {
                replay.define(step.gate).expect("validated definition");
            }
            Some(f.gather(step.row?, |id| f.project(replay.word(id))))
        })
    }
}

impl Tape<'_> {
    /// A wire can have a comparison after its final arithmetic use. The
    /// prover's field coloring does not account for such reads, or for a
    /// blocked hash prefix. Compute the integer coloring independently.
    fn exact_slots(&self) -> (Vec<u16>, usize) {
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
                    last[id] = NONE;
                }
            }
            // Advance through all declarations now available, retiring
            // those whose only remaining observer was the hash.
            while let Some(wire) = self.wires.get(next) {
                if wire.input == NONE {
                    if usize::from(wire.first) > i {
                        break;
                    }
                    if usize::from(last[next]) <= i {
                        free.push(slots[next]);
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
    fn define(&mut self, g: &Gate) -> Result<(), String> {
        let ids = g.reads();
        let out = record::arithmetic(
            matches!(g, Gate::Mul(_)),
            self.word(ids[0]),
            self.word(ids[1]),
        )
        .ok_or("overflow reconstructing wire")?;
        let start = self.start(ids[2]);
        let n = self.boundary.tape.graph.bits / 16;
        self.values[start..start + n].copy_from_slice(&out[..n]);
        Ok(())
    }
}

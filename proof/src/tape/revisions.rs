//! Keep the most recent successful assignment for one compiled plan.
//! No field element, weight or commitment is copied across revisions.
use super::{record, Field, Layout, Plan, Tape, TapeInputs, NONE};
use crate::{
    opening::{full_line, integer_hasher, prove_tape, ring_rows},
    Proof,
};

// The first accepted opening establishes one slot per private word.
// Later proposals need slots only for changed values. A slot is local
// to this block, so compact definitions can arrive out of wire order.
#[derive(Default)]
struct Words<T> {
    slots: Vec<u16>,
    tokens: Vec<T>,
    digits: Vec<u64>,
}

impl<T> Words<T> {
    fn slot(&self, id: usize) -> Option<usize> {
        let &i = self.slots.get(id)?;
        (i != NONE).then_some(usize::from(i))
    }

    fn at_slot(&self, slot: usize, width: usize) -> &[u64] {
        let offset = slot * width;
        &self.digits[offset..offset + width]
    }

    fn word(&self, id: usize, width: usize) -> Option<&[u64]> {
        Some(self.at_slot(self.slot(id)?, width))
    }
}

impl Words<Box<[u8]>> {
    // Both changed values and spelling-only edits arrive here after
    // proof success. Keep the exact spelling, including leading zeros
    // or the empty marker for a generated value.
    fn spell(&mut self, slot: usize, text: &str) {
        let owned = &mut self.tokens[slot];
        let bytes = text.as_bytes();
        if owned.len() == bytes.len() {
            owned.copy_from_slice(bytes);
        } else {
            *owned = bytes.into();
        }
    }
}

impl<'a> Words<&'a str> {
    // Tape::compile bounds the number of wires below NONE. A complete
    // input supplies each wire once. Compact definitions write only
    // the omitted results. Empty spelling marks a generated value.
    fn put(&mut self, tape: &Tape<'_>, id: usize, token: &'a str, value: &[u64]) -> usize {
        if self.slots.is_empty() {
            self.slots.resize(tape.wires.len(), NONE);
        }
        debug_assert_eq!(self.slots[id], NONE);
        let index = self.tokens.len();
        if index == self.tokens.capacity() {
            // Slots address all declarations. Only private words need
            // token and limb storage, including generated destinations.
            let private = tape.wires.len() - tape.literals.len() / value.len();
            let more = index.max(4).min(private - index);
            self.tokens.reserve_exact(more);
            self.digits.reserve_exact(more * value.len());
        }
        self.slots[id] = index as u16;
        self.tokens.push(token);
        self.digits.extend_from_slice(value);
        index
    }

    fn publish(self, prior: &mut Words<Box<[u8]>>, width: usize, observe: &mut impl FnMut(Event)) {
        if prior.slots.is_empty() {
            prior.slots = self.slots;
            prior.digits = self.digits;
            prior.tokens = self
                .tokens
                .into_iter()
                .map(|s| s.as_bytes().into())
                .collect();
            observe(Event::Adopt);
            return;
        }
        for (id, slot) in self.slots.into_iter().enumerate() {
            if slot != NONE {
                let old = prior.slot(id).expect("published private wire");
                let new = usize::from(slot);
                prior.spell(old, self.tokens[new]);
                let src = new * width..(new + 1) * width;
                let dst = old * width..(old + 1) * width;
                prior.digits[dst.clone()].copy_from_slice(&self.digits[src.clone()]);
                observe(Event::Copy { id, src, dst });
            }
        }
    }
}

// Constructed after the exact checks. The same reader feeds all
// integer bytes and both challenge-dependent field sweeps.
#[derive(Clone, Copy)]
pub(crate) struct Checked<'a> {
    session: &'a RevisionProver<'a>,
    edits: &'a Words<&'a str>,
}

impl Checked<'_> {
    pub(super) fn word(&self, id: usize) -> &[u64] {
        self.session.word(self.edits, id)
    }
}

/// Repeated local proofs for a fixed plan. Only a complete, checked
/// assignment with a successful proof can become the next reference.
pub struct RevisionProver<'a> {
    tape: Tape<'a>,
    previous: Words<Box<[u8]>>,
    reused: usize,
    parsed: usize,
}

impl Plan {
    /// Compile the shared tape once and start with no previous assignment.
    pub fn prover(&self) -> Result<RevisionProver<'_>, String> {
        ring_rows(self)?;
        Ok(RevisionProver {
            tape: Tape::compile(self)?,
            previous: Words::default(),
            reused: 0,
            parsed: 0,
        })
    }
}

// Only tests collect events. A copy names a declaration and the
// actual source and destination ranges in the two limb arrays.
#[derive(PartialEq)]
enum Event {
    Parsed(usize),
    Invalid(usize),
    Stage(Stage, usize, usize),
    Gate(usize, Visit),
    Adopt,
    Copy {
        id: usize,
        src: std::ops::Range<usize>,
        dst: std::ops::Range<usize>,
    },
    Spelling(usize),
}

// Staging can precede a rejection. Only deferred spellings use
// addresses in the retained bank, independent of proposal order.
#[derive(Clone, Copy, PartialEq)]
enum Stage {
    Supplied,
    Deferred,
    Generated,
}

#[derive(Clone, Copy, PartialEq)]
enum Visit {
    Reuse,
    Generated,
    Same,
    Checked,
    Failed,
    Overflow,
}

impl RevisionProver<'_> {
    /// Gate checks reused in the most recent successful call.
    pub fn exact_reused(&self) -> usize {
        self.reused
    }

    /// Decimal inputs decoded afresh in the most recent successful call.
    pub fn parsed_words(&self) -> usize {
        self.parsed
    }

    /// Session and owned allocations, excluding the borrowed plan,
    /// transient proposal, field buffers and allocator bookkeeping.
    pub fn retained_bytes(&self) -> usize {
        size_of::<Self>()
            + self.tape.bytes()
            + self.previous.slots.capacity() * size_of::<u16>()
            + self.previous.tokens.capacity() * size_of::<Box<[u8]>>()
            + self.previous.digits.capacity() * size_of::<u64>()
            + self.previous.tokens.iter().map(|w| w.len()).sum::<usize>()
    }

    fn word<'a>(&'a self, edits: &'a Words<&str>, id: usize) -> &'a [u64] {
        if self.tape.graph.wires[id].is_some() {
            return self.tape.input(id, &[]);
        }
        let width = self.tape.graph.bits / 16;
        edits
            .word(id, width)
            .or_else(|| self.previous.word(id, width))
            .expect("every private word is supplied or defined before use")
    }

    /// Check a complete full or compact opening and produce the ordinary
    /// tape proof. Changing the nonce or layout never reuses field work.
    pub fn prove(
        &mut self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        input: &str,
    ) -> Result<Proof, String> {
        self.prove_using(
            pin,
            nonce,
            layout,
            input,
            |_| {},
            |_, f, table, point| f.extend(table, point),
        )
    }

    fn prove_using(
        &mut self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        input: &str,
        mut observe: impl FnMut(Event),
        extend: impl FnOnce(
            Checked<'_>,
            &Field,
            &mut crate::field::Table,
            crate::field::Element,
        ) -> Result<(), String>,
    ) -> Result<Proof, String> {
        let graph = self.tape.graph;
        let limbs = graph.bits / 16;
        let mut edits = Words::default();
        let mut spellings = Vec::new();
        #[cfg(test)]
        tests::stage(&edits, &spellings);
        let mut parsed = 0;
        let mut digits = [0; 32];
        let mut take = |id: usize, token| {
            let token: &str = token;
            if graph.wires[id].is_some() {
                return Ok(());
            }
            let old = self.previous.slot(id);
            if old.is_some_and(|i| {
                !token.is_empty() && token.as_bytes() == self.previous.tokens[i].as_ref()
            }) {
                return Ok(());
            }
            let word = &mut digits[..limbs];
            record::parse_digits(token, word).inspect_err(|_| observe(Event::Invalid(id)))?;
            parsed += 1;
            observe(Event::Parsed(id));
            if let Some(i) = old {
                if self.previous.at_slot(i, limbs) == word {
                    // The new spelling is valid but all numeric reads
                    // still agree. Defer ownership until publication.
                    spellings.push((i, token));
                    #[cfg(test)]
                    tests::stage(&edits, &spellings);
                    observe(Event::Stage(Stage::Deferred, id, i));
                    return Ok(());
                }
            }
            let slot = edits.put(&self.tape, id, token, word);
            #[cfg(test)]
            tests::stage(&edits, &spellings);
            observe(Event::Stage(Stage::Supplied, id, slot));
            Ok(())
        };
        let boundary = input.starts_with("$boundary");
        if boundary {
            self.tape.boundary_tokens(input, &mut take)?;
        } else {
            graph.tokens(full_line(input)?, &mut take)?;
        }

        let mut reused = 0;
        for (i, gate) in graph.gates.iter().enumerate() {
            if !self.previous.slots.is_empty()
                && record::unchanged(gate, |id| edits.slot(id).is_none())
            {
                observe(Event::Gate(i, Visit::Reuse));
                reused += 1;
                continue;
            }
            let at = |id| self.word(&edits, id);
            let effect = if boundary {
                self.tape.compact_step(i, at)
            } else {
                record::check_gate(gate, at).map(|()| None)
            };
            match effect {
                Ok(None) => observe(Event::Gate(i, Visit::Checked)),
                Ok(Some((id, out))) => {
                    // Equal digits leave later checks eligible for reuse.
                    if self.previous.word(id, limbs) == Some(&out[..limbs]) {
                        observe(Event::Gate(i, Visit::Same));
                    } else {
                        let slot = edits.put(&self.tape, id, "", &out[..limbs]);
                        #[cfg(test)]
                        tests::stage(&edits, &spellings);
                        observe(Event::Stage(Stage::Generated, id, slot));
                        observe(Event::Gate(i, Visit::Generated));
                    }
                }
                Err(error) => {
                    let omitted = boundary && self.tape.definition(i);
                    observe(Event::Gate(
                        i,
                        if omitted {
                            Visit::Overflow
                        } else {
                            Visit::Failed
                        },
                    ));
                    return Err(error);
                }
            }
        }

        let mut hash = integer_hasher(graph, nonce);
        let checked = Checked {
            session: self,
            edits: &edits,
        };
        for id in 0..graph.wires.len() {
            graph.absorb_word(&mut hash, checked.word(id));
        }
        if *hash.finalize().as_bytes() != pin {
            return Err("integer commitment mismatch".into());
        }
        let proof = prove_tape(
            &self.tape,
            TapeInputs::Revision(checked),
            pin,
            layout,
            None,
            |f, table, point| extend(checked, f, table, point),
        )?;
        edits.publish(&mut self.previous, limbs, &mut observe);
        for (i, token) in spellings {
            self.previous.spell(i, token);
            observe(Event::Spelling(i));
        }
        self.reused = reused;
        self.parsed = parsed;
        Ok(proof)
    }
}

#[cfg(test)]
#[path = "revision_tests.rs"]
mod tests;

#[test]
fn unpublished_after_field_failure() -> Result<(), String> {
    let plan = Plan::parse("NO-NAT-1 16\nv\nv\nv\nmul 0 1 2\n")?;
    let nonce = [39; 32];
    let old = "$values 2 7 14";
    let candidate = "$boundary 4 8";
    let pin = plan.record(old)?.root(&nonce);
    let next = plan.record(candidate)?.root(&nonce);
    let mut s = plan.prover()?;
    let initial = s.prove(pin, &nonce, Layout::Expanded, old)?;
    let retained = s.retained_bytes();
    // A valid integer commitment reaches the field stage. Even an
    // error here cannot replace any part of the checked predecessor.
    let failed = s.prove_using(
        next,
        &nonce,
        Layout::Residual,
        candidate,
        |_| {},
        |_, _, _, _| Err("extension stopped".into()),
    );
    assert_eq!(failed.err().as_deref(), Some("extension stopped"));
    assert_eq!(s.retained_bytes(), retained);
    let retried = s.prove(pin, &nonce, Layout::Expanded, old)?;
    assert_eq!(retried.proof, initial.proof);
    assert_eq!((s.parsed_words(), s.exact_reused()), (0, 1));
    Ok(())
}

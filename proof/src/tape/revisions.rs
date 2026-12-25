//! Keep the most recent successful assignment for one compiled plan.
//! No field element, weight or commitment is copied across revisions.
use super::{record, Field, Gate, Layout, Plan, Tape};
use crate::{
    opening::{full_line, integer_hasher, prove_tape, ring_rows},
    Proof,
};

struct Word {
    // Empty for an omitted definition, never for a supplied input.
    token: Box<str>,
    digits: Box<[u64]>,
}

/// Repeated local proofs for a fixed plan. Only a complete, checked
/// assignment with a successful proof can become the next reference.
pub struct RevisionProver<'a> {
    tape: Tape<'a>,
    previous: Vec<Option<Word>>,
    reused: usize,
    parsed: usize,
}

impl Plan {
    /// Compile the shared tape once and start with no previous assignment.
    pub fn prover(&self) -> Result<RevisionProver<'_>, String> {
        ring_rows(self)?;
        Ok(RevisionProver {
            tape: Tape::compile(self)?,
            previous: Vec::new(),
            reused: 0,
            parsed: 0,
        })
    }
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
            + self.previous.capacity() * size_of::<Option<Word>>()
            + self
                .previous
                .iter()
                .flatten()
                .map(|w| w.token.len() + size_of_val(&*w.digits))
                .sum::<usize>()
    }

    fn word<'a>(&'a self, edits: &'a [Option<Word>], id: usize) -> &'a [u64] {
        if self.tape.graph.wires[id].is_some() {
            return self.tape.input(id, &[]);
        }
        &edits[id]
            .as_ref()
            .or_else(|| self.previous[id].as_ref())
            .expect("every private word is supplied or defined before use")
            .digits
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
        let graph = self.tape.graph;
        let limbs = graph.bits / 16;
        let mut edits: Vec<Option<Word>> = (0..graph.wires.len()).map(|_| None).collect();
        let mut changed = vec![false; graph.wires.len()];
        let prior = |id: usize| self.previous.get(id).and_then(Option::as_ref);
        let mut parsed = 0;
        let mut take = |id: usize, token: &str| {
            let old = prior(id);
            if graph.wires[id].is_some()
                || old.is_some_and(|w| !token.is_empty() && token == w.token.as_ref())
            {
                return Ok(());
            }
            let digits = record::digits(token, limbs)?.into_boxed_slice();
            parsed += 1;
            changed[id] = old.is_none_or(|w| w.digits != digits);
            edits[id] = Some(Word {
                token: token.into(),
                digits,
            });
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
            if !self.previous.is_empty() && record::unchanged(gate, |id| !changed[id]) {
                reused += 1;
                continue;
            }
            let at = |id| self.word(&edits, id);
            if boundary && self.tape.definition(i) {
                // Only an omitted fresh result may be synthesized. If it
                // recomputes to the old value, later observers can still hit.
                let ids = gate.reads();
                let out = record::arithmetic(matches!(gate, Gate::Mul(_)), at(ids[0]), at(ids[1]))
                    .ok_or("overflow reconstructing wire")?;
                let id = ids[2];
                if prior(id).is_none_or(|w| *w.digits != out[..limbs]) {
                    changed[id] = true;
                    edits[id] = Some(Word {
                        token: "".into(),
                        digits: out[..limbs].into(),
                    });
                }
            } else if !record::exact_at(gate, at) {
                return Err(gate.error());
            }
        }

        let mut hash = integer_hasher(graph, nonce);
        let mut compact = Vec::with_capacity(self.tape.slots() * limbs);
        for id in 0..graph.wires.len() {
            let word = self.word(&edits, id);
            graph.absorb_word(&mut hash, word);
            if self.tape.retained(id) {
                compact.extend_from_slice(word);
            }
        }
        if *hash.finalize().as_bytes() != pin {
            return Err("integer commitment mismatch".into());
        }
        let proof = prove_tape(&self.tape, compact, pin, layout, None, None, Field::extend)?;
        if self.previous.is_empty() {
            self.previous = edits;
        } else {
            for (entry, edit) in self.previous.iter_mut().zip(edits) {
                if edit.is_some() {
                    *entry = edit;
                }
            }
        }
        self.reused = reused;
        self.parsed = parsed;
        Ok(proof)
    }
}

//! Only a verifier with an independently pinned root can speculate.
//! The prover validates the opening and root before selecting the field.
use super::{
    full_line, integer_hasher, parse_claim, projection_rows, prove_tape, ring_rows,
    verification_report, verify_linked, Field, Layout, Payload, Plan, Producer, Projection, Proof,
    Record, Tape, COMPACT_PROJECTION,
};
use crate::{
    field::{Element, Table},
    tape::{Pending, PublicEvaluation},
};

/// A parsed, unvalidated input. Each operation consumes it. Compact
/// arithmetic, including all omitted words, still has to be checked.
pub struct Opening<'a> {
    graph: &'a Plan,
    payload: Payload<Pending<'a>>,
}

/// Choose when a verifier starts field work on a compact opening.
/// Full openings always check the integer commitment first.
#[derive(Clone, Copy)]
pub enum VerificationOrder {
    /// Check the digest and all exact gates before selecting the field.
    DigestFirst,
    /// Project during exact validation using the independently pinned
    /// root and complete public statement. Invalid records may incur
    /// prime selection and interpolation work before rejection.
    PinnedStream,
}

impl Plan {
    /// Parse one immutable proposed opening and check the width and
    /// grammar of each supplied token. No arithmetic result is trusted.
    pub fn opening(&self, input: &str) -> Result<Opening<'_>, String> {
        let payload = if input.starts_with("$boundary") {
            Payload::Compact(Tape::compile(self)?.pending(input)?)
        } else {
            Payload::Full(self.words(full_line(input)?)?)
        };
        Ok(Opening {
            graph: self,
            payload,
        })
    }
}

impl PublicEvaluation<'_> {
    /// Accept exactly when [Opening::verify_exact] succeeds for this plan
    /// and the supplied public coordinates agree. Compare all derived public
    /// words too, so a full assignment cannot substitute a different cut.
    /// Both input forms still disclose the complete assignment.
    pub fn verify_exact(&self, pin: [u8; 32], nonce: &[u8; 32], input: &str) -> Result<(), String> {
        self.plan()
            .opening(input)?
            .verify_pinned(pin, nonce, Some(self))
    }
}

impl<'a> Opening<'a> {
    #[cfg(test)]
    pub(crate) fn observe(mut self, log: &'a std::cell::RefCell<crate::tape::Reads>) -> Self {
        let Payload::Compact(pending) = &mut self.payload else {
            panic!("expected compact input")
        };
        pending.observe(log);
        self
    }

    pub(super) fn decode(self, hash: Option<&mut blake3::Hasher>) -> Result<Record<'a>, String> {
        let graph = self.graph;
        self.decode_with(hash.map(|h| move |_, word: &[u64]| graph.absorb_word(h, word)))
    }

    fn decode_with(self, visit: Option<impl FnMut(usize, &[u64])>) -> Result<Record<'a>, String> {
        let graph = self.graph;
        let payload = match self.payload {
            Payload::Full(words) => {
                if let Some(mut visit) = visit {
                    for (id, word) in words.iter().enumerate() {
                        visit(id, word);
                    }
                }
                Payload::Full(words)
            }
            Payload::Compact(pending) => Payload::Compact(match visit {
                None => pending.validate(None)?,
                Some(mut visit) => pending.validate(Some(&mut visit))?,
            }),
        };
        Ok(Record { graph, payload })
    }

    /// Commit one opening, checking and hashing a compact record in the
    /// same walk. Full inputs retain their ordinary range-only semantics.
    pub fn commitment(self, nonce: &[u8; 32]) -> Result<[u8; 32], String> {
        self.record_and_commitment(nonce).map(|(_, root)| root)
    }

    /// Keep the decoded record as well as its commitment. A compact
    /// opening checks every gate as it streams the reconstructed words.
    /// A full opening checks spelling and width only. Its gates still
    /// require validation when proving or verifying.
    pub fn record_and_commitment(self, nonce: &[u8; 32]) -> Result<(Record<'a>, [u8; 32]), String> {
        let mut hash = integer_hasher(self.graph, nonce);
        let record = self.decode(Some(&mut hash))?;
        Ok((record, *hash.finalize().as_bytes()))
    }

    /// Verify one disclosed assignment against an independently pinned
    /// integer commitment. Check every gate without selecting a field.
    pub fn verify_exact(self, pin: [u8; 32], nonce: &[u8; 32]) -> Result<(), String> {
        self.verify_pinned(pin, nonce, None)
    }

    fn verify_pinned(
        self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        public: Option<&PublicEvaluation<'_>>,
    ) -> Result<(), String> {
        let graph = self.graph;
        let mut hash = integer_hasher(graph, nonce);
        let mut agrees = true;
        let record = self.decode_with(Some(|id, word: &[u64]| {
            graph.absorb_word(&mut hash, word);
            if let Some(expected) = public.and_then(|p| p.word(id)) {
                agrees &= expected == word;
            }
        }))?;
        if hash.finalize().as_bytes() != &pin {
            return Err("integer commitment mismatch".into());
        }
        if !agrees {
            return Err("public word mismatch".into());
        }
        // Compact decoding already checked every gate while hashing.
        // A public gate on a full record has now been checked on the
        // exact same operands, including its original destination.
        record.check(|i| {
            public.is_none_or(|p| {
                graph.gates[i]
                    .reads()
                    .iter()
                    .any(|&id| p.word(id).is_none())
            })
        })
    }

    /// Collect nonlinear cuts as checked words enter the hash.
    pub fn prove(
        self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        producer: Producer,
    ) -> Result<Proof, String> {
        self.prove_using(pin, nonce, layout, producer, Field::extend)
    }

    pub(crate) fn prove_using<C: crate::field::Extended>(
        self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        producer: Producer,
        extend: impl FnOnce(&Field, &mut Table, Element) -> Result<C, String>,
    ) -> Result<Proof, String> {
        match (self.payload, producer) {
            (Payload::Compact(pending), Producer::Tape { stats }) => {
                let storage = stats.then(|| (0, pending.peak_words(), pending.index_bytes()));
                let mut hash = integer_hasher(self.graph, nonce);
                let (tape, compact) =
                    pending.checked_inputs(&mut |_, w| self.graph.absorb_word(&mut hash, w))?;
                if *hash.finalize().as_bytes() != pin {
                    return Err("integer commitment mismatch".into());
                }
                prove_tape(
                    tape,
                    super::TapeInputs::Packed(compact, None),
                    pin,
                    layout,
                    storage,
                    extend,
                )
            }
            (payload, producer) => Self {
                graph: self.graph,
                payload,
            }
            .decode(None)?
            .produce(pin, nonce, layout, producer, None, extend),
        }
    }

    /// Check the linked projection against an independently pinned root and
    /// statement. See [`crate::verify_fri`] for the exact checks on full and
    /// compact openings. In both orders the digest and exact checks must
    /// succeed before comparing openings or accepting a sampled proof.
    pub fn verify_projection(
        self,
        pin: [u8; 32],
        nonce: &[u8; 32],
        public: &str,
        bytes: &[u8],
        order: VerificationOrder,
    ) -> Result<String, String> {
        let claim = parse_claim(public, bytes)?;
        // Reject malformed compact requests before any candidate trials.
        // Five openings, all but the first layer root and a terminal
        // value precede the authenticated cells. Each entry is 32 bytes.
        let layers = claim.size.ilog2() as usize - 1;
        if matches!(self.payload, Payload::Compact(_))
            && (bytes.len() < (5 + layers) * 32 || !bytes.len().is_multiple_of(32))
        {
            return Err("invalid FRI proof length".into());
        }
        let pending = match (order, self.payload) {
            (VerificationOrder::PinnedStream, Payload::Compact(pending)) => pending,
            (_, payload) => {
                let mut hash = integer_hasher(self.graph, nonce);
                let record = Self {
                    graph: self.graph,
                    payload,
                }
                .decode(Some(&mut hash))?;
                return verify_linked(pin, *hash.finalize().as_bytes(), record, claim, bytes);
            }
        };
        ring_rows(self.graph)?;
        let layout = claim.trace.layout();
        let used = projection_rows(pending.tape(), claim)?;
        let field = Field::select(&pin)?;
        let f = &field;
        let query = Projection::Stream {
            used,
            visit: Box::new(move |push| {
                let mut hash = integer_hasher(self.graph, nonce);
                pending.checked_rows(
                    f,
                    layout,
                    |_id, w| {
                        self.graph.absorb_word(&mut hash, w);
                        #[cfg(test)]
                        pending.hashed(_id, hash.count());
                    },
                    push,
                )?;
                if *hash.finalize().as_bytes() != pin {
                    return Err("integer commitment mismatch".into());
                }
                Ok(())
            }),
        };
        field.verify_quotient_fri(pin, claim, bytes, Some(query))?;
        Ok(verification_report(
            COMPACT_PROJECTION,
            claim.trace,
            bytes.len(),
        ))
    }
}

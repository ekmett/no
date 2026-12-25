//! Local reuse of the linked verifier's integer checks. The plan fixes
//! every address and the pinned root fixes the field. No interpolation
//! weights, outside points or results of proof checks survive a call.
use super::{
    full_line, integer_hasher, parse_claim, ring_rows, validate_trace, Element, Field, Layout,
    Plan, Projection, Tape,
};
use crate::field::ZERO;

/// A verifier for one immutable plan, integer opening, nonce and layout.
/// Only local preparation can construct it. It makes no claim about a
/// proof until `verify` has checked that statement and its bytes.
pub struct PreparedProjection {
    root: [u8; 32],
    field: Field,
    layout: Layout,
    rows: Box<[[u16; 5]]>,
    values: Box<[Element]>,
}

impl Tape<'_> {
    // Every declaration enters the hash. A collector may retain the
    // limbs or the exact bytes just absorbed. Discard all of its work
    // if the final gate fails or the computed digest differs from the pin.
    pub(super) fn checked_projection(
        self,
        root: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        input: &str,
        mut collect: impl FnMut(usize, &[u64], &[u8]),
    ) -> Result<Self, String> {
        let plan = self.graph;
        let mut hash = integer_hasher(plan, nonce);
        let mut observe = |i: usize, word: &[u64]| {
            plan.emit_word(word, |block| {
                hash.update(block);
                collect(i, word, block);
            });
        };
        let tape = if input.starts_with("$boundary") {
            self.decode_and_visit(input, observe)?
        } else {
            let full = plan.words(full_line(input)?)?;
            plan.check_words(&full, |i| self.requires_exact(layout, i))?;
            for (i, word) in full.iter().enumerate() {
                observe(i, word);
            }
            self
        };
        if hash.finalize().as_bytes() != &root {
            return Err("integer commitment mismatch".into());
        }
        Ok(tape)
    }
}

impl Plan {
    /// Validate the same obligations as `verify_fri` with this opening.
    /// A different nonce, plan, assignment or layout needs fresh preparation.
    pub fn prepare_projection(
        &self,
        root: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        input: &str,
    ) -> Result<PreparedProjection, String> {
        ring_rows(self)?;
        let tape = Tape::compile(self)?;
        // Mark the support of all five columns. Reserve slots 0 and 1 for
        // the literal zero and one, then number wires in declaration order.
        let mut slots = vec![0u16; self.wires.len()];
        for row in tape.committed(layout) {
            for id in row.data.into_iter().flatten() {
                slots[id] = 1;
            }
        }
        let mut next = 2u16;
        for slot in &mut slots {
            if *slot != 0 {
                *slot = next;
                next = next.checked_add(1).ok_or("too many projection slots")?;
            }
        }
        let rows = tape
            .committed(layout)
            .map(|row| row.gather(0, 1, |i| slots[i]))
            .collect();
        let limbs = self.bits / 16;
        let mut words = Vec::with_capacity((usize::from(next) - 2) * limbs);
        tape.checked_projection(root, nonce, layout, input, |i, word, _| {
            if slots[i] != 0 {
                words.extend_from_slice(word);
            }
        })?;
        let field = Field::select(&root)?;
        let mut values = Vec::with_capacity(usize::from(next));
        values.extend([ZERO, field.project(&[1])]);
        values.extend(words.chunks_exact(limbs).map(|word| field.project(word)));
        debug_assert_eq!(values.len(), usize::from(next));
        Ok(PreparedProjection {
            root,
            field,
            layout,
            rows,
            values: values.into_boxed_slice(),
        })
    }
}

impl PreparedProjection {
    /// Number of distinct integer wires used by the selected rows.
    pub fn projected_words(&self) -> usize {
        self.values.len() - 2
    }

    /// Object and owned arrays, excluding allocator metadata and scratch.
    pub fn retained_bytes(&self) -> usize {
        size_of::<Self>() + size_of_val(&*self.rows) + size_of_val(&*self.values)
    }

    fn projection(&self) -> Projection<'_> {
        Projection::Stream {
            visit: Box::new(|push| {
                for row in &self.rows {
                    push(row.map(|i| self.values[usize::from(i)]));
                }
                Ok(())
            }),
            used: self.rows.len(),
        }
    }

    #[cfg(test)]
    pub(crate) fn inspect(&self) -> (&[[u16; 5]], &[Element], Projection<'_>) {
        (&self.rows, &self.values, self.projection())
    }

    /// Recompute all challenge-dependent work against this opening.
    pub fn verify(&self, public: &str, bytes: &[u8]) -> Result<(), String> {
        let claim = parse_claim(public, bytes)?;
        let used = self.rows.len();
        validate_trace(self.layout, used, claim)?;
        self.field
            .verify_quotient_fri(self.root, claim, bytes, Some(self.projection()))
    }
}

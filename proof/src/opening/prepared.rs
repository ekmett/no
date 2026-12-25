//! Local reuse of the linked verifier's integer checks. The plan fixes
//! every address and the pinned root fixes the field. No interpolation
//! weights, outside points or results of proof checks survive a call.
use super::{
    full_line, integer_hasher, parse_claim, ring_rows, validate_trace, Element, Field, Layout,
    Plan, Projection, Tape,
};
use crate::{field::ZERO, tape::Pending};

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

pub(super) enum Input<'a> {
    Full(Tape<'a>, Vec<u64>),
    Compact(Pending<'a>),
}

impl<'a> Input<'a> {
    // Check the header before compiling the tape. A compact opening
    // can legitimately supply no words.
    pub(super) fn parse(plan: &'a Plan, text: &str) -> Result<Self, String> {
        ring_rows(plan)?;
        if text.starts_with("$boundary") {
            let fields = crate::tape::boundary_fields(text)?;
            Ok(Self::Compact(Tape::compile(plan)?.pending_fields(fields)?))
        } else {
            let (tape, full) = Tape::read_full(plan, full_line(text)?)?;
            Ok(Self::Full(tape, full))
        }
    }

    pub(super) fn tape(&self) -> &Tape<'a> {
        match self {
            Self::Full(tape, _) => tape,
            Self::Compact(pending) => pending.tape(),
        }
    }

    // Hash every declaration. Copy the emitted bytes of each selected
    // wire once, in declaration order. No blocks escape a failed check.
    pub(super) fn checked_projection(
        self,
        root: [u8; 32],
        nonce: &[u8; 32],
        layout: Layout,
        slots: &[u16],
        count: usize,
    ) -> Result<(Tape<'a>, Vec<u8>), String> {
        let plan = self.tape().graph;
        let width = plan.bits / 8;
        let mut blocks = Vec::new();
        let mut hash = integer_hasher(plan, nonce);
        let mut observe = |i: usize, word: &[u64]| {
            plan.emit_word(word, |block| {
                hash.update(block);
                if slots[i] != 0 {
                    if blocks.is_empty() {
                        blocks.reserve_exact(count * width);
                    }
                    blocks.extend_from_slice(block);
                }
            });
        };
        let tape = match self {
            Self::Compact(pending) => pending.validate(Some(&mut observe))?.into_recipe(),
            Self::Full(tape, full) => {
                let limbs = plan.bits / 16;
                plan.check_at(
                    |i| &full[i * limbs..(i + 1) * limbs],
                    |i| tape.requires_exact(layout, i),
                )?;
                for (i, word) in full.chunks_exact(limbs).enumerate() {
                    observe(i, word);
                }
                tape
            }
        };
        if hash.finalize().as_bytes() != &root {
            return Err("integer commitment mismatch".into());
        }
        debug_assert_eq!(blocks.len(), count * width);
        Ok((tape, blocks))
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
        let input = Input::parse(self, input)?;
        let tape = input.tape();
        // Mark the support of all five columns. Reserve slots 0 and 1 for
        // the literal zero and one, then number wires in declaration order.
        let mut slots = vec![0u16; self.wires.len()];
        let mut row_count = 0;
        for row in tape.committed(layout) {
            row_count += 1;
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
        // Avoid growing the row array while the parsed input is live.
        let mut rows = Vec::with_capacity(row_count);
        rows.extend(
            tape.committed(layout)
                .map(|row| row.gather(0, 1, |i| slots[i])),
        );
        let (_, blocks) =
            input.checked_projection(root, nonce, layout, &slots, usize::from(next) - 2)?;
        drop(slots);
        let field = Field::select(&root)?;
        let mut values = Vec::with_capacity(usize::from(next));
        values.extend([ZERO, field.project(&[1])]);
        values.extend(
            blocks
                .chunks_exact(self.bits / 8)
                .map(|block| field.project_bytes(block)),
        );
        debug_assert_eq!(values.len(), usize::from(next));
        Ok(PreparedProjection {
            root,
            field,
            layout,
            rows: rows.into_boxed_slice(),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opening::PreparedReplies;

    // The reverse path always uses the residual layout.
    fn prepare(plan: &Plan, pin: [u8; 32], layout: Layout, input: &str) -> Result<(), String> {
        let direct = plan
            .prepare_projection(pin, &[3; 32], layout, input)
            .map(drop);
        if layout == Layout::Residual {
            let reverse = PreparedReplies::new(plan, pin, &[3; 32], input).map(drop);
            assert_eq!(direct, reverse, "{input:?}");
        }
        direct
    }

    #[test]
    fn literal_gates_and_empty_boundary() -> Result<(), String> {
        assert_eq!(
            Plan::parse("NO-NAT-1 512\nk 1\neq 0 0\n").err().unwrap(),
            "empty tape"
        );
        // A variable is mandatory, but it can be defined entirely by
        // literals. The outer two literals are unused and still hashed.
        let source = "NO-NAT-1 512\nk 77\nk 1\nv\nk 2\nk 99\nadd 1 1 2\neq 2 3\neq 1 1\nlt 1 3\n";
        let plan = Plan::parse(source)?;
        let full = "$values 02";
        let root = plan.record(full)?.root(&[3; 32]);
        assert_eq!(plan.boundary(full)?, "$boundary");
        let failed = Plan::parse(&source.replace("lt 1 3", "lt 3 1"))?;
        let bad_ring = Plan::parse(&source.replace("eq 1 1", "eq 1 3"))?;
        let pin = bad_ring.record(full)?.root(&[3; 32]);
        for layout in [Layout::Expanded, Layout::Residual] {
            // Compact checks every gate. Full defers committed equalities.
            prepare(&bad_ring, pin, layout, full)?;
            assert_eq!(
                prepare(&bad_ring, pin, layout, "$boundary").unwrap_err(),
                "incorrect eq at [1, 3]"
            );
            for input in [full, "$boundary"] {
                prepare(&plan, root, layout, input)?;
                assert_eq!(
                    prepare(&failed, root, layout, input).unwrap_err(),
                    "incorrect lt at [3, 1]"
                );
            }
            for (input, error) in [
                ("", "missing record"),
                ("$values\n$values", "expected exactly one revision"),
                ("$valuess", "expected $values"),
                ("$values", "short record"),
                ("$values x 0", "invalid natural literal"),
                ("$values 2 0", "extra recorded values"),
                ("$boundaryX", "expected $boundary"),
                ("$boundary 0", "extra boundary values"),
            ] {
                assert_eq!(prepare(&failed, root, layout, input).unwrap_err(), error);
            }
        }
        Ok(())
    }

    #[test]
    fn syntax_before_gates_before_pin() -> Result<(), String> {
        let plan = Plan::parse("NO-NAT-1 16\nk 77\nv\nk 1\nv\nv\nadd 1 2 3\nlt 3 4\n")?;
        for layout in [Layout::Expanded, Layout::Residual] {
            let reject = |input| prepare(&plan, [0; 32], layout, input).unwrap_err();
            for (input, error) in [
                ("$values 65536", "natural exceeds statement width"),
                ("$values 3 4", "short record"),
                ("$boundary", "short boundary"),
                ("$boundary 03", "noncanonical boundary value"),
                ("$boundary x", "invalid natural literal"),
                ("$boundary 3 4 5", "extra boundary values"),
                ("$boundary 3 4", "incorrect lt at [3, 4]"),
                ("$values 3 4 4", "incorrect lt at [3, 4]"),
                ("$values 3 4 5", "integer commitment mismatch"),
                ("$boundary 3 5", "integer commitment mismatch"),
            ] {
                assert_eq!(reject(input), error);
            }
            // Expanded full records defer the addition to the proof.
            let error = if layout == Layout::Residual {
                "incorrect add at [1, 2, 3]"
            } else {
                "incorrect lt at [3, 4]"
            };
            assert_eq!(reject("$values 3 9 4"), error);
        }
        Ok(())
    }
}

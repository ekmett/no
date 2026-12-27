//! Plan-only retained coordinates and exact replay on a disclosed payload.
//! This representation has no header, commitment or field interpretation.
use super::{record, Plan, Tape};
use crate::opening::full_line;
use record::Digits;

mod opening;
pub use opening::RetainedOpening;

/// Public size rule for a retained payload. Choose this before any
/// values are supplied. Only exact reconstruction validates an assignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetainedWidths {
    /// Every retained word has the original statement width.
    Full,
    /// Round the per-wire bound on satisfying assignments up to bytes.
    /// An arbitrary payload need only fit the rounded width before replay.
    Derived,
}

/// Verifier-selected layout attached to one plan. A value may be omitted
/// only when exact affine replay fits for every seed of the chosen lengths.
/// The byte string alone neither identifies this layout nor proves a claim.
pub struct Retained<'a> {
    tape: Tape<'a>,
    // None for literals and omitted outputs. Some(0) is a retained zero.
    lengths: Box<[Option<u8>]>,
    residual_bits: u32,
}

impl Plan {
    /// Compute the retained payload policy using only this public plan.
    /// This does not change the integer opening or either proof layout.
    pub fn retained(&self, widths: RetainedWidths) -> Result<Retained<'_>, String> {
        let caps = match widths {
            RetainedWidths::Full => vec![self.bits as u32; self.wires.len()],
            RetainedWidths::Derived => self.honest_widths()?,
        };
        self.retained_from_caps(&caps)
    }

    // Only a checked compiler may supply tighter public bit exponents.
    pub(crate) fn retained_from_caps(&self, caps: &[u32]) -> Result<Retained<'_>, String> {
        let tape = Tape::compile(self)?;
        let (lengths, residual_bits) = tape.retained_layout(caps)?;
        Ok(Retained {
            tape,
            lengths,
            residual_bits,
        })
    }
}

impl Retained<'_> {
    /// (Original wire ID, byte count) in declaration order. Includes
    /// unused variables, every nonlinear cut and zero-byte coordinates.
    pub fn coordinates(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.lengths
            .iter()
            .enumerate()
            .filter_map(|(id, &n)| n.map(|bytes| (id, usize::from(bytes))))
    }

    fn omitted(&self, gate: usize) -> bool {
        // A later writer to that destination is still a constraint.
        self.tape.affine(gate) && self.lengths[self.tape.graph.gates[gate].reads()[2]].is_none()
    }

    /// Original gate indices requiring exact verification after expansion.
    pub fn residual_gates(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.tape.graph.gates.len()).filter(|&i| !self.omitted(i))
    }

    /// Public B such that every retained ring equation has absolute
    /// integer residual below 2^B for every payload of the required length.
    /// Uses the enforced bytes and exact affine replay even if other
    /// equations fail. Order and disequality still require exact checks.
    pub fn residual_bits(&self) -> u32 {
        self.residual_bits
    }

    /// Upper bound on the distinct selected primes admitting a full modular
    /// pass for the false assignment expanded from one fixed payload, with
    /// exact side comparisons. Use the better of the byte and first-failure
    /// bounds on this same plan. This does not verify a proof.
    pub fn divisor_cap(&self) -> Result<u32, String> {
        let first = self
            .tape
            .graph
            .first_failure_bits(crate::Layout::Expanded)?;
        Ok(self.residual_bits.min(first).saturating_sub(1) / crate::field::PRIME_LOWER_BITS as u32)
    }

    /// Required length of the headerless, little-endian retained payload.
    pub fn payload_bytes(&self) -> usize {
        self.coordinates().map(|(_, n)| n).sum()
    }

    /// Persistent heap storage excluding the borrowed plan and input.
    pub fn recipe_bytes(&self) -> usize {
        self.tape.bytes() + size_of_val(&*self.lengths)
    }

    /// Number of base-65536 limbs per declaration returned by reconstruction.
    pub fn limbs(&self) -> usize {
        self.tape.graph.bits / 16
    }

    /// Bytes in the single expanded word buffer, in addition to the
    /// retained payload. Reconstruction returns this buffer to the caller.
    pub fn expanded_bytes(&self) -> usize {
        self.lengths.len() * (self.tape.graph.bits / 8)
    }

    fn check(&self, words: &[u16], gates: impl Iterator<Item = usize>) -> Result<(), String> {
        let plan = self.tape.graph;
        let n = self.limbs();
        for i in gates {
            record::check_gate(&plan.gates[i], |id| Digits::Narrow(&words[id * n..][..n]))?;
        }
        Ok(())
    }

    /// Pack one full $values assignment. Check even the destinations
    /// that replay will compute, so a false supplied output cannot vanish.
    pub fn pack(&self, full: &str) -> Result<Vec<u8>, String> {
        let plan = self.tape.graph;
        let n = self.limbs();
        let mut words = vec![0u16; n * self.lengths.len()];
        let mut digits = [0; 32];
        plan.tokens(full_line(full)?, |id, text| {
            record::parse_digits(text, &mut digits[..n])?;
            store(&mut words[id * n..][..n], &digits);
            Ok(())
        })?;
        self.pack_words(&words)
    }

    // A compiler may supply a complete limb array without a decimal
    // round trip. Check the count and literals as well as all gates.
    pub(crate) fn pack_words(&self, words: &[u16]) -> Result<Vec<u8>, String> {
        let plan = self.tape.graph;
        let n = self.limbs();
        if words.len() != n * self.lengths.len() {
            return Err("wrong retained assignment length".into());
        }
        for (id, word) in words.chunks_exact(n).enumerate() {
            if plan.wires[id].is_some()
                && !word
                    .iter()
                    .copied()
                    .map(u64::from)
                    .eq(self.tape.literals[self.tape.limbs(id)].iter().copied())
            {
                return Err(format!("wrong tape constant at wire {id}"));
            }
        }
        self.check(words, 0..plan.gates.len())?;
        let mut bytes = Vec::with_capacity(self.payload_bytes());
        let mut block = [0; 64];
        for (id, width) in self.coordinates() {
            plan.write_word(&words[id * n..][..n], &mut block[..2 * n]);
            if block[width..2 * n].iter().any(|&b| b != 0) {
                return Err(format!("retained width exceeded at wire {id}"));
            }
            bytes.extend_from_slice(&block[..width]);
        }
        Ok(bytes)
    }

    // Malformed retained equations are deliberately left for check().
    fn expand(&self, mut bytes: &[u8]) -> Result<Vec<u16>, String> {
        if bytes.len() != self.payload_bytes() {
            return Err("wrong retained payload length".into());
        }
        let plan = self.tape.graph;
        let n = self.limbs();
        let mut words = vec![0u16; n * self.lengths.len()];
        for (id, word) in words.chunks_exact_mut(n).enumerate() {
            if let Some(width) = self.lengths[id] {
                let (cell, tail) = bytes.split_at(width.into());
                for (digit, pair) in word.iter_mut().zip(cell.chunks(2)) {
                    *digit = u16::from_le_bytes([pair[0], pair.get(1).copied().unwrap_or(0)]);
                }
                bytes = tail;
            } else if plan.wires[id].is_some() {
                store(word, &self.tape.literals[self.tape.limbs(id)]);
            }
        }
        for i in 0..plan.gates.len() {
            if self.omitted(i) {
                let (id, value) = self
                    .tape
                    .compact_step(i, |id| Digits::Narrow(&words[id * n..][..n]))?
                    .ok_or("missing retained replay definition")?;
                store(&mut words[id * n..][..n], &value);
            }
        }
        Ok(words)
    }

    /// Check the exact payload length, reconstruct safe affine words and
    /// check all remaining gates. Returns every declaration, including
    /// constants, as consecutive little-endian base-65536 limbs.
    pub fn reconstruct(&self, bytes: &[u8]) -> Result<Vec<u16>, String> {
        let words = self.expand(bytes)?;
        self.check(&words, self.residual_gates())?;
        Ok(words)
    }
}

// Both decimal import and bounded arithmetic already reduce each limb.
fn store(dst: &mut [u16], src: &[u64]) {
    for (d, &v) in dst.iter_mut().zip(src) {
        debug_assert!(v < record::RADIX);
        *d = v as u16;
    }
}

#[cfg(test)]
mod tests {
    use super::{Plan, Retained, RetainedWidths::*};
    use crate::field::{Field, ZERO};

    fn compare(layout: &Retained<'_>, f: &Field, bytes: &[u8]) -> Result<(), String> {
        let positions = layout.ring_rows().collect::<Vec<_>>();
        let mut weights = positions
            .iter()
            .map(|&i| f.project(&[(i + 1) as u64]))
            .collect::<Vec<_>>();
        let opening = layout.opening(f, &weights)?;
        let mut answers = opening.bias();
        let replies = opening.replies(bytes)?;
        for (a, b) in answers.iter_mut().zip(replies) {
            *a = f.add(*a, b);
        }

        // The reference gathers the actual five cells of each retained
        // row, including a supplied destination even when its gate is false.
        let full = layout.expand(bytes)?;
        let n = layout.limbs();
        let mut expected = [ZERO; 5];
        for (&i, &weight) in positions.iter().zip(&weights) {
            let row = layout.tape.graph.gates[i].row().unwrap();
            let cells = f.gather(row, |id| f.project_digits(&full[id * n..][..n]));
            for (a, x) in expected.iter_mut().zip(cells) {
                *a = f.add(*a, f.mul(x, weight));
            }
        }
        assert_eq!(answers, expected);

        let mut end = 0;
        assert!(opening
            .requests()
            .map(|(id, range, _)| {
                assert_eq!(range.start, end);
                end = range.end;
                (id, range.len())
            })
            .eq(layout.coordinates()));
        assert_eq!(end, bytes.len());
        let mut direct = [ZERO; 3];
        let mut coefficients = opening.byte_weights();
        for &b in bytes {
            let x = f.project(&[u64::from(b)]);
            for (a, w) in direct.iter_mut().zip(coefficients.next().unwrap()) {
                *a = f.add(*a, f.mul(w, x));
            }
        }
        assert!(coefficients.next().is_none());
        assert_eq!(replies, direct);
        if !bytes.is_empty() {
            assert!(opening.replies(&bytes[1..]).is_err());
        }
        assert!(opening.replies(&vec![0; bytes.len() + 1]).is_err());
        if !weights.is_empty() {
            assert!(layout.opening(f, &weights[1..]).is_err());
        }
        weights.push(ZERO);
        assert!(layout.opening(f, &weights).is_err());
        Ok(())
    }

    #[test]
    fn retained_requests_follow_the_public_policy() -> Result<(), String> {
        // Slot 0 is declared before its operand and is a risky result
        // only under Full. Slot 3 is safely replayed in both layouts.
        // The second writer to slot 0 and the self-update remain rows.
        let p = Plan::parse(
            "NO-NAT-1 16\nv\nv\nv\nv\nk 0\nv\nk 256\n\
             add 2 2 0\nmul 0 2 1\nadd 1 4 3\nadd 2 2 0\nadd 0 4 0\neq 1 3\nlt 2 6\n",
        )?;
        let f = Field::select(&[96; 32])?;
        for (policy, start) in [(Full, 0), (Derived, 1)] {
            let layout = p.retained(policy)?;
            let rows = [0, 1, 3, 4, 5];
            assert!(layout.ring_rows().eq(rows[start..].iter().copied()));
            let mut bytes = layout.pack("$values 6 18 3 18 42")?;
            compare(&layout, &f, &bytes)?;
            bytes[0] ^= 1;
            assert!(layout.reconstruct(&bytes).is_err());
            compare(&layout, &f, &bytes)?;
            let zero = vec![ZERO; layout.ring_rows().count()];
            let q = layout.opening(&f, &zero)?;
            assert_eq!(q.bias(), [ZERO; 5]);
            assert!(q.requests().all(|(_, _, c)| c == [ZERO; 3]));
        }

        // No private product cuts. The full-width policy declines the
        // scale, while a derived bound makes it safe to omit. Both
        // equalities consume weights. The intervening lt stays exact.
        let p = Plan::parse("NO-NAT-1 16\nv\nk 2\nv\nmul 0 1 2\neq 2 2\nlt 0 1\neq 2 2\n")?;
        for (policy, start) in [(Full, 0), (Derived, 1)] {
            let layout = p.retained(policy)?;
            let rows = [0, 1, 3];
            assert!(layout.ring_rows().eq(rows[start..].iter().copied()));
            compare(&layout, &f, &layout.pack("$values 1 2")?)?;
        }

        // Zero-byte cuts still occupy coordinates. No variable gets
        // promoted to a public literal by a zero capacity.
        let p = Plan::parse("NO-NAT-1 16\nv\nk 0\nv\nv\nmul 0 0 2\nle 0 1\nadd 0 2 3\n")?;
        let layout = p.retained(Derived)?;
        compare(&layout, &f, &[])?;
        let w = f.project(&[7]);
        let q = layout.opening(&f, &[w])?;
        assert_eq!(
            q.requests().collect::<Vec<_>>(),
            [(0, 0..0, [w, w, ZERO]), (2, 0..0, [ZERO, ZERO, w])]
        );

        let wide = Plan::parse("NO-NAT-1 512\nv\nk 65536\nv\nle 0 1\nmul 0 2 2\n")?;
        assert_eq!(wide.retained(Full)?.residual_bits(), 1024);
        let wide = wide.retained(Derived)?;
        assert_eq!(wide.residual_bits(), 24 + 512);
        compare(&wide, &f, &vec![0xf3; wide.payload_bytes()])?;
        let p = Plan::parse("NO-NAT-1 16\nv\nk 7\nk 0\nadd 1 2 0\n")?;
        compare(&p.retained(Full)?, &f, &[])
    }

    // RetainedRecord.sample: zero-add and scaling by one are safe,
    // while a nonlinear square and a risky double must be supplied.
    #[test]
    fn expanded_seeds_are_not_checked_records() -> Result<(), String> {
        let plan = Plan::parse(
            "NO-NAT-1 16\nv\nk 0\nv\nv\nk 1\nv\nv\n\
             add 0 1 2\nmul 0 2 3\nmul 4 3 5\nadd 3 5 6\neq 2 3\n",
        )?;
        let layout = plan.retained(Full)?;
        assert_eq!(
            layout.coordinates().collect::<Vec<_>>(),
            [(0, 2), (3, 2), (6, 2)]
        );
        assert_eq!(layout.residual_gates().collect::<Vec<_>>(), [1, 3, 4]);
        let payload = layout.pack("$values 1 1 1 1 2")?;
        assert_eq!(payload, [1, 0, 1, 0, 2, 0]);
        assert_eq!(layout.reconstruct(&payload)?, [1, 0, 1, 1, 1, 1, 2]);
        assert!(layout.pack("$values 1 3 1 1 2").is_err());
        assert!(layout.pack("$values 1 1 1 1 2\n$values 1 1 1 1 2").is_err());
        for bytes in [[3, 0, 9, 0, 18, 0], [1, 2, 255, 255, 0, 0]] {
            let words = layout.expand(&bytes)?;
            assert_eq!(words[0], u16::from_le_bytes([bytes[0], bytes[1]]));
            assert_eq!(words[2], words[0]);
            assert_eq!(words[3], words[5]);
            assert!(layout.reconstruct(&bytes).is_err());
        }
        for n in [0, 4, 5, 7, 8] {
            assert!(layout.reconstruct(&vec![0; n]).is_err());
        }
        Ok(())
    }

    // Same controls as No.RetainedBound. The honest cap on wire 2 is
    // one bit, but it is omitted and its replayed value can reach 256.
    #[test]
    fn bounds_cover_false_payloads() -> Result<(), String> {
        let p = Plan::parse("NO-NAT-1 16\nv\nk 1\nv\nv\nadd 0 1 2\nmul 2 2 3\nle 0 1\nle 2 1\n")?;
        let t = p.retained(Derived)?;
        assert_eq!(t.expand(&[255, 0])?, [255, 1, 256, 0]);
        assert!(t.reconstruct(&[255, 0]).is_err());
        assert_eq!(t.residual_bits(), 18);

        // Retained writers cannot reduce the byte bound. The independent
        // first-failure argument may still improve the divisor count.
        let p = Plan::parse("NO-NAT-1 256\nv\nk 0\nv\neq 0 0\nadd 1 1 0\nmul 0 0 2\n")?;
        let t = p.retained(Full)?;
        assert_eq!(t.residual_bits(), 512);
        assert_eq!(t.divisor_cap()?, 1);
        Ok(())
    }

    #[test]
    fn positive_literal_products_bound_both_factors() -> Result<(), String> {
        // The later product bounds both inputs even for the earlier sum.
        let p = Plan::parse("NO-NAT-1 256\nv\nv\nv\nk 256\nadd 0 1 2\nmul 0 1 3\n")?;
        assert_eq!(p.honest_widths()?, [9, 9, 10, 9]);
        assert_eq!(p.first_failure_bits(crate::Layout::Expanded)?, 512);
        let ring = p.compile_ring()?;
        let layout = ring.retained()?;
        assert_eq!(layout.coordinates().collect::<Vec<_>>(), [(0, 2), (1, 2)]);
        assert!(layout.ring_rows().eq([1]));
        assert_eq!(layout.residual_bits(), 32);
        assert_eq!(layout.divisor_cap()?, 0);
        assert_eq!(ring.pack("$values 1 256 257")?, [1, 0, 0, 1]);
        assert_eq!(ring.pack("$values 256 1 257")?, [0, 1, 1, 0]);
        assert!(layout.reconstruct(&[1, 0, 1, 1]).is_err());

        // A stronger literal comparison still wins. A square has
        // an even smaller root bound, including the endpoint 16.
        let p = Plan::parse("NO-NAT-1 256\nv\nv\nk 256\nlt 0 2\nmul 0 1 2\n")?;
        assert_eq!(p.honest_widths()?, [8, 9, 9]);
        let p = Plan::parse("NO-NAT-1 256\nv\nk 256\nlt 0 1\nmul 0 0 1\n")?;
        assert_eq!(p.honest_widths()?, [5, 9]);
        let zero = Plan::parse("NO-NAT-1 256\nv\nv\nk 0\nmul 0 1 2\n")?;
        assert_eq!(zero.honest_widths()?, [256, 256, 0]);
        let unknown = Plan::parse("NO-NAT-1 256\nv\nv\nv\nmul 0 1 2\n")?;
        assert_eq!(unknown.honest_widths()?, [256; 3]);
        Ok(())
    }

    #[test]
    fn rounded_capacities_drive_replay() -> Result<(), String> {
        // Honest y=x+1 is at most 1. An arbitrary one-byte x can make
        // y=256, so replay must not attempt the subsequent 256*y.
        let p = Plan::parse(
            "NO-NAT-1 16\nv\nk 1\nk 256\nv\nv\nadd 0 1 3\nmul 2 3 4\nlt 0 2\nle 3 1\n",
        )?;
        let layout = p.retained(Derived)?;
        assert_eq!(layout.coordinates().collect::<Vec<_>>(), [(0, 1), (4, 2)]);
        assert_eq!(layout.residual_gates().collect::<Vec<_>>(), [1, 2, 3]);
        assert_eq!(layout.pack("$values 0 1 256")?, [0, 0, 1]);
        for x in 0..=u8::MAX {
            let bytes = [x, 0, 1];
            assert_eq!(layout.expand(&bytes)?[3], u16::from(x) + 1);
            assert_eq!(layout.reconstruct(&bytes).is_ok(), x == 0);
        }

        // x < 2 gives one honest bit, but its slot still has eight.
        let p = Plan::parse("NO-NAT-1 16\nv\nk 512\nv\nk 2\nmul 0 1 2\nlt 0 3\n")?;
        let layout = p.retained(Derived)?;
        assert_eq!(layout.coordinates().collect::<Vec<_>>(), [(0, 1), (2, 2)]);
        assert_eq!(layout.pack("$values 1 512")?, [1, 0, 2]);
        assert_eq!(layout.expand(&[255, 0, 4])?, [255, 512, 1024, 2]);
        assert!(layout.reconstruct(&[2, 0, 4]).is_err());
        Ok(())
    }

    #[test]
    fn zero_size_slots_and_repeated_writers() -> Result<(), String> {
        let p = Plan::parse("NO-NAT-1 16\nv\nk 0\nv\nv\nmul 0 0 2\nle 0 1\nadd 0 2 3\n")?;
        let layout = p.retained(Derived)?;
        assert_eq!(layout.coordinates().collect::<Vec<_>>(), [(0, 0), (2, 0)]);
        assert_eq!(layout.residual_gates().collect::<Vec<_>>(), [0, 1]);
        assert_eq!(layout.residual_bits(), 0);
        assert_eq!(layout.divisor_cap()?, 0);
        assert!(layout.pack("$values 0 0 0")?.is_empty());
        assert_eq!(layout.reconstruct(&[])?, [0; 4]);
        assert!(layout.reconstruct(&[0]).is_err());

        // The first result precedes its operands in declaration order.
        // A second write to the same result must check its actual value.
        let p = Plan::parse("NO-NAT-1 16\nv\nv\nk 0\nv\nadd 1 2 0\nadd 3 2 0\n")?;
        let layout = p.retained(Full)?;
        assert_eq!(layout.residual_gates().collect::<Vec<_>>(), [1]);
        assert_eq!(layout.reconstruct(&[3, 0, 3, 0])?, [3, 3, 0, 3]);
        assert!(layout.reconstruct(&[3, 0, 4, 0]).is_err());
        Ok(())
    }

    #[test]
    fn width_edges_and_compiler_inputs() -> Result<(), String> {
        let p = Plan::parse("NO-NAT-1 512\nv\nk 65536\nv\nle 0 1\n")?;
        let layout = p.retained(Derived)?;
        assert_eq!(layout.coordinates().collect::<Vec<_>>(), [(0, 3), (2, 64)]);
        let mut bytes = vec![0; 67];
        bytes[2] = 1;
        bytes[3] = 1;
        bytes[66] = 128;
        let mut words = layout.reconstruct(&bytes)?;
        assert_eq!(words[1], 1);
        assert_eq!(words[64], 1);
        assert_eq!(words[95], 32768);
        assert_eq!(layout.pack_words(&words)?, bytes);
        assert!(layout.pack_words(&words[1..]).is_err());
        words[32] = 1; // Still satisfies le, but changes a public literal.
        assert!(layout.pack_words(&words).is_err());
        assert!(p.retained_from_caps(&[1, 2]).is_err());
        assert!(p.retained_from_caps(&[513, 2, 1]).is_err());

        // A too-small internal cap must not silently truncate input.
        let short = p.retained_from_caps(&[8, 0, 512])?;
        assert!(short.pack("$values 256 0").is_err());
        let p = Plan::parse("NO-NAT-1 16\nv\nk 7\nk 0\nadd 1 2 0\n")?;
        let empty = p.retained(Full)?;
        assert_eq!(empty.payload_bytes(), 0);
        assert_eq!(empty.reconstruct(&[])?, [7, 7, 0]);
        assert!(empty.reconstruct(&[0]).is_err());
        Ok(())
    }

    #[test]
    fn original_and_ring_triangle_layouts() -> Result<(), String> {
        // Same exported triangle before and after comparison lowering.
        // Reverse propagation recovers the leg bounds from the slack sums.
        let wires = "NO-NAT-1 256\nv\nv\nk 25\nk 1\nk 24\n";
        let products = "mul 2 2 5\nmul 0 0 6\nmul 1 1 7\nadd 6 7 8\neq 8 5\n";
        let original = Plan::parse(&format!(
            "{wires}le 3 0\nle 0 4\nle 3 1\nle 1 4\nlt 0 1\n\
             v\nmul 2 2 5\nv\nmul 0 0 6\nv\nmul 1 1 7\nv\nadd 6 7 8\neq 8 5\n"
        ))?;
        let ring = Plan::parse(&format!(
            "{wires}v\nv\nv\nv\nk 0\nk 1\nv\nv\nv\nv\nv\nv\n\
             add 3 11 0\nadd 0 12 4\nadd 3 13 1\nadd 1 14 4\nadd 0 15 1\nadd 10 16 15\n{products}"
        ))?;
        let record = "$values 7 24 625 49 576 625";
        let extended = format!("{record} 6 17 23 0 17 16");
        let f = Field::select(&original.record(record)?.root(&[73; 32]))?;
        let compiled = original.compile_ring()?;
        let transported = compiled.retained()?;
        assert_eq!(transported.payload_bytes(), 10);
        assert_eq!(transported.residual_bits(), 18);
        assert_eq!(transported.divisor_cap()?, 0);
        assert_eq!(ring.retained(Derived)?.residual_bits(), 18);
        assert_eq!(original.retained(Derived)?.residual_bits(), 17);
        compare(&transported, &f, &compiled.pack(record)?)?;
        assert_eq!(
            original.retained(Derived)?.pack(record)?,
            [7, 24, 49, 0, 64, 2]
        );
        for (p, text, expected) in [(&original, record, [160, 6]), (&ring, &extended, [352, 10])] {
            for (policy, bytes) in [Full, Derived].into_iter().zip(expected) {
                let layout = p.retained(policy)?;
                let data = layout.pack(text)?;
                assert_eq!(layout.payload_bytes(), bytes);
                assert_eq!(data.len(), bytes);
                compare(&layout, &f, &data)?;
                let words = layout.reconstruct(&data)?;
                assert_eq!(layout.expanded_bytes(), size_of_val(words.as_slice()));
                assert_eq!(words.len(), p.wires.len() * layout.limbs());
                let expected: Vec<_> = p.words(text)?.into_iter().flatten().collect();
                assert!(words.into_iter().map(u64::from).eq(expected));
            }
        }
        Ok(())
    }
}

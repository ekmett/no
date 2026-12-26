//! Forward widths for exact expressions and the first failed equation.
use super::{record, Gate, Layout, Plan, Tape};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MagnitudeSource {
    /// A public constant.
    Literal,
    /// A supplied boundary word, including a preexisting gate destination.
    Input,
    /// A fresh sum or a fresh product with a literal operand.
    Derived,
    /// A fresh product retained by the affine tape. Retention alone
    /// supplies no range premise.
    ProductCut,
}

/// A tighter bound available after an exact comparison with a literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeLimit {
    /// Zero-based gate index in the original plan.
    pub gate: usize,
    /// The comparison implies value < 2^bits.
    pub bits: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Magnitude {
    pub source: MagnitudeSource,
    /// Value < 2^bits at introduction. Zero bits means exactly zero.
    pub bits: u32,
    /// Strongest later improvement. Earlier consumers keep their own bounds.
    pub limit: Option<RangeLimit>,
}

impl Magnitude {
    fn current(self) -> u32 {
        self.limit.map_or(self.bits, |limit| limit.bits)
    }
}

// If a width is one, the corresponding natural is at most one.
fn combine(product: bool, a: u32, b: u32) -> Option<u32> {
    match (product, a.min(b)) {
        (true, 0) => Some(0),
        (false, 0) | (true, 1) => Some(a.max(b)),
        (true, _) => a.checked_add(b),
        (false, _) => a.max(b).checked_add(1),
    }
}

#[derive(Clone, Copy)]
struct LiteralWidth {
    bits: u32,
    power_of_two: bool,
}

fn bitlen(digits: &[u64]) -> u32 {
    digits
        .iter()
        .rposition(|&d| d != 0)
        .map_or(0, |i| 16 * i as u32 + digits[i].ilog2() + 1)
}

fn comparison_limit(op: Gate, literals: &[Option<LiteralWidth>]) -> Option<(usize, u32)> {
    let (Gate::Lt([x, k]) | Gate::Le([x, k])) = op else {
        return None;
    };
    let k = literals[k]?;
    let strict = matches!(op, Gate::Lt(_));
    // Ignore the impossible x < 0. This is not a satisfiability test.
    if literals[x].is_some() || (strict && k.bits == 0) {
        return None;
    }
    // bitlen(k-1) differs from bitlen(k) exactly at powers of two.
    Some((x, k.bits - u32::from(strict && k.power_of_two)))
}

// Price the current equation before installing any tighter destination
// bound. Only a true gate justifies using that bound at subsequent gates.
fn advance(op: Gate, widths: &mut [u32], literals: &[Option<LiteralWidth>]) -> Result<u32, String> {
    match op {
        Gate::Eq([x, y]) => Ok(widths[x].max(widths[y])),
        Gate::Add([x, y, z]) | Gate::Mul([x, y, z]) => {
            let rhs = combine(matches!(op, Gate::Mul(_)), widths[x], widths[y])
                .ok_or("magnitude exponent overflow")?;
            let cost = rhs.max(widths[z]);
            if literals[z].is_none() {
                widths[z] = widths[z].min(rhs);
            }
            Ok(cost)
        }
        Gate::Lt(_) | Gate::Le(_) | Gate::Ne(_) => {
            if let Some((x, bits)) = comparison_limit(op, literals) {
                widths[x] = widths[x].min(bits);
            }
            Ok(0)
        }
    }
}

impl Plan {
    fn literal_widths(&self) -> Result<Vec<Option<LiteralWidth>>, String> {
        let mut literals = Vec::with_capacity(self.wires.len());
        for wire in &self.wires {
            literals.push(if let Some(text) = wire {
                let digits = record::digits(text, self.bits / 16)?;
                let bits = bitlen(&digits);
                let power_of_two = digits.iter().map(|d| d.count_ones()).sum::<u32>() == 1;
                Some(LiteralWidth { bits, power_of_two })
            } else {
                None
            });
        }
        Ok(literals)
    }

    /// Return B such that the first false integer equation has absolute
    /// residual below 2^B. This requires a single fixed assignment with
    /// the public literals and every word independently bounded by the
    /// header. Order and disequality gates must hold exactly on that same
    /// assignment. The residual layout also requires exact omitted affine
    /// definitions.
    ///
    /// This plan-only calculation establishes none of those premises.
    /// Later false equations need not satisfy this bound.
    pub fn first_failure_bits(&self, layout: Layout) -> Result<u32, String> {
        let literals = self.literal_widths()?;
        let mut widths: Vec<_> = literals
            .iter()
            .map(|k| k.map_or(self.bits as u32, |k| k.bits))
            .collect();
        let mut bound = 0;
        for (&op, definition) in self.instructions() {
            let cost = advance(op, &mut widths, &literals)?;
            if layout == Layout::Expanded || definition.is_none_or(|d| d.product_cut(self)) {
                bound = bound.max(cost);
            }
        }
        Ok(bound)
    }

    // No.HonestWidths.caps starts from facts true of every accepted
    // assignment, even when the gate appears after an operand's first use.
    pub(crate) fn honest_widths(&self) -> Result<Vec<u32>, String> {
        let literals = self.literal_widths()?;
        let mut widths: Vec<_> = literals
            .iter()
            .map(|k| k.map_or(self.bits as u32, |k| k.bits))
            .collect();
        for &op in &self.gates {
            if let Some((x, bits)) = comparison_limit(op, &literals) {
                widths[x] = widths[x].min(bits);
            } else if let Gate::Mul([x, y, z]) = op {
                // A positive literal product bounds both natural factors.
                // A zero product leaves either factor unrestricted.
                if let Some(k) = literals[z].filter(|k| k.bits != 0) {
                    for i in [x, y] {
                        if literals[i].is_none() {
                            widths[i] = widths[i].min(k.bits);
                        }
                    }
                }
            }
        }
        for &op in &self.gates {
            advance(op, &mut widths, &literals)?;
        }
        Ok(widths)
    }

    /// Scan exact expressions in gate order and return bounds in declaration
    /// order, assuming bounded inputs, exact first-use definitions and exact
    /// comparisons against literals.
    /// Only comparisons preceding a use can narrow its operands. A later
    /// comparison can constrain a computed cut for subsequent uses without
    /// shrinking the width needed to compute the cut itself.
    ///
    /// No intermediate is clipped to the record width. Existing replay
    /// still checks that width on every word. These conditional estimates
    /// cannot replace [Plan::bounds] for arbitrary in-range assignments.
    ///
    /// One scan over the gates, with bounded literal decoding and linear
    /// space in the wire count. An exponent exceeding u32 is an error.
    pub fn forward_magnitudes(&self) -> Result<Vec<Magnitude>, String> {
        use MagnitudeSource::*;
        let literals = self.literal_widths()?;
        let mut wires = Vec::with_capacity(self.wires.len());
        for wire in &literals {
            let (source, bits) = if let Some(k) = wire {
                (Literal, k.bits)
            } else {
                (Input, self.bits as u32)
            };
            wires.push(Magnitude {
                source,
                bits,
                limit: None,
            });
        }
        for (gate, (op, definition)) in self.instructions().enumerate() {
            if let Some(d) = definition {
                let [a, b] = d.inputs.map(|i| wires[i].current());
                let bits = combine(d.product, a, b)
                    .ok_or_else(|| format!("magnitude exponent overflow at gate {gate}"))?;
                wires[d.output] = Magnitude {
                    source: if d.product_cut(self) {
                        ProductCut
                    } else {
                        Derived
                    },
                    bits,
                    limit: None,
                };
            } else if let Some((x, bits)) = comparison_limit(*op, &literals) {
                if bits < wires[x].current() {
                    wires[x].limit = Some(RangeLimit { gate, bits });
                }
            }
        }
        Ok(wires)
    }
}

type RetainedLayout = (Box<[Option<u8>]>, u32);

impl Tape<'_> {
    // Restart from what the bytes enforce on any payload. Recompute
    // literals from the plan even for transported variable caps.
    pub(super) fn retained_layout(&self, caps: &[u32]) -> Result<RetainedLayout, String> {
        if caps.len() != self.wires.len() || caps.iter().any(|&n| n > self.graph.bits as u32) {
            return Err("invalid retained widths".into());
        }
        let mut widths = caps.to_vec();
        let mut lengths = vec![None; self.wires.len()];
        for (i, bits) in widths.iter_mut().enumerate() {
            if self.graph.wires[i].is_some() {
                *bits = bitlen(&self.literals[self.limbs(i)]);
            } else {
                let bytes = bits.div_ceil(8);
                lengths[i] = Some(bytes as u8);
                *bits = 8 * bytes;
            }
        }
        let mut bound = 0;
        for (i, &op) in self.graph.gates.iter().enumerate() {
            let cost = match op {
                Gate::Eq([x, y]) => widths[x].max(widths[y]),
                Gate::Add([x, y, z]) | Gate::Mul([x, y, z]) => {
                    let rhs = combine(matches!(op, Gate::Mul(_)), widths[x], widths[y])
                        .ok_or("magnitude exponent overflow")?;
                    if self.affine(i) && rhs <= self.graph.bits as u32 {
                        // Only a fresh destination can be omitted. Its
                        // computed width applies to every subsequent use.
                        lengths[z] = None;
                        widths[z] = rhs;
                        continue;
                    }
                    // No retained equation can narrow a later operand.
                    rhs.max(widths[z])
                }
                Gate::Lt(_) | Gate::Le(_) | Gate::Ne(_) => continue,
            };
            bound = bound.max(cost);
        }
        Ok((lengths.into_boxed_slice(), bound))
    }
}

#[cfg(test)]
mod tests {
    use super::{combine, Layout, MagnitudeSource::*, Plan, RangeLimit};

    #[test]
    fn first_failure_matches_lean() -> Result<(), String> {
        // Same plans and exponents as No.FirstFailure.bits in FirstFailure.lean.
        // First charge an unconstrained output, then let its true equation
        // constrain later uses. The residual case assumes the omission holds.
        for (text, expanded, residual) in [
            ("NO-NAT-1 512\nv\nk 0\nmul 1 1 0\nmul 0 0 0\n", 512, 0),
            (
                "NO-NAT-1 256\nv\nv\nk 256\nlt 0 2\nle 1 2\nmul 0 1 2\n",
                17,
                17,
            ),
            (
                "NO-NAT-1 512\nv\nv\nk 16\nlt 0 2\nadd 0 0 1\nmul 1 1 2\n",
                512,
                10,
            ),
            ("NO-NAT-1 32\nv\nv\nv\nmul 0 1 2\nmul 2 2 2\n", 64, 64),
            ("NO-NAT-1 16\nv\nv\nk 1\nmul 2 0 1\nmul 2 0 1\n", 16, 16),
            ("NO-NAT-1 16\nv\nv\nk 256\nlt 0 2\nle 1 2\neq 0 1\n", 9, 9),
        ] {
            let plan = Plan::parse(text)?;
            assert_eq!(
                plan.first_failure_bits(Layout::Expanded)?,
                expanded,
                "{text}"
            );
            assert_eq!(
                plan.first_failure_bits(Layout::Residual)?,
                residual,
                "{text}"
            );
        }
        Ok(())
    }

    #[test]
    fn first_failure_uses_only_the_exact_prefix() -> Result<(), String> {
        // Same gates, but the literal comparison can only help when earlier.
        for (gates, expected) in [
            ("lt 0 1\nmul 0 0 0", 16),
            ("mul 0 0 0\nlt 0 1", 1024),
            // An early read prevents omission. If the zero product holds,
            // the subsequent square must be zero even with an aliased output.
            ("ne 0 1\nmul 2 2 0\nmul 0 0 0", 512),
        ] {
            let plan = Plan::parse(&format!("NO-NAT-1 512\nv\nk 256\nk 0\n{gates}\n"))?;
            for layout in [Layout::Expanded, Layout::Residual] {
                assert_eq!(plan.first_failure_bits(layout)?, expected, "{gates}");
            }
        }
        Ok(())
    }

    #[test]
    fn widths_cover_operand_maxima() {
        for a in 0..=63 {
            for b in 0..=63 {
                let x = (1u128 << a) - 1;
                let y = (1u128 << b) - 1;
                assert!(x + y < 1u128 << combine(false, a, b).unwrap());
                assert!(x * y < 1u128 << combine(true, a, b).unwrap());
            }
        }
    }

    #[test]
    fn explicit_limits_apply_only_after_the_comparison() -> Result<(), String> {
        // The first product has no range premise. Its uses straddle
        // a literal comparison, as do the uses of the first input.
        let plan = Plan::parse(
            "NO-NAT-1 512\nv\nv\nv\nv\nv\nv\nk 256\n\
             mul 0 1 2\nmul 2 2 3\nlt 2 6\nmul 2 2 4\nle 0 6\nadd 0 2 5\n",
        )?;
        let m = plan.forward_magnitudes()?;
        assert_eq!(
            m.iter().map(|v| v.bits).collect::<Vec<_>>(),
            [512, 512, 1024, 2048, 16, 10, 9]
        );
        assert_eq!(m[0].limit, Some(RangeLimit { gate: 4, bits: 9 }));
        assert_eq!(m[2].limit, Some(RangeLimit { gate: 2, bits: 8 }));
        assert_eq!(m[2].source, ProductCut);
        assert_eq!(m[5].source, Derived);
        assert!(plan.bounds(1)?.contains(" B=1024 "));
        assert!(plan.record("$boundary 3 5").is_ok());
        let wide = format!("1{}", "0".repeat(150));
        assert!(plan.record(&format!("$boundary {wide} {wide}")).is_err());
        Ok(())
    }

    #[test]
    fn only_first_use_definitions_and_literal_limits() -> Result<(), String> {
        // Destination 0 precedes its operands in declaration order.
        // A comparison, aliases and a repeated writer cannot define a word.
        let plan = Plan::parse(
            "NO-NAT-1 32\nv\nv\nv\nk 0\nk 1\nv\nv\nv\nv\nv\n\
             le 1 2\nadd 3 3 1\nadd 2 2 2\nadd 4 4 3\nadd 1 2 0\nadd 3 3 0\n\
             mul 3 0 5\nadd 5 0 6\nmul 6 4 7\neq 2 3\nne 2 4\nlt 3 2\nmul 2 2 8\n",
        )?;
        let m = plan.forward_magnitudes()?;
        assert_eq!(
            m.iter().map(|v| v.source).collect::<Vec<_>>(),
            [
                Derived, Input, Input, Literal, Literal, Derived, Derived, Derived, ProductCut,
                Input
            ]
        );
        assert_eq!(
            m.iter().map(|v| v.bits).collect::<Vec<_>>(),
            [33, 32, 32, 0, 1, 0, 33, 33, 64, 32]
        );
        assert!(m.iter().all(|v| v.limit.is_none()));
        Ok(())
    }

    #[test]
    fn literal_boundaries() -> Result<(), String> {
        let zero = Plan::parse("NO-NAT-1 16\nv\nv\nk 0\nle 0 2\nlt 1 2\n")?;
        let m = zero.forward_magnitudes()?;
        assert_eq!(m[0].current(), 0);
        assert_eq!(m[1].current(), 16);
        for k in [1u128, 2, 3, 65535, 65536, 65537, 1 << 112, u128::MAX] {
            let plan = Plan::parse(&format!("NO-NAT-1 512\nv\nv\nk 00{k}\nle 0 2\nlt 1 2\n"))?;
            let m = plan.forward_magnitudes()?;
            assert_eq!(m[0].current(), 128 - k.leading_zeros());
            assert_eq!(m[1].current(), 128 - (k - 1).leading_zeros());
        }
        Ok(())
    }

    #[test]
    fn exponent_overflow_does_not_reject_a_valid_record() -> Result<(), String> {
        let mut text = String::from("NO-NAT-1 512\nv\n");
        for i in 0..23 {
            text.push_str(&format!("v\nmul {i} {i} {}\n", i + 1));
        }
        let plan = Plan::parse(&text)?;
        assert_eq!(
            plan.forward_magnitudes().unwrap_err(),
            "magnitude exponent overflow at gate 22"
        );
        // With independently enforced ranges, the first failing square
        // only needs one product of bounded words, even on this deep DAG.
        for layout in [Layout::Expanded, Layout::Residual] {
            assert_eq!(plan.first_failure_bits(layout)?, 1024);
        }
        plan.record("$boundary 1")?;
        Ok(())
    }
}

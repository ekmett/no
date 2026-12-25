//! Forward widths for the exact expression DAG selected by compact replay.
use super::{record, Gate, Plan};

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

impl Plan {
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
        let mut wires = Vec::with_capacity(self.wires.len());
        let mut power_of_two = vec![false; self.wires.len()];
        for (id, wire) in self.wires.iter().enumerate() {
            let (source, bits) = if let Some(text) = wire {
                let digits = record::digits(text, self.bits / 16)?;
                let bits = digits
                    .iter()
                    .rposition(|&d| d != 0)
                    .map_or(0, |i| 16 * i as u32 + digits[i].ilog2() + 1);
                power_of_two[id] = digits.iter().map(|d| d.count_ones()).sum::<u32>() == 1;
                (Literal, bits)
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
            } else if let Gate::Lt([x, k]) | Gate::Le([x, k]) = *op {
                if wires[k].source != Literal || wires[x].source == Literal {
                    continue;
                }
                // bitlen(k-1) differs from bitlen(k) exactly at powers of two.
                // Ignore the impossible x < 0. This is not a satisfiability test.
                let strict = matches!(op, Gate::Lt(_));
                if strict && wires[k].bits == 0 {
                    continue;
                }
                let bits = wires[k].bits - u32::from(strict && power_of_two[k]);
                if bits < wires[x].current() {
                    wires[x].limit = Some(RangeLimit { gate, bits });
                }
            }
        }
        Ok(wires)
    }
}

#[cfg(test)]
mod tests {
    use super::{combine, MagnitudeSource::*, Plan, RangeLimit};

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
        plan.record("$boundary 1")?;
        Ok(())
    }
}

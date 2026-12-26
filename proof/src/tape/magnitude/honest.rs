//! Facts true of every satisfying assignment. Only the byte capacities
//! derived from them survive into replay. Never use them in the scan
//! that bounds the first false equation of an arbitrary assignment.
use super::{combine, comparison_limit, Gate, LiteralWidth, Plan};
use crate::plan::MAX_GATES;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Fact {
    bits: u32, // value < 2^bits, so zero bits forces zero
    positive: bool,
}

// Take the first strict improvement in operand order. The gate itself
// occurs on the changed wire's agenda, so it will have another turn.
// Read every premise from the same snapshot, even for aliased addresses.
fn improve(
    gate: Gate,
    facts: &mut [Fact],
    literals: &[Option<LiteralWidth>],
) -> Result<Option<usize>, String> {
    use Gate::*;
    let ids = gate.reads();
    let (x, y) = (ids[0], ids[1]);
    let (a, b) = (facts[x], facts[y]);
    let refine = |i: usize, bits, positive| {
        let old = facts[i];
        let new = Fact {
            bits: old.bits.min(bits),
            positive: old.positive || positive,
        };
        (literals[i].is_none() && old != new).then_some((i, new))
    };
    let change = match gate {
        Eq(_) => refine(x, b.bits, b.positive).or_else(|| refine(y, a.bits, a.positive)),
        Ne(_) => refine(x, a.bits, b.bits == 0).or_else(|| refine(y, b.bits, a.bits == 0)),
        Lt(_) | Le(_) => {
            let strict = matches!(gate, Lt(_));
            let upper = if strict && b.bits <= 1 { 0 } else { b.bits };
            refine(x, upper, false).or_else(|| refine(y, b.bits, strict || a.positive))
        }
        Add([_, _, z]) | Mul([_, _, z]) => {
            let c = facts[z];
            let mul = matches!(gate, Mul(_));
            let bound = combine(mul, a.bits, b.bits).ok_or("magnitude exponent overflow")?;
            if mul {
                // A nonzero product forces both factors positive. Otherwise
                // only a positive cofactor bounds the opposite operand.
                let factor = |own: Fact, other: Fact| {
                    if x == y {
                        c.bits.div_ceil(2)
                    } else if c.positive || other.positive {
                        c.bits
                    } else {
                        own.bits
                    }
                };
                refine(x, factor(a, b), c.positive)
                    .or_else(|| refine(y, factor(b, a), c.positive))
                    .or_else(|| refine(z, bound, a.positive && b.positive))
            } else {
                let upper = c.bits.saturating_sub(u32::from(x == y));
                refine(x, upper, c.positive && (x == y || b.bits == 0))
                    .or_else(|| refine(y, upper, c.positive && (x == y || a.bits == 0)))
                    .or_else(|| refine(z, bound, a.positive || b.positive))
            }
        }
    };
    Ok(change.map(|(i, fact)| {
        facts[i] = fact;
        i
    }))
}

impl Plan {
    pub(crate) fn honest_widths(&self) -> Result<Vec<u32>, String> {
        let literals = self.literal_widths()?;
        let mut facts: Vec<_> = literals
            .iter()
            .map(|k| Fact {
                bits: k.map_or(self.bits as u32, |k| k.bits),
                positive: k.is_some_and(|k| k.bits != 0),
            })
            .collect();

        // Reverse incidence lists shared by all visits. Keep duplicate
        // occurrences and prepend as in the Lean agenda. No per-wire
        // vectors and no recursion, even for a long dependency chain.
        const END: u16 = u16::MAX;
        const _: () = assert!(3 * MAX_GATES <= END as usize);
        let mut head = vec![END; facts.len()];
        let mut links = Vec::with_capacity(3 * self.gates.len());
        for (j, &gate) in self.gates.iter().enumerate() {
            // Preserve bitlen(k-1) for a strict upper literal bound.
            if let Some((i, bits)) = comparison_limit(gate, &literals) {
                facts[i].bits = facts[i].bits.min(bits);
            }
            for &i in gate.reads() {
                if literals[i].is_none() {
                    links.push((j as u16, head[i]));
                    head[i] = (links.len() - 1) as u16;
                }
            }
        }

        // Start in source order. Every strict change pushes one incidence
        // list before the remaining work. Per wire there can be at most
        // header-width decreases and one transition to known positive.
        let mut pending = Vec::new();
        for &first in &self.gates {
            let mut gate = first;
            loop {
                if let Some(i) = improve(gate, &mut facts, &literals)? {
                    pending.push(head[i]);
                }
                let Some(cursor) = pending.pop() else { break };
                let (j, rest) = links[usize::from(cursor)];
                if rest != END {
                    pending.push(rest);
                }
                gate = self.gates[usize::from(j)];
            }
        }
        Ok(facts.into_iter().map(|f| f.bits).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::Plan;
    use crate::{plan::MAX_WIRES, Layout, RetainedWidths::Derived};
    use std::fmt::Write;

    #[test]
    fn zero_and_positive_cofactors() -> Result<(), String> {
        // A bounded product does not by itself bound either operand.
        // Adding zero transports positivity backwards from wire 6.
        let plan = "NO-NAT-1 256\nv\nv\nv\nv\nk 256\nk 0\nv\n\
                    mul 0 1 2\nle 2 3\nlt 3 4\nadd 1 5 6\n";
        let p = Plan::parse(plan)?;
        assert_eq!(p.honest_widths()?, [256, 256, 8, 8, 9, 0, 256]);
        let huge = format!("1{}", "0".repeat(70));
        p.retained(Derived)?
            .pack(&format!("$values {huge} 0 0 0 0"))?;
        let p = Plan::parse(&format!("{plan}ne 6 5\n"))?;
        assert_eq!(p.honest_widths()?, [8, 256, 8, 8, 9, 0, 256]);
        p.retained(Derived)?
            .pack(&format!("$values 0 {huge} 0 0 {huge}"))?;
        let p = Plan::parse(&format!("{plan}ne 6 5\nlt 5 0\n"))?;
        assert_eq!(p.honest_widths()?, [8, 8, 8, 8, 9, 0, 8]);
        assert_eq!(p.first_failure_bits(Layout::Expanded)?, 512);
        let ring = p.compile_ring()?;
        assert_eq!(ring.retained()?.divisor_cap()?, 0);
        for (x, y) in [(1, 255), (3, 85), (127, 2), (255, 1)] {
            let bytes = ring.pack(&format!("$values {x} {y} {} 255 {y}", x * y))?;
            ring.retained()?.reconstruct(&bytes)?;
        }
        Ok(())
    }

    #[test]
    fn aliases_cycles_and_variable_comparisons() -> Result<(), String> {
        let p = Plan::parse("NO-NAT-1 512\nv\nv\nadd 0 0 0\nmul 1 1 1\n")?;
        assert_eq!(p.honest_widths()?, [0, 1]);
        for x in [0, 1] {
            assert_eq!(p.retained(Derived)?.pack(&format!("$values 0 {x}"))?, [x]);
        }
        let p = Plan::parse(
            "NO-NAT-1 256\nv\nv\nv\nv\nk 512\nk 1\n\
             add 0 0 1\nle 1 4\nlt 2 3\neq 3 5\n",
        )?;
        assert_eq!(p.honest_widths()?, [9, 10, 0, 1, 10, 1]);
        p.retained(Derived)?.pack("$values 256 512 0 1")?;
        Ok(())
    }

    #[test]
    fn last_equality_reaches_every_earlier_sum() -> Result<(), String> {
        let mut text = format!("NO-NAT-1 512\n{}k 0\nk 255\n", "v\n".repeat(MAX_WIRES - 2));
        let zero = MAX_WIRES - 2;
        for i in 0..zero - 1 {
            writeln!(text, "add {i} {zero} {}", i + 1).unwrap();
        }
        writeln!(text, "eq {} {}", zero - 1, zero + 1).unwrap();
        let p = Plan::parse(&text)?;
        assert!(p.honest_widths()?[..zero].iter().all(|&w| w == 8));
        Ok(())
    }
}

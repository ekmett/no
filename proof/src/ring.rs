//! Integer comparison lowering. See No.Compare.basis_iff and
//! No.Compare.compile_iff in formal/CompareBasis.lean and Compare.lean.
//! No.CompareWidths.decoded justifies transporting honest widths. Omission
//! still requires safe replay on *all* payloads of the rounded byte lengths.
use crate::{
    opening::full_line,
    plan::{Gate, Plan, MAX_GATES, MAX_PLAN_BYTES, MAX_WIRES},
    Retained,
};
use std::{collections::HashMap, fmt::Write};

/// A ring-only plan with the original plan's widths and comparison recipe.
/// Its digest identifies the canonical compiled text. Keep the source
/// statement for binding. This is an exact integer encoding and does not
/// establish comparisons by reducing operands modulo a prime.
pub struct RingPlan<'a> {
    source: Source<'a>,
    compiled: Plan,
    caps: Vec<u32>,
    scratch: Vec<Gate>,
}

// A one-shot caller borrows its input. Padded Gold admission owns
// the checked source and its comparison recipe for later use.
enum Source<'a> {
    Borrowed(&'a Plan),
    #[cfg(feature = "experimental-gold")]
    Owned(Box<Plan>),
}

#[derive(Default)]
struct Facts {
    // Indexed by x > y, so a reflexive order is also its own reverse.
    order: [bool; 2],
    apart: bool,
}

fn pair(x: usize, y: usize) -> (usize, usize) {
    (x.min(y), x.max(y))
}

// Collect facts about addresses, never about their values. Remove each
// group at its first use, preserving that orientation for symmetric facts.
fn basis(gates: &[Gate]) -> Vec<Gate> {
    use Gate::*;
    let mut groups = HashMap::<_, Facts>::new();
    for &g in gates {
        if let Le([x, y]) | Lt([x, y]) | Ne([x, y]) = g {
            let facts = groups.entry(pair(x, y)).or_default();
            facts.order[usize::from(x > y)] |= !matches!(g, Ne(_));
            facts.apart |= !matches!(g, Le(_));
        }
    }
    let mut out = Vec::with_capacity(gates.len());
    for &g in gates {
        let (Le([x, y]) | Lt([x, y]) | Ne([x, y])) = g else {
            out.push(g);
            continue;
        };
        let Some(f) = groups.remove(&pair(x, y)) else {
            continue;
        };
        let forward = f.order[usize::from(x > y)];
        let reverse = f.order[usize::from(y > x)];
        match (forward, reverse, f.apart) {
            (true, true, false) => out.push(Eq([x, y])),
            (true, true, true) => {
                out.push(Lt([x, y]));
                if x != y {
                    out.push(Le([y, x]));
                }
            }
            (false, false, _) => out.push(Ne([x, y])),
            _ => {
                let ids = if forward { [x, y] } else { [y, x] };
                out.push(if f.apart { Lt(ids) } else { Le(ids) });
            }
        }
    }
    out
}

impl Plan {
    /// Compile in public first-use order before seeing any assignment.
    /// The lowered text must itself fit NO-NAT-1 (4096 slots, 16384 gates,
    /// 256 KiB). All original slots, including literals, remain a prefix.
    pub fn compile_ring(&self) -> Result<RingPlan<'_>, String> {
        use Gate::*;
        let z = self.wires.len();
        // Opposing weak orders can reduce to equality. Reserve the
        // shared literals exactly when the reduced basis needs scratch.
        let reduced = basis(&self.gates);
        let constants = reduced.iter().any(|g| g.row().is_none());
        if constants && z + 2 > MAX_WIRES {
            return Err("no room for ring constants".into());
        }
        let mut caps = self.honest_widths()?;
        if constants {
            caps.extend([0, 1]);
        }
        let first = caps.len();
        let mut scratch = Vec::new();
        let mut gates = Vec::new();
        for g in reduced {
            let b = caps.len();
            match g {
                Le([x, y]) => {
                    gates.push(Add([x, b, y]));
                    caps.push(caps[y]);
                }
                Lt([x, y]) => {
                    gates.extend([Add([x, b, y]), Add([z + 1, b + 1, b])]);
                    caps.extend([caps[y], caps[y]]);
                }
                Ne([x, y]) => {
                    gates.extend([
                        Add([x, b, b + 2]),
                        Add([y, b + 1, b + 2]),
                        Mul([b, b + 1, z]),
                        Add([b, b + 1, b + 3]),
                        Add([z + 1, b + 4, b + 3]),
                    ]);
                    // At most one directed slack is positive.
                    let both = caps[x].max(caps[y]);
                    caps.extend([caps[y], caps[x], both, both, both]);
                }
                Add(_) | Mul(_) | Eq(_) => gates.push(g),
            }
            if caps.len() > MAX_WIRES || gates.len() > MAX_GATES {
                return Err("ring tape too large".into());
            }
            if caps.len() > b {
                scratch.push(g);
            }
        }
        let text = render(self, caps.len() - first, &gates)?;
        let compiled = Plan::parse(&text)?;
        Ok(RingPlan {
            source: Source::Borrowed(self),
            compiled,
            caps,
            scratch,
        })
    }
}

// Reuse the plan reader to set the digest and check the final addresses.
// Unlike the source language, Compare.render groups slots before gates.
fn render(source: &Plan, extra: usize, gates: &[Gate]) -> Result<String, String> {
    render_slots(source.bits, &source.wires, extra, gates).map_err(String::from)
}

// Only this physical limit permits a different limb expansion.
// Ordinary comparison lowering still reports it as a hard error.
pub(crate) struct TooLarge;

impl From<TooLarge> for String {
    fn from(_: TooLarge) -> Self {
        "ring statement exceeds 256 KiB".into()
    }
}

pub(crate) fn render_slots(
    bits: usize,
    wires: &[Option<String>],
    extra: usize,
    gates: &[Gate],
) -> Result<String, TooLarge> {
    let mut text = format!("NO-NAT-1 {bits}\n");
    for wire in wires {
        if let Some(literal) = wire {
            let n = literal.trim_start_matches('0');
            writeln!(text, "k {}", if n.is_empty() { "0" } else { n }).unwrap();
        } else {
            text.push_str("v\n");
        }
        if text.len() > MAX_PLAN_BYTES {
            return Err(TooLarge);
        }
    }
    if extra != 0 {
        text.push_str("k 0\nk 1\n");
    }
    for _ in 0..extra {
        text.push_str("v\n");
    }
    for g in gates {
        text.push_str(g.name());
        for id in g.reads() {
            write!(text, " {id}").unwrap();
        }
        text.push('\n');
        if text.len() > MAX_PLAN_BYTES {
            return Err(TooLarge);
        }
    }
    Ok(text)
}

#[cfg(feature = "experimental-gold")]
impl Plan {
    pub(crate) fn into_ring(self) -> Result<RingPlan<'static>, String> {
        let RingPlan {
            compiled,
            caps,
            scratch,
            ..
        } = self.compile_ring()?;
        Ok(RingPlan {
            source: Source::Owned(Box::new(self)),
            compiled,
            caps,
            scratch,
        })
    }
}

impl RingPlan<'_> {
    pub(crate) fn source(&self) -> &Plan {
        match &self.source {
            Source::Borrowed(p) => p,
            #[cfg(feature = "experimental-gold")]
            Source::Owned(p) => p,
        }
    }

    /// The ordinary compiled integer plan. Calling Plan::retained directly
    /// on it loses bounds established by comparisons on the source.
    pub fn plan(&self) -> &Plan {
        &self.compiled
    }

    /// Compute the compiled omission policy using transported source bounds.
    pub fn retained(&self) -> Result<Retained<'_>, String> {
        self.compiled.retained_from_caps(&self.caps)
    }

    /// Check one full source $values line, append the unique comparison
    /// witnesses, then check and pack the full ring assignment. Reconstruct
    /// the returned bytes with this same RingPlan's retained layout.
    pub fn pack(&self, source_values: &str) -> Result<Vec<u8>, String> {
        let words = self.lift(source_values)?;
        self.retained()?.pack_words(&words)
    }

    pub(crate) fn lift(&self, input: &str) -> Result<Vec<u16>, String> {
        let source = self.source().words(full_line(input)?)?;
        self.source().check_words(&source, |_| true)?;
        let n = self.compiled.bits / 16;
        let mut words = vec![0u16; n * self.caps.len()];
        for (dst, &digit) in words.iter_mut().zip(source.iter().flatten()) {
            *dst = digit as u16;
        }
        if self.scratch.is_empty() {
            debug_assert_eq!(self.caps.len(), source.len());
            return Ok(words);
        }
        let one = (source.len() + 1) * n;
        words[one] = 1;
        let mut tail = &mut words[one + n..];
        for &g in &self.scratch {
            match g {
                Gate::Le([x, y]) | Gate::Lt([x, y]) => {
                    difference(&source[y], &source[x], false, &mut tail[..n])?;
                    tail = &mut tail[n..];
                    if matches!(g, Gate::Lt(_)) {
                        difference(&source[y], &source[x], true, &mut tail[..n])?;
                        tail = &mut tail[n..];
                    }
                }
                Gate::Ne([x, y]) => {
                    let (a, b) = (&source[x], &source[y]);
                    let (hi, lo, slot) = if a.iter().rev().gt(b.iter().rev()) {
                        (a, b, n)
                    } else {
                        (b, a, 0)
                    };
                    // [y-x, x-y, max(x,y), |x-y|, |x-y|-1] in naturals.
                    // The smaller directed difference is already zero.
                    difference(hi, lo, false, &mut tail[slot..slot + n])?;
                    tail.copy_within(slot..slot + n, 3 * n);
                    for (dst, &digit) in tail[2 * n..3 * n].iter_mut().zip(hi) {
                        *dst = digit as u16;
                    }
                    difference(hi, lo, true, &mut tail[4 * n..5 * n])?;
                    tail = &mut tail[5 * n..];
                }
                _ => unreachable!("scratch entries are comparisons"),
            }
        }
        debug_assert!(tail.is_empty());
        Ok(words)
    }
}

// The source checker has established hi >= lo + borrow. Subtract across
// all base-65536 digits, including the borrow for a strict comparison.
fn difference(hi: &[u64], lo: &[u64], mut borrow: bool, out: &mut [u16]) -> Result<(), String> {
    for ((&a, &b), digit) in hi.iter().zip(lo).zip(out) {
        let value = a as i32 - b as i32 - i32::from(borrow);
        *digit = value as u16;
        borrow = value < 0;
    }
    if borrow {
        Err("negative ring slack".into())
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests;

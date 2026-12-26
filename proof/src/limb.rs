//! Lower a checked ring plan to ordinary, smaller-width NO-NAT-1 gates.
//! Each column has at most five products of 117-bit digits and one carry.
//! Even 5 * (2^117)^2 fits in 240 bits. No operation wraps.
use crate::{
    plan::{Gate, MAX_GATES, MAX_WIRES},
    record, ring, Plan,
};
use std::fmt::Write;

const WIDTH: usize = 240;
const DIGIT: usize = 117;
const RADIX: u128 = 1 << DIGIT;
const POOL: usize = 6;
type Word = [u16; WIDTH / 16];

fn word(value: u128) -> Word {
    let mut out = [0; WIDTH / 16];
    for (digit, pair) in out.iter_mut().zip(value.to_le_bytes().chunks_exact(2)) {
        *digit = u16::from_le_bytes([pair[0], pair[1]]);
    }
    out
}

fn decimal(x: &Word) -> String {
    no_numbers::decimal_limbs(
        x.chunks(2)
            .map(|p| u32::from(p[0]) | (u32::from(p.get(1).copied().unwrap_or(0)) << 16))
            .collect(),
    )
}

// The last slice can contain fewer than DIGIT bits. Source words have
// already passed the original width check. Carries use all 123 high bits.
fn slice<T: Copy + Into<u64>>(xs: &[T], start: usize, width: usize) -> u128 {
    let end = (start + width).min(16 * xs.len());
    (start..end).rev().fold(0, |acc, i| {
        (acc << 1) | u128::from((xs[i / 16].into() >> (i % 16)) & 1)
    })
}

// Each private recipe uses only the checked ring assignment or earlier
// cells. The verifier never reads a recipe or a supplied intermediate.
enum Cell {
    Literal(Word),
    Digit(usize, usize),
    Gap(usize, usize),
    Sum(usize, usize),
    Product(usize, usize),
    Carry(usize),
}

struct Builder {
    m: usize,
    bits: usize,
    cells: Vec<Cell>,
    gates: Vec<Gate>,
}

impl Builder {
    // Counts are computed from the already bounded ring plan. Reject
    // before allocating the digit arrays or any convolution rows.
    fn cost(
        p: &Plan,
        bytes: usize,
        end: usize,
        m: usize,
        inputs: usize,
    ) -> Result<(usize, usize), String> {
        let private = m * inputs;
        let mut slots = POOL + m * end + private + 2 * bytes.div_ceil(31) + 2;
        let mut gates = private;
        for g in &p.gates {
            let (space, rows) = match g {
                Gate::Eq(_) => (0, m),
                Gate::Add(_) => (5 * m - 4, 5 * m - 3),
                Gate::Mul(_) => (m * m + 4 * m - 4, m * m + m * (m + 1) / 2 + 3 * m - 3),
                _ => return Err("expected a comparison-lowered plan".into()),
            };
            slots += space;
            gates += rows;
        }
        Ok((slots, gates))
    }

    fn push(&mut self, cell: Cell) -> usize {
        let j = self.cells.len();
        self.cells.push(cell);
        j
    }

    fn bound(&mut self, x: usize, limit: usize) {
        let slack = self.push(Cell::Gap(limit, x));
        self.gates.push(Gate::Add([x, slack, limit]));
    }

    fn product(&mut self, x: usize, y: usize) -> usize {
        let z = self.push(Cell::Product(x, y));
        self.gates.push(Gate::Mul([x, y, z]));
        z
    }

    fn sum(&mut self, terms: &[usize]) -> usize {
        if terms.len() == 1 {
            return terms[0];
        }
        let (left, right) = terms.split_at(terms.len().div_ceil(2));
        let x = self.sum(left);
        let y = self.sum(right);
        let z = self.push(Cell::Sum(x, y));
        self.gates.push(Gate::Add([x, y, z]));
        z
    }

    // The six fixed slots hold zero, one, the radix, full and top
    // digit maxima, and the uniform multiplication carry maximum.
    // Digit cells keep their original physical order. All complements
    // follow them, so no multiplication operand is a destination.
    fn inputs(&mut self, p: &Plan, end: usize) -> Result<(), String> {
        let top = self.bits - DIGIT * (self.m - 1);
        for k in [
            0,
            1,
            RADIX,
            RADIX - 1,
            (1 << top) - 1,
            (self.m as u128) * RADIX - 1,
        ] {
            self.push(Cell::Literal(word(k)));
        }
        for (i, slot) in p.wires[..end].iter().enumerate() {
            let digits = slot
                .as_ref()
                .map(|text| record::digits(text, self.bits / 16))
                .transpose()?;
            for j in 0..self.m {
                self.push(match &digits {
                    Some(ds) => Cell::Literal(word(slice(ds, j * DIGIT, DIGIT))),
                    None => Cell::Digit(i, j),
                });
            }
        }
        for (i, slot) in p.wires[..end].iter().enumerate() {
            if slot.is_none() {
                for j in 0..self.m {
                    self.bound(POOL + self.m * i + j, if j + 1 == self.m { 4 } else { 3 });
                }
            }
        }
        Ok(())
    }

    fn gate(&mut self, op: Gate) {
        let m = self.m;
        let first = |x: usize| POOL + m * x;
        let [x, y, z] = match op {
            Gate::Eq([x, y]) => {
                for j in 0..m {
                    self.gates.push(Gate::Eq([first(x) + j, first(y) + j]));
                }
                return;
            }
            Gate::Add(ids) | Gate::Mul(ids) => ids.map(first),
            _ => unreachable!("preflight checked the ring basis"),
        };
        let mul = matches!(op, Gate::Mul(_));
        // Any nonzero term in the high triangle already overflows.
        if mul {
            for a in 0..m {
                for b in m - a..m {
                    self.gates.push(Gate::Mul([x + a, y + b, 0]));
                }
            }
        }
        let mut carry = None;
        for k in 0..m {
            let mut terms = if mul {
                (0..=k)
                    .map(|a| self.product(x + a, y + k - a))
                    .collect::<Vec<_>>()
            } else {
                vec![x + k, y + k]
            };
            terms.extend(carry);
            let total = self.sum(&terms);
            if k + 1 == m {
                // No carry may escape the original high digit.
                self.gates.push(Gate::Eq([total, z + k]));
            } else {
                let next = self.push(Cell::Carry(total));
                self.bound(next, if mul { 5 } else { 1 });
                let scaled = self.product(2, next);
                self.gates.push(Gate::Add([z + k, scaled, total]));
                carry = Some(next);
            }
        }
    }

    // Split each leading-one 31-byte public word into low and high
    // 240-bit pieces. The original bytes include any final newline.
    fn bind(&mut self, text: &[u8]) {
        for chunk in text.chunks(31) {
            let mut bytes = [0; 32];
            for (slot, &b) in bytes.iter_mut().zip(chunk.iter().rev()) {
                *slot = b;
            }
            bytes[chunk.len()] = 1;
            let low = std::array::from_fn(|i| u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]]));
            self.push(Cell::Literal(low));
            self.push(Cell::Literal(word(
                u16::from_le_bytes([bytes[30], bytes[31]]).into(),
            )));
        }
        self.push(Cell::Literal(word(text.len().div_ceil(31) as u128)));
        self.push(Cell::Literal(word(2)));
    }
}

pub(crate) struct Lowered {
    pub(crate) plan: Plan,
    pub(crate) encoder: Encoder,
}

pub(crate) struct Encoder {
    limbs: usize,
    cells: Vec<Cell>,
}

impl Lowered {
    pub(crate) fn build(p: &Plan, source: &[u8]) -> Result<Self, String> {
        let inputs = p.wires.iter().filter(|x| x.is_none()).count();
        let m = p.bits.div_ceil(DIGIT);
        let full = p.wires.len();
        let cost = Builder::cost(p, source.len(), full, m, inputs)?;
        if let Some(q) = Self::candidate(p, source, full, p.bits, cost)? {
            return Ok(q);
        }

        // Gate::reads includes destinations. Omit only unused trailing
        // literals, keeping the full public binding and original stride.
        let mut end = p
            .wires
            .iter()
            .rposition(Option::is_none)
            .map_or(0, |i| i + 1);
        for &i in p.gates.iter().flat_map(Gate::reads) {
            end = end.max(i + 1);
        }
        let trimmed = (cost.0 - m * (full - end), cost.1);
        if end < full {
            if let Some(q) = Self::candidate(p, source, end, p.bits, trimmed)? {
                return Ok(q);
            }
        }

        // Even one digit needs the pool, retained cells, complements
        // and full public binding. Otherwise skip width inference.
        let minimum = POOL + end + inputs + 2 * source.len().div_ceil(31) + 2;
        if minimum <= MAX_WIRES {
            let widths = p.honest_widths()?;
            let peak = widths[..end].iter().copied().max().unwrap_or(0) as usize;
            let bits = peak.max(1).next_multiple_of(16);
            if bits < p.bits {
                // The top-bound literal can shrink even at the same digit count.
                let narrow = bits.div_ceil(DIGIT);
                let cost = if narrow == m {
                    trimmed
                } else {
                    Builder::cost(p, source.len(), end, narrow, inputs)?
                };
                if let Some(q) = Self::candidate(p, source, end, bits, cost)? {
                    return Ok(q);
                }
            }
        }
        Err("limb expansion exceeds plan capacity".into())
    }

    // None means a capacity limit only. Never recover from an invalid
    // literal, unsupported gate or failed parse by changing the layout.
    fn candidate(
        p: &Plan,
        source: &[u8],
        end: usize,
        bits: usize,
        (slots, gates): (usize, usize),
    ) -> Result<Option<Self>, String> {
        if slots > MAX_WIRES || gates > MAX_GATES {
            return Ok(None);
        }
        let mut b = Builder {
            m: bits.div_ceil(DIGIT),
            bits,
            cells: Vec::with_capacity(slots),
            gates: Vec::with_capacity(gates),
        };
        b.inputs(p, end)?;
        for &g in &p.gates {
            b.gate(g);
        }
        b.bind(source);
        let slots = b
            .cells
            .iter()
            .map(|cell| match cell {
                Cell::Literal(v) => Some(decimal(v)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let text = match ring::render_slots(WIDTH, &slots, 0, &b.gates) {
            Ok(text) => text,
            Err(ring::TooLarge) => return Ok(None),
        };
        let plan = Plan::parse(&text)?;
        Ok(Some(Self {
            plan,
            encoder: Encoder {
                limbs: b.bits / 16,
                cells: b.cells,
            },
        }))
    }
}

impl Encoder {
    pub(crate) fn encode(&self, bits: usize, source: &[u16]) -> Result<String, String> {
        let mut words: Vec<Word> = Vec::with_capacity(self.cells.len());
        let mut record = String::from("$values");
        let n = bits / 16;
        for cell in &self.cells {
            let value = match *cell {
                Cell::Literal(v) => {
                    words.push(v);
                    continue;
                }
                Cell::Digit(i, j) => {
                    // The checked ring keeps its original physical stride.
                    // Never silently discard a nonzero high limb.
                    let input = &source[n * i..n * (i + 1)];
                    if self.limbs < n && j == 0 && input[self.limbs..].iter().any(|&x| x != 0) {
                        return Err("limb bound exceeded".into());
                    }
                    word(slice(input, j * DIGIT, DIGIT))
                }
                Cell::Gap(k, x) => {
                    let limit = slice(&words[k], 0, 128);
                    word(
                        limit
                            .checked_sub(slice(&words[x], 0, 128))
                            .ok_or("limb bound exceeded")?,
                    )
                }
                Cell::Carry(t) => word(slice(&words[t], DIGIT, WIDTH - DIGIT)),
                Cell::Sum(x, y) | Cell::Product(x, y) => {
                    let result =
                        record::arithmetic(matches!(cell, Cell::Product(..)), &words[x], &words[y])
                            .ok_or("limb arithmetic overflow")?;
                    std::array::from_fn(|i| result[i] as u16)
                }
            };
            write!(record, " {}", decimal(&value)).unwrap();
            words.push(value);
        }
        record.push('\n');
        Ok(record)
    }
}

#[cfg(test)]
mod tests;

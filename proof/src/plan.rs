//! The NO-NAT-1 wire language. All addresses refer to prior declarations.
//! The late-field and comparison backends consume the same checked
//! instructions. Declaration order also determines comparison registers.

use crate::record::digits;

pub(crate) const MAX_WIRES: usize = 4096;
pub(crate) const MAX_GATES: usize = 16384;
pub(crate) const MAX_PLAN_BYTES: usize = 262144;

/// Select the committed rows of an exact arithmetic plan. Both layouts
/// retain the same private inputs, wire addresses and integer commitment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    /// Commit every ring gate, including deterministic definitions.
    Expanded,
    /// Commit only the ring obligations left after bounded affine replay.
    Residual,
}

pub struct Plan {
    pub(crate) bits: usize,
    pub(crate) wires: Vec<Option<String>>,
    pub(crate) gates: Vec<Gate>,
    digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Gate {
    Eq([usize; 2]),
    Ne([usize; 2]),
    Lt([usize; 2]),
    Le([usize; 2]),
    Add([usize; 3]),
    Mul([usize; 3]),
}

// The three data column sources and the nonzero selector. Missing reads
// denote field zero. This is the layout of No.Wiring in the Lean model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Row {
    pub data: [Option<usize>; 3],
    pub selector: usize,
}

impl Row {
    /// Equality reads zero in the middle column. The two opcode columns
    /// are public and exactly one is active on each committed ring row.
    pub(crate) fn gather<T: Copy>(self, zero: T, one: T, mut at: impl FnMut(usize) -> T) -> [T; 5] {
        let mut row = [zero; 5];
        for (value, id) in row.iter_mut().zip(self.data) {
            if let Some(i) = id {
                *value = at(i);
            }
        }
        row[3 + self.selector] = one;
        row
    }
}

impl Gate {
    pub(crate) fn reads(&self) -> &[usize] {
        match self {
            Self::Eq(ids) | Self::Ne(ids) | Self::Lt(ids) | Self::Le(ids) => ids,
            Self::Add(ids) | Self::Mul(ids) => ids,
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Eq(_) => "eq",
            Self::Ne(_) => "ne",
            Self::Lt(_) => "lt",
            Self::Le(_) => "le",
            Self::Add(_) => "add",
            Self::Mul(_) => "mul",
        }
    }

    pub(crate) fn row(self) -> Option<Row> {
        Some(match self {
            Self::Eq([x, y]) => Row {
                data: [Some(x), None, Some(y)],
                selector: 0,
            },
            Self::Add(ids) => Row {
                data: ids.map(Some),
                selector: 0,
            },
            Self::Mul(ids) => Row {
                data: ids.map(Some),
                selector: 1,
            },
            Self::Ne(_) | Self::Lt(_) | Self::Le(_) => return None,
        })
    }

    pub(crate) fn error(self) -> String {
        format!("incorrect {} at {:?}", self.name(), self.reads())
    }
}

pub(crate) enum Instruction<'a> {
    Wire(Option<&'a str>),
    Gate(Gate),
}

pub(crate) fn instructions(
    source: &str,
) -> Result<(usize, impl Iterator<Item = Result<Instruction<'_>, String>>), String> {
    if source.len() > MAX_PLAN_BYTES {
        return Err("statement exceeds 256 KiB".into());
    }
    let mut lines = source.lines();
    let bits = lines
        .next()
        .and_then(|s| s.strip_prefix("NO-NAT-1 "))
        .and_then(|s| s.parse::<usize>().ok())
        .ok_or("invalid tape header")?;
    if !(16..=512).contains(&bits) || !bits.is_multiple_of(16) {
        return Err("invalid word size".into());
    }
    let mut wires = 0;
    let mut gates = 0;
    let instructions = lines.map(move |line| {
        let mut fields = line.split_whitespace();
        let op = fields.next().ok_or("missing operation")?;
        let mut wire = || {
            fields
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&i| i < wires)
                .ok_or("invalid checkpoint address")
        };
        let event = match op {
            "v" => Instruction::Wire(None),
            "k" => Instruction::Wire(Some(fields.next().ok_or("missing constant")?)),
            "eq" => Instruction::Gate(Gate::Eq([wire()?, wire()?])),
            "ne" => Instruction::Gate(Gate::Ne([wire()?, wire()?])),
            "lt" => Instruction::Gate(Gate::Lt([wire()?, wire()?])),
            "le" => Instruction::Gate(Gate::Le([wire()?, wire()?])),
            "add" => Instruction::Gate(Gate::Add([wire()?, wire()?, wire()?])),
            "mul" => Instruction::Gate(Gate::Mul([wire()?, wire()?, wire()?])),
            _ => return Err("unknown operation".to_string()),
        };
        if fields.next().is_some() {
            return Err(format!("too many operands for {op}"));
        }
        match event {
            Instruction::Wire(_) => wires += 1,
            Instruction::Gate(_) => gates += 1,
        }
        if wires > MAX_WIRES || gates > MAX_GATES {
            return Err("tape too large".into());
        }
        Ok(event)
    });
    Ok((bits, instructions))
}

impl Plan {
    /// Validate declarations and gate addresses. The digest covers the
    /// exact input, including whitespace and declarations between gates.
    pub fn parse(source: &str) -> Result<Self, String> {
        let (bits, sequence) = instructions(source)?;
        let mut wires = Vec::new();
        let mut gates = Vec::new();
        for instruction in sequence {
            match instruction? {
                Instruction::Wire(value) => {
                    if let Some(s) = value {
                        digits(s, bits / 16)?;
                    }
                    wires.push(value.map(str::to_owned));
                }
                Instruction::Gate(gate) => gates.push(gate),
            }
        }
        if !wires.iter().any(Option::is_none) || gates.is_empty() {
            return Err("empty tape".into());
        }
        Ok(Self {
            bits,
            wires,
            gates,
            digest: *blake3::hash(source.as_bytes()).as_bytes(),
        })
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }
}

//! STARKs for the bounded natural-number IR. Public coefficients and the
//! complete wiring are transcript inputs. The verifier never sees the
//! assignment file. Winterfell's trace is unmasked, so treat all data as public.
#[path = "record.rs"]
pub mod record;
#[path = "tiles.rs"]
pub mod tiles;
use super::{Coin, Engine, Hash, Tree, B};
use std::{
    fs,
    io::{self, Read},
};
use winterfell::{
    math::{FieldElement, ToElements},
    AcceptableOptions, Air, AirContext, Assertion, EvaluationFrame, Proof, ProofOptions, Prover,
    TraceInfo, TraceTable, TransitionConstraintDegree as Degree,
};

const LEN: usize = 32;
const RADIX: u64 = 1 << 16;
const LAST: usize = LEN - 2;

#[derive(Clone, Copy)]
enum Cell {
    Const(u64),
    Column(usize),
}
impl Cell {
    fn get<E: FieldElement + From<B>>(self, row: &[E]) -> E {
        match self {
            Self::Const(n) => E::from(B::new(n)),
            Self::Column(i) => row[i],
        }
    }
}
#[derive(Clone, Copy)]
enum Gate {
    Equal(usize, usize),
    Different(usize, usize, usize),
    Add {
        x: usize,
        y: usize,
        z: usize,
        carry: usize,
        slack: bool,
        strict: bool,
    },
    Mul {
        x: usize,
        y: usize,
        z: usize,
        carry: usize,
    },
}
#[derive(Clone)]
struct Plan {
    source: String,
    limbs: usize,
    words: Vec<Vec<Cell>>,
    inputs: Vec<usize>,
    gates: Vec<Gate>,
    // Each checked register has an accumulator and a bit column.
    registers: Vec<(usize, usize)>,
    width: usize,
}

fn digits(text: &str, n: usize) -> Result<Vec<u64>, String> {
    if text.is_empty() || !text.bytes().all(|x| x.is_ascii_digit()) || text.len() > 160 {
        return Err("invalid natural literal".into());
    }
    let mut v = vec![0; n];
    for digit in text.bytes() {
        let mut c = u64::from(digit - b'0');
        for x in &mut v {
            let y = *x * 10 + c;
            *x = y % RADIX;
            c = y / RADIX;
        }
        if c != 0 {
            return Err("natural exceeds statement width".into());
        }
    }
    Ok(v)
}

impl Plan {
    fn regs(&mut self, n: usize, bits: usize) -> usize {
        let first = self.width;
        for _ in 0..n {
            self.registers.push((self.width, bits));
            self.width += 2;
        }
        first
    }
    fn unknown(&mut self) -> usize {
        let first = self.regs(self.limbs, 16);
        let id = self.words.len();
        self.words.push(
            (0..self.limbs)
                .map(|i| Cell::Column(first + 2 * i))
                .collect(),
        );
        id
    }
    fn parse(source: String) -> Result<Self, String> {
        if source.len() > 262144 {
            return Err("statement exceeds 256 KiB".into());
        }
        let mut lines = source.lines();
        let bits: usize = lines
            .next()
            .and_then(|s| s.strip_prefix("CLANK-NAT-1 "))
            .and_then(|s| s.parse().ok())
            .ok_or("invalid header")?;
        if !(16..=512).contains(&bits) || bits % 16 != 0 {
            return Err("invalid AIR width".into());
        }
        let n = bits / 16;
        let mut p = Self {
            source: String::new(),
            limbs: n,
            words: vec![],
            inputs: vec![],
            gates: vec![],
            registers: vec![],
            width: 0,
        };
        // Gate-private slack registers are never addressable by the source.
        let mut ids = Vec::new();
        for line in lines {
            let arg = |s: &str| {
                s.parse::<usize>()
                    .ok()
                    .and_then(|i| ids.get(i).copied())
                    .ok_or("invalid wire")
            };
            let fields: Vec<_> = line.split_whitespace().collect();
            let gate = match fields.as_slice() {
                ["v"] => {
                    let id = p.unknown();
                    ids.push(id);
                    p.inputs.push(id);
                    None
                }
                ["k", s] => {
                    ids.push(p.words.len());
                    p.words
                        .push(digits(s, n)?.into_iter().map(Cell::Const).collect());
                    None
                }
                ["eq", x, y] => Some(Gate::Equal(arg(x)?, arg(y)?)),
                ["ne", x, y] => {
                    let col = p.width;
                    p.width += 1;
                    Some(Gate::Different(arg(x)?, arg(y)?, col))
                }
                [op @ ("lt" | "le"), x, z] => Some(Gate::Add {
                    x: arg(x)?,
                    y: p.unknown(),
                    z: arg(z)?,
                    carry: p.regs(n - 1, 1),
                    slack: true,
                    strict: *op == "lt",
                }),
                ["add", x, y, z] => Some(Gate::Add {
                    x: arg(x)?,
                    y: arg(y)?,
                    z: arg(z)?,
                    carry: p.regs(n - 1, 1),
                    slack: false,
                    strict: false,
                }),
                ["mul", x, y, z] => Some(Gate::Mul {
                    x: arg(x)?,
                    y: arg(y)?,
                    z: arg(z)?,
                    carry: p.regs(n - 1, 24),
                }),
                _ => return Err("invalid gate".into()),
            };
            if let Some(g) = gate {
                p.gates.push(g);
            }
            if p.width >= TraceInfo::MAX_TRACE_WIDTH || p.gates.len() * n > 4096 || ids.len() > 4096
            {
                return Err("arithmetic trace capacity exceeded".into());
            }
        }
        if p.inputs.is_empty() || p.gates.is_empty() {
            return Err("empty arithmetic claim".into());
        }
        p.source = source;
        Ok(p)
    }
    fn residuals<E: FieldElement + From<B>>(&self, row: &[E], mut put: impl FnMut(E, usize)) {
        let radix = E::from(B::new(RADIX));
        let n = self.limbs;
        let val = |x: usize, i: usize| self.words[x][i].get(row);
        for &g in &self.gates {
            match g {
                Gate::Equal(x, y) => {
                    for i in 0..n {
                        put(val(x, i) - val(y, i), 1);
                    }
                }
                Gate::Different(x, y, col) => {
                    // Sum of squares is < 32 * 2^32, hence zero iff all digits agree.
                    let mut sq = E::ZERO;
                    for i in 0..n {
                        let d = val(x, i) - val(y, i);
                        sq += d * d;
                    }
                    put(sq * row[col] - E::ONE, 3);
                }
                Gate::Add {
                    x,
                    y,
                    z,
                    carry,
                    strict,
                    ..
                } => {
                    let mut c = if strict { E::ONE } else { E::ZERO };
                    for i in 0..n {
                        let t = val(x, i) + val(y, i) + c - val(z, i);
                        c = if i + 1 < n {
                            row[carry + 2 * i]
                        } else {
                            E::ZERO
                        };
                        put(t - radix * c, 1);
                    }
                }
                Gate::Mul { x, y, z, carry } => {
                    // Carry equations on low diagonals. Each high product
                    // is nonnegative. Their sum must also be zero.
                    let mut c = E::ZERO;
                    let mut high = E::ZERO;
                    for i in 0..n {
                        let mut t = c - val(z, i);
                        for j in 0..=i {
                            t += val(x, j) * val(y, i - j);
                        }
                        for j in n - i..n {
                            high += val(x, i) * val(y, j);
                        }
                        c = if i + 1 < n {
                            row[carry + 2 * i]
                        } else {
                            E::ZERO
                        };
                        put(t - radix * c, 2);
                    }
                    if n > 1 {
                        put(high, 2);
                    }
                }
            }
        }
    }
    fn trace(&self, witness: &str) -> Result<TraceTable<B>, String> {
        let n = self.limbs;
        let mut tokens = witness.split_whitespace();
        if tokens.next() != Some("$values") {
            return Err("invalid witness header".into());
        }
        let mut values = vec![0u64; self.width];
        let mut words = vec![Vec::new(); self.words.len()];
        for (v, ls) in words.iter_mut().zip(&self.words) {
            for c in ls {
                if let Cell::Const(w) = c {
                    v.push(*w);
                }
            }
        }
        for &id in &self.inputs {
            words[id] = digits(tokens.next().ok_or("short witness")?, n)?;
        }
        if tokens.next().is_some() {
            return Err("extra witness fields".into());
        }
        let mut inverse = Vec::new();
        for &g in &self.gates {
            match g {
                Gate::Add {
                    x,
                    y,
                    z,
                    carry,
                    slack,
                    strict,
                } => {
                    let mut c = u64::from(strict);
                    if slack {
                        let mut borrow = c;
                        let mut v = Vec::new();
                        for i in 0..n {
                            let d = RADIX + words[z][i] - words[x][i] - borrow;
                            v.push(d % RADIX);
                            borrow = 1 - d / RADIX;
                        }
                        words[y] = v;
                    }
                    for i in 0..n - 1 {
                        c = (words[x][i] + words[y][i] + c) / RADIX;
                        values[carry + 2 * i] = c;
                    }
                }
                Gate::Mul { x, y, carry, .. } => {
                    let mut c = 0;
                    for i in 0..n - 1 {
                        for j in 0..=i {
                            c += words[x][j] * words[y][i - j];
                        }
                        c /= RADIX;
                        values[carry + 2 * i] = c;
                    }
                }
                Gate::Different(x, y, col) => {
                    let sum: u64 = (0..n)
                        .map(|i| words[x][i].abs_diff(words[y][i]).pow(2))
                        .sum();
                    if sum == 0 {
                        return Err("false disequality".into());
                    }
                    inverse.push((col, B::new(sum).inv()));
                }
                _ => (),
            }
        }
        for (word, ls) in words.iter().zip(&self.words) {
            for (&v, &c) in word.iter().zip(ls) {
                if let Cell::Column(j) = c {
                    values[j] = v;
                }
            }
        }
        let mut cols = vec![vec![B::ZERO; LEN]; self.width];
        for &(col, bits) in &self.registers {
            let v = values[col];
            if v >= (1 << bits) {
                return Err("carry outside allowed range".into());
            }
            for i in 0..LEN - 1 {
                let b = B::new((v >> (LAST - i)) & 1);
                cols[col + 1][i] = b;
                cols[col][i + 1] = cols[col][i].double() + b;
            }
        }
        for (col, x) in inverse {
            cols[col][LEN - 1] = x;
        }
        let row: Vec<_> = cols.iter().map(|col| col[LEN - 1]).collect();
        let mut ok = true;
        self.residuals(&row, |r, _| {
            ok &= r == B::ZERO;
        });
        if !ok {
            return Err("unsatisfied arithmetic gate".into());
        }
        Ok(TraceTable::init(cols))
    }
}

impl ToElements<B> for Plan {
    fn to_elements(&self) -> Vec<B> {
        let mut out = vec![B::new(self.source.len() as u64)];
        out.extend(self.source.bytes().map(B::from));
        out
    }
}
struct NaturalAir {
    plan: Plan,
    context: AirContext<B>,
}
impl Air for NaturalAir {
    type BaseField = B;
    type PublicInputs = Plan;
    fn new(info: TraceInfo, plan: Plan, opts: ProofOptions) -> Self {
        assert_eq!(info.width(), plan.width);
        assert_eq!(info.length(), LEN);
        let mut degrees = Vec::new();
        for _ in &plan.registers {
            degrees.push(Degree::with_cycles(2, vec![LEN]));
            degrees.push(Degree::new(1));
        }
        let zeros = vec![B::ZERO; plan.width];
        plan.residuals(&zeros, |_, d| {
            degrees.push(Degree::with_cycles(d, vec![LEN, LEN]))
        });
        let context = AirContext::new(info, degrees, plan.registers.len(), opts);
        Self { plan, context }
    }
    fn context(&self) -> &AirContext<B> {
        &self.context
    }
    fn get_assertions(&self) -> Vec<Assertion<B>> {
        self.plan
            .registers
            .iter()
            .map(|&(i, _)| Assertion::single(i, 0, B::ZERO))
            .collect()
    }
    fn get_periodic_column_values(&self) -> Vec<Vec<B>> {
        // Bits enter the accumulator most significant first. Inactive
        // positions enforce b^2 = 0. Only the last edge checks the gates.
        [1, 16, 24]
            .iter()
            .map(|&bits| {
                (0..LEN)
                    .map(|i| {
                        if (LEN - 1 - bits..LEN - 1).contains(&i) {
                            B::ONE
                        } else {
                            B::ZERO
                        }
                    })
                    .collect()
            })
            .collect()
    }
    fn evaluate_transition<E: FieldElement + From<B>>(
        &self,
        frame: &EvaluationFrame<E>,
        periodic: &[E],
        out: &mut [E],
    ) {
        let a = frame.current();
        let b = frame.next();
        // The selector is 0 or 1 at every trace point. Its interpolant has
        // degree LEN-1 because it is supported on a single row. Adding a
        // multiple of selector*(selector-1) therefore preserves the relation
        // and gives a witness-independent leading term, including for zero
        // limbs. The same polynomial is evaluated by prover and verifier.
        let selector = periodic[0];
        let zero = selector * (selector - E::ONE);
        let cubic = zero * selector;
        let mut i = 0;
        for &(col, bits) in &self.plan.registers {
            let bit = a[col + 1];
            let gate = periodic[match bits {
                1 => 0,
                16 => 1,
                _ => 2,
            }];
            out[i] = bit * (bit - gate) + cubic;
            out[i + 1] = b[col] - a[col].double() - bit;
            i += 2;
        }
        self.plan.residuals(b, |v, d| {
            let pad = match d {
                1 => cubic,
                2 => cubic * selector,
                3 => cubic * selector * selector,
                _ => unreachable!(),
            };
            out[i] = selector * v + pad;
            i += 1;
        });
    }
}

fn produce(plan: &Plan, witness: &str, opts: &ProofOptions) -> Result<Vec<u8>, String> {
    let trace = plan.trace(witness)?;
    Engine::<NaturalAir> {
        public: plan.clone(),
        opts: opts.clone(),
    }
    .prove(trace)
    .map(|p| p.to_bytes())
    .map_err(|e| e.to_string())
}
fn verify(plan: Plan, data: &[u8], opts: ProofOptions) -> Result<(), String> {
    // A malformed header can violate an internal size invariant in a
    // debug build. Treat failures at the decoding boundary as rejection.
    if data.len() < 64 || data.len() > 16 * 1024 * 1024 {
        return Err("invalid proof length".into());
    }
    let proof = std::panic::catch_unwind(|| Proof::from_bytes(data))
        .map_err(|_| "invalid proof encoding")?
        .map_err(|e| e.to_string())?;
    let expected = TraceInfo::new(plan.width, LEN);
    if proof.trace_info() != &expected || proof.options() != &opts || proof.to_bytes() != data {
        return Err("unexpected proof parameters".into());
    }
    winterfell::verify::<NaturalAir, Hash, Coin, Tree>(
        proof,
        plan,
        &AcceptableOptions::OptionSet(vec![opts]),
    )
    .map_err(|e| e.to_string())?;
    Ok(())
}

pub fn run(args: &[String], opts: ProofOptions) -> Result<(), String> {
    let ioerr = |e: io::Error| e.to_string();
    let plan = Plan::parse(fs::read_to_string(&args[2]).map_err(ioerr)?)?;
    let prove = args[1] == "prove-air";
    let data = if prove {
        let mut witness = String::new();
        io::stdin().read_to_string(&mut witness).map_err(ioerr)?;
        produce(&plan, &witness, &opts)?
    } else {
        fs::read(&args[3]).map_err(ioerr)?
    };
    verify(plan, &data, opts)?;
    if prove {
        fs::write(&args[3], &data).map_err(ioerr)?;
    }
    println!("verified arithmetic, {} bytes", data.len());
    Ok(())
}

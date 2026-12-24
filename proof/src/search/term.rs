//! Inhabitation AIR. Check one arbitrary application tree under the public
//! binders. No candidate count, rejection order or synthesis procedure is
//! part of this statement. The trace length bounds the instruction count.
use super::*;

const DEPTH: usize = 12;
const LIMIT: usize = 65536;
const PULSE: usize = 2 * DEPTH;
const FIRST: usize = PULSE + 1;

#[derive(Clone)]
struct Statement {
    sig: Claim,
    arrows: Vec<usize>,
    linear: Vec<usize>,
    len: usize,
}
impl Statement {
    fn new(text: String, len: usize) -> Result<Self, String> {
        if !len.is_power_of_two() || !(8..=LIMIT).contains(&len) {
            return Err("invalid term trace length".into());
        }
        if !text.starts_with("CLANK-TERM-1\n") {
            return Err("expected CLANK-TERM-1".into());
        }
        let mut sig = Claim::parse(text.replacen("CLANK-TERM-1", "CLANK-SEARCH-1", 1), 0)?;
        sig.source = text;
        let arrows = sig
            .types
            .iter()
            .enumerate()
            .filter_map(|(i, t)| (t.q != 0).then_some(i))
            .collect();
        let linear = sig
            .atoms
            .iter()
            .enumerate()
            .filter_map(|(i, a)| a.linear.then_some(i))
            .collect();
        let s = Self {
            sig,
            arrows,
            linear,
            len,
        };
        if s.width() >= TraceInfo::MAX_TRACE_WIDTH {
            return Err("term signature exceeds trace capacity".into());
        }
        Ok(s)
    }
    fn apps(&self) -> usize {
        FIRST + self.sig.n()
    }
    fn counts(&self) -> usize {
        self.apps() + self.arrows.len()
    }
    fn width(&self) -> usize {
        self.counts() + self.linear.len()
    }
    fn assertions(&self) -> Vec<Assertion<B>> {
        let mut out = vec![Assertion::single(PULSE, 0, B::ONE)];
        // The stack starts empty. It must finish with just the goal type.
        for i in 0..2 * DEPTH {
            out.push(Assertion::single(i, 0, B::ZERO));
        }
        for i in 0..DEPTH {
            let t = if i == 0 { self.sig.goal } else { 0 };
            out.push(Assertion::single(i, self.len - 1, B::new(t as u64)));
        }
        for i in self.counts()..self.width() {
            out.push(Assertion::single(i, 0, B::ZERO));
            out.push(Assertion::single(i, self.len - 1, B::ONE));
        }
        out
    }
    fn constraints<E: FieldElement + From<B>>(
        &self,
        a: &[E],
        b: &[E],
        mut put: impl FnMut(E, usize),
    ) {
        let num = |n: usize| E::from(B::new(n as u64));
        // One-hot opcode or a no-op. The opcode also selects the public
        // leaf type or the public arrow triple for this application.
        let mut push = E::ZERO;
        let mut ty = E::ZERO;
        let mut linear = E::ZERO;
        for (i, v) in self.sig.atoms.iter().enumerate() {
            let flag = a[FIRST + i];
            put(flag * (flag - E::ONE), 2);
            push += flag;
            ty += flag * num(v.ty);
            if v.linear {
                linear += flag;
            }
        }
        let (mut app, mut f, mut dom, mut cod, mut unrestricted) =
            (E::ZERO, E::ZERO, E::ZERO, E::ZERO, E::ZERO);
        for (j, &id) in self.arrows.iter().enumerate() {
            let flag = a[self.apps() + j];
            put(flag * (flag - E::ONE), 2);
            let t = self.sig.types[id];
            app += flag;
            f += flag * num(id);
            dom += flag * num(t.dom);
            cod += flag * num(t.cod);
            if t.q == 2 {
                unrestricted += flag;
            }
        }
        let idle = E::ONE - push - app;
        put(idle * (idle - E::ONE), 2);
        put(push * a[DEPTH - 1], 2); // no overflow
        put(app * a[0] - f, 2);
        put(app * a[1] - dom, 2); // type zero is empty, never a domain
        put(unrestricted * a[DEPTH + 1], 2); // may not duplicate linear captures
        for i in 0..DEPTH {
            let (from_t, from_l) = if i == 0 {
                (ty, linear)
            } else {
                (push * a[i - 1], push * a[DEPTH + i - 1])
            };
            let (to_t, to_l) = if i == 0 {
                let x = a[DEPTH];
                let y = a[DEPTH + 1];
                (cod, app * (x + y - x * y))
            } else if i + 1 < DEPTH {
                (app * a[i + 1], app * a[DEPTH + i + 1])
            } else {
                (E::ZERO, E::ZERO)
            };
            put(b[i] - from_t - to_t - idle * a[i], 2);
            put(
                b[DEPTH + i] - from_l - to_l - idle * a[DEPTH + i],
                if i == 0 { 3 } else { 2 },
            );
        }
        // No wrap is possible since len <= 65536. A linear binder occurs
        // once, and the flag above ensures its entire path is linear.
        for (j, &atom) in self.linear.iter().enumerate() {
            let i = self.counts() + j;
            put(b[i] - a[i] - a[FIRST + atom], 1);
        }
    }
    fn trace(&self, text: &str) -> Result<TraceTable<B>, String> {
        let mut cols = vec![vec![B::ZERO; self.len]; self.width()];
        cols[PULSE][0] = B::ONE;
        let mut stack = Vec::<(usize, bool)>::new();
        let mut counts = vec![0usize; self.linear.len()];
        let mut reader = text.lines();
        for step in 0..self.len - 1 {
            if let Some(line) = reader.next() {
                if let Some(label) = line.strip_prefix("push ") {
                    let n = integer(label)?;
                    if stack.len() == DEPTH || n == 0 || n > self.sig.n() {
                        return Err("bad push or stack overflow".into());
                    }
                    let a = &self.sig.atoms[n - 1];
                    cols[FIRST + n - 1][step] = B::ONE;
                    stack.push((a.ty, a.linear));
                    if let Some(j) = self.linear.iter().position(|&id| id == n - 1) {
                        counts[j] += 1;
                    }
                } else if line == "apply" {
                    let (f, fx) = stack.pop().ok_or("missing function")?;
                    let (x, xx) = stack.pop().ok_or("missing argument")?;
                    let t = self.sig.types[f];
                    if t.dom != x || t.q == 0 || t.q == 2 && xx {
                        return Err("bad type or unrestricted argument with linear capture".into());
                    }
                    let j = self
                        .arrows
                        .iter()
                        .position(|&i| i == f)
                        .ok_or("missing arrow")?;
                    cols[self.apps() + j][step] = B::ONE;
                    stack.push((t.cod, fx || xx));
                } else {
                    return Err("invalid term instruction".into());
                }
            }
            for (i, &(ty, used)) in stack.iter().rev().enumerate() {
                cols[i][step + 1] = B::new(ty as u64);
                cols[DEPTH + i][step + 1] = B::new(used as u64);
            }
            for (i, &uses) in counts.iter().enumerate() {
                cols[self.counts() + i][step + 1] = B::new(uses as u64);
            }
        }
        if reader.next().is_some()
            || stack.len() != 1
            || stack[0].0 != self.sig.goal
            || counts.iter().any(|&v| v != 1)
        {
            return Err("incorrect conclusion or linear use count".into());
        }
        Ok(TraceTable::init(cols))
    }
}
impl ToElements<B> for Statement {
    fn to_elements(&self) -> Vec<B> {
        let mut v = self.sig.to_elements();
        v.push(B::new(self.len as u64));
        v
    }
}

struct TermAir {
    statement: Statement,
    ctx: AirContext<B>,
}
impl Air for TermAir {
    type BaseField = B;
    type PublicInputs = Statement;
    fn new(info: TraceInfo, statement: Statement, opts: ProofOptions) -> Self {
        assert_eq!(info, TraceInfo::new(statement.width(), statement.len));
        let row = vec![B::ZERO; statement.width()];
        let mut deg = vec![Degree::new(1)];
        statement.constraints(&row, &row, |_, d| deg.push(Degree::new(d + 1)));
        let ctx = AirContext::new(info, deg, statement.assertions().len(), opts);
        Self { statement, ctx }
    }
    fn context(&self) -> &AirContext<B> {
        &self.ctx
    }
    fn get_assertions(&self) -> Vec<Assertion<B>> {
        self.statement.assertions()
    }
    fn evaluate_transition<E: FieldElement + From<B>>(
        &self,
        frame: &EvaluationFrame<E>,
        _: &[E],
        out: &mut [E],
    ) {
        let a = frame.current();
        let b = frame.next();
        // A constant-size boundary assertion and this transition specify
        // [1,0,...,0]. No public O(trace length) periodic table is needed.
        out[0] = b[PULSE];
        let s = a[PULSE];
        let z = s * (s - E::ONE);
        let mut i = 1;
        self.statement.constraints(a, b, |v, d| {
            let mut pad = z;
            for _ in 1..d {
                pad *= s;
            }
            out[i] = v + pad;
            i += 1;
        });
    }
}

pub fn run(args: &[String], opts: ProofOptions) -> Result<(), String> {
    let err = |e: io::Error| e.to_string();
    let src = fs::read_to_string(&args[2]).map_err(err)?;
    let data = if args[1] == "prove-term" {
        let mut text = String::new();
        io::stdin().read_to_string(&mut text).map_err(err)?;
        produce(&src, &text, &opts)?
    } else {
        fs::read(&args[3]).map_err(err)?
    };
    let len = verify(&src, &data, &opts)?;
    if args[1] == "prove-term" {
        fs::write(&args[3], &data).map_err(err)?;
    }
    println!("verified inhabitation, {} rows, {} bytes", len, data.len());
    Ok(())
}
fn decode(data: &[u8]) -> Result<Proof, String> {
    std::panic::catch_unwind(|| Proof::from_bytes(data))
        .map_err(|_| "invalid proof encoding".to_string())?
        .map_err(|e| e.to_string())
}

fn produce(src: &str, text: &str, opts: &ProofOptions) -> Result<Vec<u8>, String> {
    let count = text.lines().count();
    if count >= LIMIT {
        return Err("term trace too long".into());
    }
    let len = (count + 1).next_power_of_two().max(8);
    let st = Statement::new(src.to_owned(), len)?;
    let trace = st.trace(text)?;
    Ok(Engine::<TermAir> {
        public: st,
        opts: opts.clone(),
    }
    .prove(trace)
    .map_err(|e| e.to_string())?
    .to_bytes())
}

fn verify(src: &str, data: &[u8], opts: &ProofOptions) -> Result<usize, String> {
    if data.len() < 64 || data.len() > 16 * 1024 * 1024 {
        return Err("invalid proof size".into());
    }
    let proof = decode(data)?;
    let len = proof.trace_info().length();
    let statement = Statement::new(src.to_owned(), len)?;
    if proof.trace_info() != &TraceInfo::new(statement.width(), len)
        || proof.options() != opts
        || proof.to_bytes() != data
    {
        return Err("unexpected proof parameters".into());
    }
    winterfell::verify::<TermAir, Hash, Coin, Tree>(
        proof,
        statement,
        &AcceptableOptions::OptionSet(vec![opts.clone()]),
    )
    .map_err(|e| e.to_string())?;
    Ok(len)
}

#[test]
#[ignore = "measure the release verifier in process on a single core"]
fn scaling() {
    use std::time::Instant;
    let opts = crate::options();
    let src = "CLANK-TERM-1\nsort A\narrow 1 1 1\nobject f 2\narg x 1 1\ngoal iterate 1\n";
    println!("rows,application_count,bytes,prove_ms,median_verify_us");
    for rows in [8, 32, 128, 512, 2048, 8192] {
        let count = rows / 2 - 1;
        let witness = format!("push 1\n{}", "push 2\napply\n".repeat(count));
        let start = Instant::now();
        let proof = produce(src, &witness, &opts).unwrap();
        let prove = start.elapsed().as_secs_f64() * 1000.;
        let mut times = Vec::new();
        for _ in 0..21 {
            let start = Instant::now();
            let n = verify(src, &proof, &opts).unwrap();
            times.push(start.elapsed().as_micros());
            assert_eq!(n, rows);
        }
        times.sort();
        println!("{rows},{count},{},{prove:.3},{}", proof.len(), times[10]);
    }
}

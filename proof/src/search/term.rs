//! Inhabitation AIR. Check an application and additive tree under the public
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
    products: Vec<usize>,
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
        let sig = Claim::parse_signature(text, 0, true)?;
        let products = sig
            .types
            .iter()
            .enumerate()
            .filter_map(|(i, t)| (t.q == WITH).then_some(i))
            .collect();
        let arrows = sig
            .types
            .iter()
            .enumerate()
            .filter_map(|(i, t)| matches!(t.q, 1 | 2).then_some(i))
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
            products,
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
    fn pairs(&self) -> usize {
        self.apps() + self.arrows.len()
    }
    fn counts(&self) -> usize {
        self.pairs() + 3 * self.products.len()
    }
    // The arrow fragment needs a global occurrence count per binder.
    // With alternatives, each stack value carries its own usage set.
    fn stride(&self) -> usize {
        if self.products.is_empty() {
            1
        } else {
            DEPTH
        }
    }
    fn width(&self) -> usize {
        self.counts() + self.stride() * self.linear.len()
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
            let end = (i - self.counts()).is_multiple_of(self.stride());
            out.push(Assertion::single(
                i,
                self.len - 1,
                if end { B::ONE } else { B::ZERO },
            ));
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
        let (mut pair, mut proj) = (E::ZERO, E::ZERO);
        for (j, &id) in self.products.iter().enumerate() {
            let col = self.pairs() + 3 * j;
            let (make, left, right) = (a[col], a[col + 1], a[col + 2]);
            for flag in [make, left, right] {
                put(flag * (flag - E::ONE), 2);
            }
            let t = self.sig.types[id];
            pair += make;
            proj += left + right;
            // Top of stack is the left component. Projection consumes
            // exactly one pair, preserving its resource set.
            f += make * num(t.dom) + (left + right) * num(id);
            dom += make * num(t.cod);
            cod += make * num(id) + left * num(t.dom) + right * num(t.cod);
        }
        let pop = app + pair;
        let idle = E::ONE - push - pop - proj;
        put(idle * (idle - E::ONE), 2);
        put(push * a[DEPTH - 1], 2); // no overflow
        put((pop + proj) * a[0] - f, 2);
        put(pop * a[1] - dom, 2); // type zero is empty, never a domain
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
                (cod, pop * (x + y - x * y) + proj * x)
            } else if i + 1 < DEPTH {
                (pop * a[i + 1], pop * a[DEPTH + i + 1])
            } else {
                (E::ZERO, E::ZERO)
            };
            let keep = if i == 0 { idle } else { idle + proj };
            put(b[i] - from_t - to_t - keep * a[i], 2);
            put(
                b[DEPTH + i] - from_l - to_l - keep * a[DEPTH + i],
                if i == 0 { 3 } else { 2 },
            );
        }
        // For arrow-only signatures, global push counts cannot wrap
        // because len <= 65536. Alternatives require per-value sets.
        for (j, &atom) in self.linear.iter().enumerate() {
            let i = self.counts() + j * self.stride();
            if self.products.is_empty() {
                put(b[i] - a[i] - a[FIRST + atom], 1);
                continue;
            }
            let (x, y) = (a[i], a[i + 1]);
            // Initially all sets are empty. Push introduces a singleton
            // or the empty set. Disjoint union and agreement preserve
            // Boolean membership, including across nested alternatives.
            put(app * x * y, 3);
            put(pair * (x - y), 2);
            put(
                b[i] - a[FIRST + atom] - app * (x + y) - (idle + proj + pair) * x,
                2,
            );
            for slot in 1..DEPTH {
                let up = if slot + 1 < DEPTH {
                    pop * a[i + slot + 1]
                } else {
                    E::ZERO
                };
                put(
                    b[i + slot] - push * a[i + slot - 1] - up - (idle + proj) * a[i + slot],
                    2,
                );
            }
        }
    }
    fn trace(&self, text: &str) -> Result<TraceTable<B>, String> {
        let mut cols = vec![vec![B::ZERO; self.len]; self.width()];
        cols[PULSE][0] = B::ONE;
        let mut stack = Vec::<(usize, u64)>::new();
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
                    stack.push((a.ty, if a.linear { 1u64 << (n - 1) } else { 0 }));
                    if let Some(j) = self.linear.iter().position(|&id| id == n - 1) {
                        counts[j] += 1;
                    }
                } else if line == "apply" {
                    let (f, fx) = stack.pop().ok_or("missing function")?;
                    let (x, xx) = stack.pop().ok_or("missing argument")?;
                    let t = self.sig.types[f];
                    if t.dom != x || !matches!(t.q, 1 | 2) || t.q == 2 && xx != 0 || fx & xx != 0 {
                        return Err("bad type or unrestricted argument with linear capture".into());
                    }
                    let j = self
                        .arrows
                        .iter()
                        .position(|&i| i == f)
                        .ok_or("missing arrow")?;
                    cols[self.apps() + j][step] = B::ONE;
                    stack.push((t.cod, fx | xx));
                } else if line == "pair" {
                    let (l, ls) = stack.pop().ok_or("missing left side")?;
                    let (r, rs) = stack.pop().ok_or("missing right side")?;
                    if ls != rs {
                        return Err("additive branches use different linear inputs".into());
                    }
                    let (j, &id) = self
                        .products
                        .iter()
                        .enumerate()
                        .find(|&(_, &i)| {
                            let t = self.sig.types[i];
                            t.dom == l && t.cod == r
                        })
                        .ok_or("unavailable additive type")?;
                    cols[self.pairs() + 3 * j][step] = B::ONE;
                    stack.push((id, ls));
                } else if line == "fst" || line == "snd" {
                    let (ty, used) = stack.pop().ok_or("missing pair")?;
                    let j = self
                        .products
                        .iter()
                        .position(|&i| i == ty)
                        .ok_or("projection expects an additive type")?;
                    let t = self.sig.types[ty];
                    let left = line == "fst";
                    cols[self.pairs() + 3 * j + if left { 1 } else { 2 }][step] = B::ONE;
                    stack.push((if left { t.dom } else { t.cod }, used));
                } else {
                    return Err("invalid term instruction".into());
                }
            }
            for (i, &(ty, used)) in stack.iter().rev().enumerate() {
                cols[i][step + 1] = B::new(ty as u64);
                cols[DEPTH + i][step + 1] = B::new((used != 0) as u64);
                if !self.products.is_empty() {
                    for (j, &atom) in self.linear.iter().enumerate() {
                        cols[self.counts() + j * DEPTH + i][step + 1] = B::new((used >> atom) & 1);
                    }
                }
            }
            if self.products.is_empty() {
                for (i, &uses) in counts.iter().enumerate() {
                    cols[self.counts() + i][step + 1] = B::new(uses as u64);
                }
            }
        }
        if reader.next().is_some()
            || stack.len() != 1
            || stack[0].0 != self.sig.goal
            || stack[0].1.count_ones() as usize != self.linear.len()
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

// Exercise polynomial constraints directly, bypassing the witness builder.
#[test]
fn additive_resources() {
    let s = Statement::new(
        "CLANK-TERM-1\nsort A\nwith 1 1\narrow 1 1 1\narg x 1 1\narg y 1 1\ngoal g 2\n".to_owned(),
        8,
    )
    .unwrap();
    let valid = |a: &[B], b: &[B]| {
        let mut ok = true;
        s.constraints(a, b, |r, _| ok &= r == B::ZERO);
        ok
    };
    let (x, y) = (s.counts(), s.counts() + DEPTH);
    let mut a = vec![B::ZERO; s.width()];
    let mut b = a.clone();
    // Both components are of type A. They consume the same input x.
    for i in [0, 1, DEPTH, DEPTH + 1, x, x + 1, s.pairs()] {
        a[i] = B::ONE;
    }
    b[0] = B::new(2);
    b[DEPTH] = B::ONE;
    b[x] = B::ONE;
    assert!(valid(&a, &b));

    // Same cardinality, different resources. A single "uses linear"
    // flag cannot distinguish the two cases.
    a[x + 1] = B::ZERO;
    a[y + 1] = B::ONE;
    assert!(!valid(&a, &b));
    a[s.pairs()] = B::ZERO;
    a[s.apps()] = B::ONE;
    a[0] = B::new(3);
    b[0] = B::ONE;
    b[y] = B::ONE;
    assert!(valid(&a, &b));

    // Even a forged output with the right arithmetic sum must fail
    // if function and argument share a resource.
    a[x + 1] = B::ONE;
    b[x] = B::new(2);
    assert!(!valid(&a, &b));
}

#[test]
#[ignore = "profile the release prover on one pinned core"]
fn profile_stages() {
    use std::time::Instant;
    let opts = crate::options();
    let src = "CLANK-TERM-1\nsort A\narrow 1 1 1\nobject f 2\narg x 1 1\ngoal iterate 1\n";
    let times = crate::profile::Timings::install();
    let stages = [
        "extend_execution_trace",
        "compute_execution_trace_commitment",
        "evaluate_constraints",
        "build_composition_poly_columns",
        "evaluate_composition_poly_columns",
        "compute_constraint_evaluation_commitment",
        "build_deep_composition_poly",
        "evaluate_deep_composition_poly",
        "compute_fri_layers",
        "build_proof_object",
    ];
    println!("rows,trace_ms,prove_ms,verify_ms,{}", stages.join(","));
    for rows in [128usize, 1024, 8192] {
        let text = format!("push 1\n{}", "push 2\napply\n".repeat(rows / 2 - 1));
        let mut samples = Vec::new();
        for _ in 0..5 {
            let st = Statement::new(src.to_string(), rows).unwrap();
            let start = Instant::now();
            let trace = st.trace(&text).unwrap();
            let build = start.elapsed().as_secs_f64() * 1000.;
            times.clear();
            let start = Instant::now();
            let proof = Engine::<TermAir> {
                public: st,
                opts: opts.clone(),
            }
            .prove(trace)
            .unwrap()
            .to_bytes();
            let prove = start.elapsed().as_secs_f64() * 1000.;
            let values = stages.map(|s| times.ms(s));
            assert!(values[0] > 0.0);
            let start = Instant::now();
            assert_eq!(verify(src, &proof, &opts).unwrap(), rows);
            let check = start.elapsed().as_secs_f64() * 1000.;
            samples.push((build, prove, check, values));
        }
        samples.sort_by(|a, b| a.1.total_cmp(&b.1));
        let (build, prove, check, values) = samples[2];
        println!(
            "{rows},{build:.4},{prove:.4},{check:.4},{}",
            values.map(|x| format!("{x:.4}")).join(",")
        );
    }
}

//! Prove the ordered short synthesis pass, specialized to simple types.
//! Candidate generation uses lexicographic ranks. The public signature
//! supplies type transitions. No success flags are supplied by the verifier.
use super::{Coin, Engine, Hash, Tree, B};
use std::{
    collections::HashSet,
    fs,
    io::{self, Read},
};
use winterfell::{
    math::{FieldElement, ToElements},
    AcceptableOptions, Air, AirContext, Assertion, EvaluationFrame, Proof, ProofOptions, Prover,
    TraceInfo, TraceTable, TransitionConstraintDegree as Degree,
};

pub mod term;

const MAX_RANK: usize = 4094;
// Internal type tag outside the two arrow grades. dom and cod then
// name the left and right components, respectively.
const WITH: usize = 3;

#[derive(Clone, Copy, Default)]
struct Ty {
    q: usize,
    dom: usize,
    cod: usize,
}

#[derive(Clone)]
struct Atom {
    name: String,
    ty: usize,
    linear: bool,
    arg: bool,
}
#[derive(Clone)]
struct Claim {
    source: String,
    types: Vec<Ty>,
    atoms: Vec<Atom>,
    output: String,
    goal: usize,
    winner: usize,
}

fn integer(s: &str) -> Result<usize, String> {
    s.parse()
        .map_err(|_| "expected an unsigned integer".to_string())
}
fn name(s: &str) -> Result<String, String> {
    if s.split("::").all(|part| {
        !part.is_empty()
            && part
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == 39)
            && !part.as_bytes()[0].is_ascii_digit()
    }) && s.matches("::").count() <= 1
    {
        Ok(s.to_owned())
    } else {
        Err("invalid identifier".into())
    }
}
fn grade(s: &str) -> Result<usize, String> {
    match s {
        "1" => Ok(1),
        "2" => Ok(2),
        _ => Err("invalid quantity".into()),
    }
}
fn reference(s: &str, types: &[Ty]) -> Result<usize, String> {
    let i = integer(s)?;
    if i == 0 || i >= types.len() {
        return Err("type reference out of range".into());
    }
    Ok(i)
}
impl Claim {
    fn parse(source: String, winner: usize) -> Result<Self, String> {
        Self::parse_signature(source, winner, false)
    }
    fn parse_signature(source: String, winner: usize, term: bool) -> Result<Self, String> {
        if source.len() > 65536 || winner > MAX_RANK {
            return Err("search statement too large".into());
        }
        let mut lines = source.lines();
        if lines.next() != Some(if term { "NO-TERM-1" } else { "NO-SEARCH-1" }) {
            return Err("invalid search header".into());
        }
        let mut types = vec![Ty::default()]; // type zero is the invalid transition
        let mut ground = HashSet::new();
        let mut arrows = HashSet::new();
        let mut names = HashSet::new();
        let mut decls = Vec::new();
        let mut args = Vec::new();
        let mut target = None;
        for line in lines {
            if target.is_some() {
                return Err("trailing declarations".into());
            }
            let parts: Vec<_> = line.split_whitespace().collect();
            match parts.as_slice() {
                ["sort", a] if args.is_empty() && decls.is_empty() => {
                    let label = name(a)?;
                    if !ground.insert(label.clone()) || !names.insert(label) {
                        return Err("duplicate atomic type".into());
                    }
                    types.push(Ty::default());
                }
                ["arrow", q, x, y] if args.is_empty() && decls.is_empty() => {
                    let t = Ty {
                        q: grade(q)?,
                        dom: reference(x, &types)?,
                        cod: reference(y, &types)?,
                    };
                    if !arrows.insert((t.q, t.dom, t.cod)) {
                        return Err("duplicate arrow type".into());
                    }
                    types.push(t);
                }
                ["with", x, y] if term && args.is_empty() && decls.is_empty() => {
                    let t = Ty {
                        q: WITH,
                        dom: reference(x, &types)?,
                        cod: reference(y, &types)?,
                    };
                    if !arrows.insert((WITH, t.dom, t.cod)) {
                        return Err("duplicate additive type".into());
                    }
                    types.push(t);
                }
                ["object", id, t] if args.is_empty() => {
                    let label = name(id)?;
                    if !names.insert(label.clone()) {
                        return Err("duplicate name".into());
                    }
                    decls.push(Atom {
                        name: label,
                        ty: reference(t, &types)?,
                        linear: false,
                        arg: false,
                    });
                }
                ["arg", id, q, t] => {
                    let label = name(id)?;
                    if !names.insert(label.clone()) {
                        return Err("duplicate binder".into());
                    }
                    args.push(Atom {
                        name: label,
                        ty: reference(t, &types)?,
                        linear: grade(q)? == 1,
                        arg: true,
                    });
                }
                ["goal", id, t] => target = Some((name(id)?, reference(t, &types)?)),
                _ => return Err("invalid search declaration".into()),
            }
            if types.len() > 1025 || args.len() + decls.len() > 48 {
                return Err("search signature too large".into());
            }
        }
        let (output, goal) = target.ok_or("missing goal")?;
        if types[goal].q != 0 && !(term && types[goal].q == WITH) {
            return Err("expected atomic conclusion".into());
        }
        args.reverse();
        args.extend(decls);
        let n = args.len();
        if winner >= n + n * n + n * n * n {
            return Err("winning rank out of range".into());
        }
        Ok(Self {
            source,
            types,
            atoms: args,
            output,
            goal,
            winner,
        })
    }
    fn n(&self) -> usize {
        self.atoms.len()
    }
    fn rank_col(&self) -> usize {
        3 * self.n() + 2
    }
    fn width(&self) -> usize {
        self.rank_col() + 3
    }
    fn len(&self) -> usize {
        (self.winner + 2).next_power_of_two().max(8)
    }
    fn term(&self) -> String {
        let mut s = format!("{} = ", self.output);
        let binders: Vec<_> = self
            .atoms
            .iter()
            .rev()
            .filter(|a| a.arg)
            .map(|a| a.name.as_str())
            .collect();
        if !binders.is_empty() {
            s.push_str(&binders.join(" "));
            s.push_str(" => ");
        }
        let n = self.n();
        let i = self.winner;
        let ids = if i < n {
            vec![i]
        } else if i < n + n * n {
            let j = i - n;
            vec![j / n, j % n]
        } else {
            let j = i - n - n * n;
            vec![j / n / n, (j / n) % n, j % n]
        };
        s.push_str(
            &ids.iter()
                .map(|&i| self.atoms[i].name.as_str())
                .collect::<Vec<_>>()
                .join(" "),
        );
        s.push('.');
        s
    }
    fn fields<E: FieldElement + From<B>>(&self, row: &[E]) -> (E, E) {
        let num = |x: usize| E::from(B::new(x as u64));
        let n = self.n();
        let h = &row[..n];
        let x = &row[n..2 * n + 1];
        let y = &row[2 * n + 1..3 * n + 2];
        let (mut hi, mut xi, mut yi) = (E::ZERO, E::ZERO, E::ZERO);
        let (mut ht, mut xt, mut yt) = (E::ZERO, E::ZERO, E::ZERO);
        let (mut dx, mut dy, mut cx, mut cy) = (E::ZERO, E::ZERO, E::ZERO, E::ZERO);
        let (mut qx, mut qy) = (E::ZERO, E::ZERO);
        for (i, a) in self.atoms.iter().enumerate() {
            let t = self.types[a.ty];
            let u = self.types[t.cod];
            hi += h[i] * num(i);
            xi += x[i + 1] * num(i);
            yi += y[i + 1] * num(i);
            ht += h[i] * num(a.ty);
            xt += x[i + 1] * num(a.ty);
            yt += y[i + 1] * num(a.ty);
            dx += h[i] * num(t.dom);
            dy += h[i] * num(u.dom);
            cx += h[i] * num(t.cod);
            cy += h[i] * num(u.cod);
            qx += h[i] * num(t.q);
            qy += h[i] * num(u.q);
        }
        let zero = x[0];
        let one = y[0] - x[0];
        let two = E::ONE - y[0];
        let rank = zero * hi
            + one * (num(n) + hi * num(n) + xi)
            + two * (num(n + n * n) + hi * num(n * n) + xi * num(n) + yi);
        let mut bad = (zero * ht + one * cx + two * cy - num(self.goal)).square()
            + (xt - (E::ONE - zero) * dx).square()
            + (yt - two * dy).square();
        // An unrestricted use has weight 2. Since each constrained
        // variable must occur exactly once, every weight >=2 rejects.
        for (i, a) in self.atoms.iter().enumerate() {
            if a.linear {
                bad += (h[i] + x[i + 1] * qx + y[i + 1] * qy - E::ONE).square();
            }
        }
        (rank, bad)
    }
    fn constraints<E: FieldElement + From<B>>(
        &self,
        a: &[E],
        b: &[E],
        mut put: impl FnMut(E, usize),
    ) {
        let n = self.n();
        let r = self.rank_col();
        for group in [&a[..n], &a[n..2 * n + 1], &a[2 * n + 1..r]] {
            let mut sum = E::ZERO;
            for &v in group {
                put(v * (v - E::ONE), 2);
                sum += v;
            }
            put(sum - E::ONE, 1);
        }
        put(a[n] * (E::ONE - a[2 * n + 1]), 2); // the second argument needs a first
        let (position, bad) = self.fields(a);
        let pass = a[r + 1];
        put(a[r] - position, 2);
        put(bad * pass, 5);
        put(bad * a[r + 2] + pass - E::ONE, 5);
        put(b[r] - a[r] - E::ONE + pass, 1);
    }
    fn trace(&self, steps: &[[usize; 4]]) -> Result<TraceTable<B>, String> {
        let mut rows = Vec::new();
        let n = self.n();
        let r = self.rank_col();
        for i in 0..self.len() {
            let rank = i.min(self.winner);
            let [h, x, y, ok] = steps[rank];
            if !(1..=n).contains(&h) || x > n || y > n || ok > 1 {
                return Err("bad candidate".into());
            }
            let mut row = vec![B::ZERO; self.width()];
            row[h - 1] = B::ONE;
            row[n + x] = B::ONE;
            row[2 * n + 1 + y] = B::ONE;
            row[r] = B::new(rank as u64);
            row[r + 1] = B::new(ok as u64);
            let (_, bad) = self.fields(&row);
            if bad != B::ZERO {
                row[r + 2] = bad.inv();
            }
            rows.push(row);
        }
        // Early diagnostics only. The AIR enforces these conditions too.
        for pair in rows.windows(2) {
            let mut ok = true;
            self.constraints(&pair[0], &pair[1], |x, _| ok &= x == B::ZERO);
            if !ok {
                return Err("invalid candidate order or decision".into());
            }
        }
        if rows[self.len() - 2][r + 1] != B::ONE {
            return Err("no accepted term".into());
        }
        let cols = (0..self.width())
            .map(|j| rows.iter().map(|row| row[j]).collect())
            .collect();
        Ok(TraceTable::init(cols))
    }
}

impl ToElements<B> for Claim {
    fn to_elements(&self) -> Vec<B> {
        let mut v = vec![B::new(self.winner as u64), B::new(self.source.len() as u64)];
        v.extend(self.source.bytes().map(B::from));
        v
    }
}

struct SearchAir {
    claim: Claim,
    ctx: AirContext<B>,
}
impl Air for SearchAir {
    type BaseField = B;
    type PublicInputs = Claim;
    fn new(info: TraceInfo, claim: Claim, opts: ProofOptions) -> Self {
        assert_eq!(info, TraceInfo::new(claim.width(), claim.len()));
        let row = vec![B::ZERO; claim.width()];
        let mut degrees = Vec::new();
        claim.constraints(&row, &row, |_, d| {
            degrees.push(Degree::with_cycles(d, vec![claim.len()]))
        });
        let ctx = AirContext::new(info, degrees, 3, opts);
        Self { claim, ctx }
    }
    fn context(&self) -> &AirContext<B> {
        &self.ctx
    }
    fn get_assertions(&self) -> Vec<Assertion<B>> {
        let r = self.claim.rank_col();
        let last = self.claim.len() - 2;
        vec![
            Assertion::single(r, 0, B::ZERO),
            Assertion::single(r, last, B::new(self.claim.winner as u64)),
            Assertion::single(r + 1, last, B::ONE),
        ]
    }
    fn get_periodic_column_values(&self) -> Vec<Vec<B>> {
        let mut pulse = vec![B::ZERO; self.claim.len()];
        pulse[0] = B::ONE;
        vec![pulse]
    }
    fn evaluate_transition<E: FieldElement + From<B>>(
        &self,
        frame: &EvaluationFrame<E>,
        periodic: &[E],
        out: &mut [E],
    ) {
        // Keep an exact leading degree on traces with constant selectors.
        let s = periodic[0];
        let z = s * (s - E::ONE);
        let mut i = 0;
        self.claim
            .constraints(frame.current(), frame.next(), |x, d| {
                let mut padding = z;
                for _ in 1..d {
                    padding *= s;
                }
                out[i] = x + padding;
                i += 1;
            });
    }
}

fn attempts(text: &str) -> Result<Vec<[usize; 4]>, String> {
    let mut rows = Vec::new();
    for line in text.lines() {
        if rows.len() > MAX_RANK {
            return Err("too many attempts".into());
        }
        let mut fields = line.split_whitespace();
        let mut item = [0; 4];
        for v in &mut item {
            *v = integer(fields.next().ok_or("incomplete candidate")?)?;
        }
        if fields.next().is_some() {
            return Err("extra candidate field".into());
        }
        rows.push(item);
    }
    if rows.is_empty() {
        return Err("missing candidate".into());
    }
    Ok(rows)
}

pub fn run(args: &[String], opts: ProofOptions) -> Result<(), String> {
    let err = |e: io::Error| e.to_string();
    let src = fs::read_to_string(&args[2]).map_err(err)?;
    let prove = args[1] == "prove-search";
    let (claim, data) = if prove {
        let mut text = String::new();
        io::stdin().read_to_string(&mut text).map_err(err)?;
        let rows = attempts(&text)?;
        let p = Claim::parse(src, rows.len() - 1)?;
        let trace = p.trace(&rows)?;
        let proof = Engine::<SearchAir> {
            public: p.clone(),
            opts: opts.clone(),
        }
        .prove(trace)
        .map_err(|e| e.to_string())?;
        (p, proof.to_bytes())
    } else {
        let raw = fs::read(&args[3]).map_err(err)?;
        if raw.len() < 68 || raw.len() > 16 * 1024 * 1024 {
            return Err("invalid search proof length".into());
        }
        let rank = u32::from_le_bytes(raw[..4].try_into().unwrap()) as usize;
        (Claim::parse(src, rank)?, raw[4..].to_vec())
    };
    let proof = std::panic::catch_unwind(|| Proof::from_bytes(&data))
        .map_err(|_| "invalid encoding")?
        .map_err(|e| e.to_string())?;
    if proof.trace_info() != &TraceInfo::new(claim.width(), claim.len())
        || proof.options() != &opts
        || proof.to_bytes() != data
    {
        return Err("unexpected proof parameters".into());
    }
    let term = claim.term();
    let win = claim.winner;
    winterfell::verify::<SearchAir, Hash, Coin, Tree>(
        proof,
        claim,
        &AcceptableOptions::OptionSet(vec![opts]),
    )
    .map_err(|e| e.to_string())?;
    if prove {
        let mut bytes = (win as u32).to_le_bytes().to_vec();
        bytes.extend_from_slice(&data);
        fs::write(&args[3], bytes).map_err(err)?;
    }
    eprintln!(
        "verified short synthesis, {} attempts, {} bytes",
        win + 1,
        data.len() + 4
    );
    println!("{term}");
    Ok(())
}

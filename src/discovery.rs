//! Search and editor commands of the full frontend. This module is
//! absent from the standalone LF verifier.
use super::*;

pub enum Export {
    Linear(Option<String>),
    Search,
    Trace,
    Term,
    Witness(String),
}

pub struct HoleEdits {
    pub terms: Vec<(usize, String)>,
    pub end: usize,
}

fn produce(k: &mut Kernel, objects: &[Id], request: Request) -> Result<(Id, String), String> {
    match request {
        Request::Synthesize(ty) => {
            let result = crate::synth::search(k, objects, ty)?;
            Ok((result.term, result.text))
        }
        Request::Contrapose(f) => {
            let term = refutation::derive(k, f)?;
            Ok((term, crate::synth::display(k, term)?))
        }
        Request::Find { body, bound } => {
            for i in 0..=bound {
                k.tick()?;
                let n = k.push(Node::Num(Word::small(i)));
                let instance = k.subst(body, n)?;
                let target = k.push(Node::Not(instance));
                let normal = k.whnf(target)?;
                if k.decide(normal)? {
                    let d = k.push(Node::Decide);
                    let term = k.push(Node::Counter(n, d));
                    return Ok((term, k.render(term, 8)));
                }
            }
            Err(format!("unresolved: no counterexample through {}", bound))
        }
    }
}

impl Parser {
    pub fn discovering(src: &str) -> Result<Self, String> {
        let mut p = Self::new(src)?;
        p.discovery = Some(Discovery {
            produce,
            lower: crate::jit::lower,
        });
        Ok(p)
    }

    pub fn prelude(k: &mut Kernel) -> Result<Program, String> {
        let mut p = Self::new(crate::prelude::SOURCE)?;
        p.prelude = true;
        p.run(k, false)?;
        Ok(p.program)
    }
    pub fn suggestions(
        &mut self,
        first: usize,
        hole: usize,
        modules: &Modules,
    ) -> Result<Option<HoleEdits>, String> {
        let mut k = Kernel::new(1_000_000);
        modules.prepare(self, &mut k)?;
        while self.at < first {
            self.decl(&mut k)?;
        }
        if self.at != first {
            return Err("bad declaration boundary".to_string());
        }
        self.name()?;
        self.expect(":")?;
        self.inferred.clear();
        let ty = self.signature(&mut k)?;
        k.check_closed(ty, TYPE, false)?;
        self.expect("=")?;
        self.markers = Some(Vec::new());
        let raw = self.rhs(&mut k)?;
        self.expect(".")?;
        let end = self.tokens[self.at - 1].start + 1;
        let markers = self.markers.take().unwrap();
        if markers.first().map(|m| m.0) != Some(hole) {
            return Ok(None);
        }
        let path =
            |k: &mut Kernel,
             mut address: Option<(&mut crate::decoder::Decoder, &mut crate::number::Pool)>|
             -> Result<Option<HoleEdits>, String> {
                let mut slots: Vec<_> = markers.iter().map(|&(_, m)| (m, None)).collect();
                let mut terms = Vec::new();
                for (i, &(token, m)) in markers.iter().enumerate() {
                    let goal = crate::elab::inspect(k, &self.written, raw, ty, m, &slots)?;
                    let draw = address.as_mut().map(|(d, p)| (&mut **d, &mut **p));
                    let Some(solution) =
                        crate::synth::fill(k, &self.objects, goal, draw, i + 1 < markers.len())?
                    else {
                        return Ok(None);
                    };
                    slots[i].1 = Some(solution.term);
                    terms.push((token, solution.text));
                }
                crate::elab::filled(k, &self.written, raw, ty, &slots)?;
                Ok(Some(HoleEdits { terms, end }))
            };
        if markers.len() == 1 {
            return path(&mut k, None);
        }
        // Try the first path without spending bits on permutations of
        // independent holes. Decode alternatives if a later goal fails.
        if let Ok(Some(result)) = path(&mut k, None) {
            return Ok(Some(result));
        }
        let mode = crate::decoder::Walk {
            mode: crate::decoder::Mode::Tree(8),
            finite: true,
            weights: Default::default(),
            seed: 0,
            adaptive: false,
            mutate: false,
            log: false,
            cold: false,
        };
        let mut solution = None;
        let mut pool = crate::number::Pool::new();
        crate::decoder::explore(&mode, &mut pool, 1_000_000, false, None, |d, p, left| {
            k.trial(left, |k| {
                // A failed type or usage constraint closes this assignment
                // only. The decoder retries earlier choices on a new path.
                if let Ok(Some(result)) = path(k, Some((d, p))) {
                    solution = Some(result);
                    Ok("solved\n".to_string())
                } else {
                    Ok("no_answer\n".to_string())
                }
            })
        })?;
        Ok(solution)
    }

    pub fn bit_synthesis(
        &mut self,
        k: &mut Kernel,
        mode: &crate::decoder::Walk,
        budget: usize,
        proof: bool,
    ) -> Result<String, String> {
        while self.peek() != "%synth" {
            if !ident(self.peek()) && !matches!(self.peek(), "%data" | "%use" | "%check") {
                return Err("bit search expects one query or a single final %synth".to_string());
            }
            self.decl(k)?;
        }
        self.expect("%synth")?;
        let name = self.constant_name()?;
        if self.scope.contains_key(&name) || k.lookup(&name).is_ok() {
            return Err("expected a fresh synthesis name".to_string());
        }
        self.expect(":")?;
        let a = self.signature(k)?;
        self.expect(".")?;
        if !self.peek().is_empty() {
            return Err("expected a single final synthesis directive".to_string());
        }
        k.check_closed(a, TYPE, false)?;
        crate::synth::walk(k, &self.objects, a, &name, mode, budget, proof)
    }
    // A closed simple signature followed by one synthesis obligation.
    // Reject definitions and other directives before executing any search.
    pub fn short_problem(&mut self, k: &mut Kernel, mode: Export) -> Result<String, String> {
        while self.peek() != "%synth" {
            if !ident(self.peek()) {
                return Err("expected a simple signature and one %synth".to_string());
            }
            let start = self.at;
            self.decl(k)?;
            if self.tokens[start..self.at].iter().any(|t| t.text == "=") {
                return Err("search AIR expects opaque declarations".to_string());
            }
        }
        self.expect("%synth")?;
        let name = self.constant_name()?;
        if self.scope.contains_key(&name) || k.lookup(&name).is_ok() {
            return Err("expected a fresh synthesis name".to_string());
        }
        self.expect(":")?;
        let a = self.expr(k)?;
        self.expect(".")?;
        if !self.peek().is_empty() {
            return Err("expected a single final synthesis directive".to_string());
        }
        k.check_closed(a, TYPE, false)?;
        if let Export::Linear(path) = mode {
            if !self.objects.is_empty() {
                return Err("linear uniqueness requires a constant-free signature".to_string());
            }
            let input = if let Some(path) = path {
                Some(
                    std::fs::read_to_string(path)
                        .map_err(|_| "cannot read linear certificate".to_string())?,
                )
            } else {
                None
            };
            return crate::linear::run(k, a, &name, input.as_deref());
        }
        let term = matches!(mode, Export::Term | Export::Witness(_));
        let public = crate::synth::statement(k, &self.objects, &name, a, term)?;
        match mode {
            Export::Linear(_) => unreachable!(),
            Export::Trace => crate::synth::short_trace(k, &self.objects, a),
            Export::Search => Ok(public),
            Export::Term => Ok(public.replacen("NO-SEARCH-1", "NO-TERM-1", 1)),
            Export::Witness(path) => {
                let s = std::fs::read_to_string(&path)
                    .map_err(|_| "cannot read witness".to_string())?;
                let mut proof = Parser::new(&s)?;
                proof.scope = self.scope.clone();
                let term = proof.assignment(k, &name, a)?;
                if !proof.peek().is_empty() {
                    return Err("extra witness material".to_string());
                }
                crate::synth::instructions(k, &self.objects, a, term)
            }
        }
    }
}

pub fn certify(
    modules: &crate::lf_parse::Modules,
    signature: &str,
    claims: &str,
    fuel: usize,
) -> Result<(), String> {
    let mut kernel = Kernel::new(fuel);
    let mut source = Parser::discovering(signature)?;
    modules.prepare(&mut source, &mut kernel)?;
    source.run(&mut kernel, false)?;
    let mut proof = Parser::discovering(claims)?;
    proof.scope = source.scope;
    proof.run(&mut kernel, false)
}

// Structural refutation is only a proposal. The checker validates it
// against the original map using two fresh rigid variables.
mod refutation {
    use crate::lf::{Id, Kernel, Node::*};

    fn closed(k: &Kernel, t: Id, depth: usize) -> bool {
        match k.node(t) {
            Var(i) => i < depth,
            Lam(_, b) => closed(k, b, depth + 1),
            Pi(_, a, b, _) => closed(k, a, depth) && closed(k, b, depth + 1),
            Pair(a, b) | With(a, b) | Cut(a, b) | App(a, b) | Counter(a, b) | Unpack(a, b) => {
                closed(k, a, depth) && closed(k, b, depth)
            }
            Inj(_, x) | Proj(_, x) | Not(x) => closed(k, x, depth),
            Cases(s, l, r) => closed(k, s, depth) && closed(k, l, depth) && closed(k, r, depth),
            _ => true,
        }
    }

    fn abstract_evidence(k: &mut Kernel, hint: &str, body: Id) -> Id {
        let mut name = hint.to_string();
        while k.lookup(&name).is_ok() {
            name.push('\'');
        }
        k.lambda(name, body)
    }

    fn apply(k: &mut Kernel, f: Id, n: Id) -> Result<Id, String> {
        let v = k.whnf(f)?;
        if let Lam(_, b) = k.node(v) {
            if closed(k, v, 0) {
                return pull(k, b, n);
            }
        }
        Err("expected a closed transparent function for contraposition".to_string())
    }

    fn pull(k: &mut Kernel, t: Id, n: Id) -> Result<Id, String> {
        let v = k.whnf(t)?;
        match k.node(v) {
            Var(0) => Ok(n),
            Proj(l, x) => {
                let w = k.push(Inj(l, n));
                pull(k, x, w)
            }
            Inj(l, x) => {
                let w = k.push(Proj(l, n));
                pull(k, x, w)
            }
            Pair(x, y) => {
                let arg = k.push(Var(0));
                let a = pull(k, x, arg)?;
                let b = pull(k, y, arg)?;
                let left = abstract_evidence(k, "leftEvidence", a);
                let right = abstract_evidence(k, "rightEvidence", b);
                Ok(k.push(Cases(n, left, right)))
            }
            Cases(s, l, r) => {
                let a = apply(k, l, n)?;
                let b = apply(k, r, n)?;
                let pair = k.push(Pair(a, b));
                pull(k, s, pair)
            }
            App(f, x) if closed(k, x, 0) => {
                let w = k.push(Counter(x, n));
                pull(k, f, w)
            }
            _ => Err("no structural refutation map for this term".to_string()),
        }
    }

    pub(super) fn derive(k: &mut Kernel, forward: Id) -> Result<Id, String> {
        let n = k.push(Var(0));
        let body = apply(k, forward, n)?;
        Ok(abstract_evidence(k, "negative", body))
    }
}

//! Projections of active checked declarations. Never project an introduction
//! synthesized by search, which could generate an unbounded eta loop.
use super::{Clause, Id, Kernel, Node, Program};
use crate::lf::MAX_CHECK_DEPTH;

pub struct Projection {
    pub source: String,
    pub steps: Vec<(usize, bool)>,
    pub ty: Id,
}
impl Clause {
    // Decoder weights use label. Distinct projections of one declaration
    // have separate identities for alignment and reconstruction.
    pub fn identity(&self) -> &str {
        self.constructor
            .as_deref()
            .filter(|s| s.starts_with("$project"))
            .unwrap_or(&self.label)
    }
}

impl Program {
    // An exposed type variable can be instantiated with an arbitrary
    // goal. It affects closed-world claims about checked LF families,
    // independently of which of their first-order answers still replay.
    pub fn incomplete_family(&self, name: &str) -> bool {
        self.open_result || self.blocked(name)
    }

    pub fn incomplete_query(&self, q: &super::Query) -> bool {
        q.checked_head
            && matches!(&q.nodes[q.root], super::Term::Call(name,_) if self.incomplete_family(name))
    }

    pub fn projection(&self, name: &str) -> Option<&Projection> {
        self.projections.get(name)
    }
    pub(crate) fn project_sources(&mut self, k: &mut Kernel) -> Result<(), String> {
        if self.offers.is_empty() || self.queries.is_empty() && self.candidates.is_empty() {
            return Ok(());
        }
        let mut sources = std::mem::take(&mut self.offers).into_iter().peekable();
        let mut indices = Vec::new();
        let mut original = std::mem::take(&mut self.clauses).into_iter();
        for i in 0..=original.len() {
            while let Some((_, id, line)) = sources.next_if(|&(at, _, _)| at == i) {
                let label = k
                    .spelling(id)
                    .ok_or("missing projection source")?
                    .to_owned();
                if !crate::scope::visible(&self.scope, &label) {
                    continue;
                }
                let ty = k.constant_type(id);
                let mut walk = Walk {
                    program: self,
                    label: &label,
                    line,
                    binders: Vec::new(),
                    steps: Vec::new(),
                };
                walk.visit(k, ty)?;
            }
            indices.push(self.clauses.len());
            if let Some(c) = original.next() {
                self.clauses.push(c);
            }
        }
        for candidate in &mut self.candidates {
            candidate.clause = indices[candidate.clause];
        }
        let range = &self.constraint_clauses;
        if !range.is_empty() {
            self.constraint_clauses = indices[range.start]..indices[range.end - 1] + 1;
        }
        Ok(())
    }
}

struct Walk<'a> {
    program: &'a mut Program,
    label: &'a str,
    line: usize,
    binders: Vec<Id>,
    steps: Vec<(usize, bool)>,
}
impl Walk<'_> {
    fn visit(&mut self, k: &mut Kernel, mut t: Id) -> Result<(), String> {
        if self.steps.len() >= MAX_CHECK_DEPTH {
            return Err("projection too deep".into());
        }
        let old = self.binders.len();
        let mut hidden = false;
        let result = loop {
            let wh = k.whnf(t)?;
            if let Node::Pi(_, _, body, _) = k.node(wh) {
                hidden |= wh != t;
                self.binders.push(wh);
                t = body;
            } else {
                break wh;
            }
        };
        // Inspect only the exposed result's head. A parameter in a
        // rigid family index cannot change the family being proved.
        // A free family under not can itself be instantiated with a
        // negation. This is a coverage check only. There is no projection
        // out of a negated conjunction.
        let mut head = match k.node(result) {
            Node::Not(x) => k.whnf(x)?,
            _ => result,
        };
        while let Node::App(f, _) = k.node(head) {
            k.tick()?;
            head = f;
        }
        self.program.open_result |= matches!(k.node(head), Node::Var(_));
        // A transparent type can hide the arguments of a named proof.
        // Offer its whole arithmetic result before either projection.
        if !self.steps.is_empty() || (hidden && super::views::decision::raw(k, t)?) {
            let mut ty = t;
            for &binder in self.binders.iter().rev() {
                k.tick()?;
                let Node::Pi(q, dom, _, v) = k.node(binder) else {
                    unreachable!()
                };
                ty = k.push(Node::Pi(q, dom, ty, v));
            }
            if self.program.clause(k, ty, self.line, self.label, true)? {
                for _ in &self.steps {
                    k.tick()?;
                }
                let key = format!("$project{}", self.program.projections.len());
                self.program.clauses.last_mut().unwrap().constructor = Some(key.clone());
                self.program.signatures.projected_parameters(k, &key, ty)?;
                self.program.projections.insert(
                    key,
                    Projection {
                        source: self.label.to_owned(),
                        steps: self.steps.clone(),
                        ty,
                    },
                );
            } else if let Some(name) = k.rigid_head(result).and_then(|id| k.spelling(id)) {
                self.program.blocked.insert(name.to_owned());
            }
        }
        if let Node::With(left, right) = k.node(result) {
            for (first, child) in [(true, left), (false, right)] {
                self.steps.push((self.binders.len(), first));
                self.visit(k, child)?;
                self.steps.pop();
            }
        }
        self.binders.truncate(old);
        Ok(())
    }
}

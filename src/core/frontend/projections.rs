//! Projections of active checked declarations. Never project an introduction
//! synthesized by search, which could generate an unbounded eta loop.
use super::{Clause, HashMap, Id, Kernel, Node, Program};
use crate::lf::MAX_CHECK_DEPTH;

pub struct Projection {
    pub source: String,
    pub steps: Vec<(usize, bool)>,
    pub ty: Id,
    // A second spelling of the same checked application can remain
    // callable, but cannot also supply the clause at its reduced head.
    pub(super) original: Option<usize>,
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
        !self.open_results.is_empty() || self.blocked(name)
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
        let mut fixed = HashMap::new();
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
                    owner: id,
                    program: self,
                    fixed: &mut fixed,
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
    owner: Id,
    program: &'a mut Program,
    fixed: &'a mut HashMap<Id, bool>,
    label: &'a str,
    line: usize,
    binders: Vec<Id>,
    steps: Vec<(usize, bool)>,
}
// Exposing a supplied function can leave a beta redex inside an
// argument of a rigid family. Retain constants in their original syntax.
fn applied_fields(k: &mut Kernel, t: Id, depth: usize) -> Result<Id, String> {
    k.tick()?;
    if depth >= MAX_CHECK_DEPTH {
        return Ok(t);
    }
    let Node::App(f, x) = k.node(t) else {
        return Ok(t);
    };
    let head = applied_fields(k, f, depth + 1)?;
    if let Node::Lam(_, body) = k.node(head) {
        let value = k.subst(body, x)?;
        return applied_fields(k, value, depth + 1);
    }
    let arg = applied_fields(k, x, depth + 1)?;
    Ok(if head == f && arg == x {
        t
    } else {
        k.push(Node::App(head, arg))
    })
}

impl Walk<'_> {
    // A predicate or decision view already owns a family that can be
    // observed on neutral inputs. A wrapper like a => a can reveal the
    // actual family only once this declaration supplies an argument.
    fn fixed_family(&mut self, k: &mut Kernel, mut head: Id) -> Result<bool, String> {
        let mut arity = 0;
        while let Node::App(f, _) = k.node(head) {
            k.tick()?;
            arity += 1;
            head = f;
        }
        if !matches!(k.node(head), Node::Const) {
            return Ok(false);
        }
        if let Some(&fixed) = self.fixed.get(&head) {
            return Ok(fixed);
        }
        let mut t = head;
        for index in 0..arity {
            k.tick()?;
            let x = k.push(Node::Var(index));
            t = k.push(Node::App(t, x));
        }
        let result = k.whnf(t)?;
        let fixed = if k.rigid_head(result).is_some_and(|f| !k.comparison_head(f)) {
            super::views::Predicate::forwards(k, &self.program.scope, head)?
        } else {
            super::views::decision::raw(k, result)?
        };
        self.fixed.insert(head, fixed);
        Ok(fixed)
    }

    fn register(
        &mut self,
        k: &mut Kernel,
        mut ty: Id,
        original: Option<usize>,
    ) -> Result<bool, String> {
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
                    original,
                },
            );
            Ok(true)
        } else {
            Ok(false)
        }
    }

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
        if matches!(k.node(head), Node::Var(_)) {
            self.program.open_results.insert(self.owner);
        }
        // A transparent type can hide arguments. Double negation can
        // expose a rigid conclusion that had no syntactic head. Ordinary
        // arithmetic comparisons already have a decision owner.
        let rigid = k.rigid_head(result).is_some_and(|f| !k.comparison_head(f));
        let reduced = rigid && matches!(k.node(t), Node::Not(_));
        let applied = t != result
            && matches!(k.node(t), Node::Const | Node::App(..))
            && !self.fixed_family(k, t)?
            && (rigid || super::views::decision::raw(k, result)?);
        let mut supplied = self.steps.is_empty() && !hidden;
        if !self.steps.is_empty()
            || reduced
            || (hidden && (rigid || super::views::decision::raw(k, t)?))
        {
            let ty = if reduced {
                applied_fields(k, result, 0)?
            } else {
                t
            };
            supplied = self.register(k, ty, None)?;
        }
        if applied {
            // A failed syntactic application may already have fallen
            // back to the checked raw judgment. Keep only one such arm.
            let original = self
                .program
                .clauses
                .len()
                .checked_sub(1)
                .filter(|&i| supplied && self.program.clauses[i].label == self.label);
            if original.is_none_or(|i| self.program.clauses[i].name != super::views::decision::RAW)
            {
                let ty = applied_fields(k, result, 0)?;
                supplied = self.register(k, ty, original)?;
            }
        }
        if !supplied {
            if let Some(name) = k.rigid_head(result).and_then(|id| k.spelling(id)) {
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

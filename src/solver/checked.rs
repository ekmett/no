//! Read back a closed first-order search answer as explicit LF applications.
use super::*;
use crate::lf::{INT, NAT};
use crate::lf_parse::{Part, Proposal};
use std::collections::HashMap;

struct Graph<'a, 'b> {
    state: &'a State,
    index: &'a ProofIndex<'a>,
    prog: &'a Program,
    query: &'a Query,
    pool: &'a Pool,
    parts: &'a mut Proposal<'b>,
    values: HashMap<(Id, usize, bool), (Id, usize)>,
    literals: HashMap<(i128, bool), Id>,
}

impl State {
    pub(super) fn check_answer(
        &self,
        k: &mut Kernel,
        q: &Query,
        prog: &Program,
        p: &mut Pool,
        graph: Option<&mut crate::lf_parse::QueryGraph>,
        speculative: bool,
    ) -> Result<crate::lf_parse::QueryCheck, String> {
        let index = self.proof_index();
        crate::lf_parse::check_proposal(
            k,
            q,
            graph,
            p,
            |pool, parts| {
                // Use the ordinary reader for primitive goals and computed
                // operands that may require casts or explicit assignments.
                if self.proofs.is_empty() || !q.setup.is_empty() {
                    return None;
                }
                // Reserve only for applications in this derivation.
                parts.reserve_applications(self.proofs.iter().map(|i| i.args.len()).sum());
                let mut graph = Graph {
                    state: self,
                    index: &index,
                    prog,
                    query: q,
                    pool,
                    parts,
                    values: HashMap::new(),
                    literals: HashMap::new(),
                };
                let goal = graph.value(q.root, 0, 0, false)?;
                Some((goal, graph.proof(q.root, 0)?))
            },
            |p| {
                self.claim(&index, q, p, prog, speculative)
                    .map_err(QueryReadError::from)
            },
        )
    }
}

impl Graph<'_, '_> {
    fn constant(&mut self, name: &str) -> Option<Id> {
        self.parts.push(Part::Constant(name))
    }

    fn field(
        &mut self,
        name: &str,
        i: usize,
        x: Id,
        depth: usize,
        argument: impl FnOnce(usize) -> Option<Id>,
    ) -> Option<Id> {
        // The ordinary reader recovers the unique instance at this call
        // site. Never turn an inferred dictionary marker into LF evidence.
        if self.prog.dictionary(name, i) {
            return None;
        }
        // A polymorphic list may gain further layers from its type
        // argument. Resolve that argument at this application, never
        // from the numeric contents of a possibly shared list.
        let mut domain = self.prog.domain(name, i);
        if let Element::Parameter(n, j) = domain {
            if let Some((layers, leaf)) =
                argument(j).and_then(|a| self.state.list_type(a, self.prog))
            {
                if n + layers > 0 {
                    domain = Element::Atom(n + layers, leaf);
                }
            }
        }
        let (layers, signed) = match domain {
            Element::Atom(n, NAT) => (n, false),
            Element::Atom(n, INT) => (n, true),
            _ if self.parts.signed() => return None,
            _ => (0, false),
        };
        self.value(x, depth, layers, signed)
    }

    fn app(&mut self, f: Id, x: Id) -> Option<Id> {
        self.parts.push(Part::App(f, x))
    }

    // A shared search slot can have different element types at different
    // occurrences. A deeper occurrence may share the earlier value when
    // the complete subgraph fits in its remaining traversal allowance.
    fn value(&mut self, x: Id, depth: usize, layers: usize, signed: bool) -> Option<Id> {
        if depth > READBACK_DEPTH {
            return None;
        }
        let id = self.state.presentation(x);
        // Equal numbers can inhabit distinct search slots. Share their
        // syntax by value, keeping explicit widening separate.
        if let Term::Num(w) = self.state.heap[id] {
            // A named operand must be reconstructed from the query
            // before numeric sharing, including any required widening.
            if self.query.folded_operand(x).is_some() {
                return None;
            }
            let value = self.pool.small_integer(w)?;
            let widen = signed && value >= 0;
            if let Some(&n) = self.literals.get(&(value, widen)) {
                return Some(n);
            }
            let n = self.parts.push(Part::Number(value))?;
            let term = if widen {
                let cast = self.constant("of_nat")?;
                self.app(cast, n)?
            } else {
                n
            };
            self.literals.insert((value, widen), term);
            return Some(term);
        }
        if let Some(&(v, at)) = self.values.get(&(id, layers, signed)) {
            if at >= depth || self.parts.fits(v, 128 - depth) {
                return Some(v);
            }
        }
        let result = match &self.state.heap[id] {
            Term::Call(name, args) if !signed => {
                if self.prog.projection(name).is_some()
                    || arithmetic(name, args.len()).is_some()
                    || !matches!(
                        self.state.head_index(id),
                        None | Some(HeadIndex::Applied(_))
                    )
                {
                    return None;
                }
                let mut f = self.constant(name)?;
                for (i, &arg) in args.iter().enumerate() {
                    let x = self.field(name, i, arg, depth + 1, |j| args.get(j).copied())?;
                    f = self.app(f, x)?;
                }
                f
            }
            Term::Nil(_) | Term::Cons(..) if layers > 0 => {
                let mut ty = self.constant(if signed { "int" } else { "nat" })?;
                for _ in 1..layers {
                    let list = self.constant("list")?;
                    ty = self.app(list, ty)?;
                }
                if let Term::Cons(_, h, t) = self.state.heap[id] {
                    let h = self.value(h, depth + 1, layers - 1, signed)?;
                    let t = self.value(t, depth + 1, layers, signed)?;
                    let cons = self.constant("cons")?;
                    let at = self.app(cons, ty)?;
                    let cell = self.app(at, h)?;
                    self.app(cell, t)?
                } else {
                    let nil = self.constant("nil")?;
                    self.app(nil, ty)?
                }
            }
            _ => return None,
        };
        self.values.insert((id, layers, signed), (result, depth));
        Some(result)
    }

    fn proof(&mut self, id: Id, depth: usize) -> Option<Id> {
        if depth > READBACK_DEPTH {
            return None;
        }
        let Some(instance) = self.index.get(id) else {
            return if self.state.implicit_decision(id, self.prog) {
                self.parts.push(Part::Decide)
            } else {
                None
            };
        };
        // Additive introductions use the checked surface reader.
        if matches!(instance.name.as_str(), "$pair" | "$inl" | "$inr")
            || self.prog.projection(&instance.name).is_some()
        {
            return None;
        }
        let mut f = self.constant(&instance.name)?;
        for (i, &arg) in instance.args.iter().enumerate() {
            let x = match arg {
                Argument::Explicit(x) | Argument::Implicit(x) => {
                    self.field(&instance.name, i, x, depth + 1, |j| {
                        match *instance.args.get(j)? {
                            Argument::Explicit(v) | Argument::Implicit(v) => Some(v),
                            _ => None,
                        }
                    })?
                }
                Argument::Premise(x) => self.proof(x, depth + 1)?,
                Argument::Decide => self.parts.push(Part::Decide)?,
            };
            f = self.app(f, x)?;
        }
        Some(f)
    }
}

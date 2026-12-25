// Source -> flat clause templates. Occurrences of the same variable in one
// clause share an ID. Every call instantiates the local IDs at a fresh offset.
use crate::lf::{Binder, Kernel, Node};
use crate::number::Word;
use std::collections::HashMap;
pub type Id = usize;
#[derive(Clone)]
pub enum Term {
    Free,
    Link(Id),
    Num(Word),
    Nil,
    Cons(Id, Id),
    Call(String, Vec<Id>),
    Apply(Id, Vec<Id>),
    Define(Id, Id),
}
impl Term {
    pub fn shift(&self, off: usize) -> Term {
        match self {
            Self::Free => Self::Free,
            Self::Nil => Self::Nil,
            Self::Num(v) => Self::Num(*v),
            Self::Link(i) => Self::Link(i + off),
            Self::Define(x, e) => Self::Define(x + off, e + off),
            Self::Cons(h, t) => Self::Cons(h + off, t + off),
            Self::Call(name, args) => {
                Self::Call(name.clone(), args.iter().map(|i| i + off).collect())
            }
            Self::Apply(f, args) => Self::Apply(f + off, args.iter().map(|i| i + off).collect()),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Tree {
    Leaf(usize),
    Both(usize, usize),
}
pub struct Candidate {
    pub(crate) clause: usize,
    pub(crate) shape: Vec<Tree>,
}

pub struct Clause {
    pub label: String,
    pub constructor: Option<String>,
    pub spine: Vec<(Id, Binder)>,
    pub name: String,
    pub head: Vec<Id>,
    pub body: Vec<Id>,
    pub nodes: Vec<Term>,
    pub line: usize,
}
pub struct Query {
    pub bindings: Vec<(String, Id)>,
    pub setup: Vec<Id>,
    pub nodes: Vec<Term>,
    pub root: Id,
    pub all: bool,
}
#[derive(Default)]
pub struct Program {
    // An LF declaration owns the name even before it has constructors.
    pub shadowed: std::collections::HashSet<String>,
    pub candidates: Vec<Candidate>,
    pub permutations: HashMap<String, usize>,
    pub clauses: Vec<Clause>,
    pub queries: Vec<Query>,
}

// Both ordinary LF signatures and constraint rules use this projection.
// A named pi introduces a parameter, an arrow introduces a premise.
#[derive(Default)]
struct Frame {
    vars: HashMap<String, Id>,
    binders: Vec<Option<Id>>,
    nodes: Vec<Term>,
}
impl Frame {
    fn signed_operand(&self, k: &Kernel, id: Id) -> bool {
        match &self.nodes[id] {
            Term::Num(n) => k.pool.negative(*n),
            Term::Call(op, args) => {
                (op == "of_nat" && args.len() == 1)
                    || crate::anf::signed_arithmetic(op, args.len()).is_some()
            }
            _ => false,
        }
    }
    fn put(&mut self, term: Term) -> Id {
        let id = self.nodes.len();
        self.nodes.push(term);
        id
    }
    fn variable(&mut self, s: &str) -> Id {
        if let Some(&id) = self.vars.get(s) {
            return id;
        }
        let id = self.put(Term::Free);
        if s != "_" {
            self.vars.insert(s.to_string(), id);
        }
        id
    }
    fn lower(&mut self, k: &Kernel, mut t: Id) -> Option<Id> {
        let mut args = Vec::new();
        while let Node::App(f, x) = k.node(t) {
            args.push(x);
            t = f;
        }
        args.reverse();
        // Widening preserves the mathematical integer. The original
        // binder constraints and the checked LF claim retain the sort.
        if t == k.of_nat && args.len() == 1 {
            return self.lower(k, args[0]);
        }
        // Erase only the element parameter of the checked list constructors.
        if let Some((nil, cons)) = k.list_ops() {
            if t == nil && args.len() == 1 {
                return Some(self.put(Term::Nil));
            }
            if t == cons && args.len() == 3 {
                let h = self.lower(k, args[1])?;
                let tail = self.lower(k, args[2])?;
                return Some(self.put(Term::Cons(h, tail)));
            }
        }
        for x in &mut args {
            *x = self.lower(k, *x)?;
        }
        let variable = match k.node(t) {
            Node::Num(n) | Node::Integer(n) if args.is_empty() => {
                return Some(self.put(Term::Num(n)))
            }
            Node::Var(i) => self.binders[self.binders.len() - 1 - i]?,
            _ => {
                let s = k.spelling(t)?;
                if matches!(k.node(t), Node::Symbol(_))
                    && (s == "_" || crate::lf_parse::variable(s))
                {
                    self.variable(s)
                } else {
                    let name = match s {
                        "[]" if args.is_empty() => return Some(self.put(Term::Nil)),
                        "::" if args.len() == 2 => {
                            return Some(self.put(Term::Cons(args[0], args[1])))
                        }
                        "lt" | "ne" | "add" | "mul"
                            if args.len() == 2
                                && args.iter().any(|&id| self.signed_operand(k, id)) =>
                        {
                            match s {
                                "lt" => "int_lt",
                                "ne" => "int_ne",
                                "add" => "int_add",
                                _ => "int_mul",
                            }
                        }
                        "add" if args.len() == 2 => "+",
                        "mul" if args.len() == 2 => "*",

                        _ => s,
                    };
                    return Some(self.put(Term::Call(name.to_string(), args)));
                }
            }
        };
        Some(if args.is_empty() {
            variable
        } else {
            self.put(Term::Apply(variable, args))
        })
    }
    fn goal(&mut self, k: &Kernel, t: Id) -> Option<Id> {
        let id = self.lower(k, t)?;
        if matches!(self.nodes[id], Term::Call(_, _) | Term::Apply(_, _)) {
            Some(id)
        } else {
            None
        }
    }
}
impl Program {
    pub fn fused(&self, name: &str, n: usize) -> bool {
        self.permutations.get(name) == Some(&n)
    }

    pub fn clause(
        &mut self,
        k: &mut Kernel,
        mut t: Id,
        line: usize,
        label: &str,
        typed: bool,
    ) -> Result<bool, String> {
        let mut spine = Vec::new();
        let mut f = Frame::default();
        let mut body = Vec::new();
        let mut guards = Vec::new();
        while let Node::Pi(_, dom, cod, visibility) = k.node(t) {
            if visibility != Binder::Arrow {
                let v = f.put(Term::Free);
                f.binders.push(Some(v));
                spine.push((v, visibility));
                // A transparent alias preserves the domain, including the
                // nonnegativity of an input that is later widened to int.
                let dom = if typed
                    && matches!(k.node(dom), Node::Const | Node::App(_, _))
                    && k.rigid_head(dom).is_none()
                {
                    k.whnf(dom)?
                } else {
                    dom
                };
                match k.spelling(dom) {
                    Some("nat") => guards.push(("natural", v)),
                    Some("int") => guards.push(("$integer", v)),
                    _ => (),
                }
            } else {
                let Some(g) = f.goal(k, dom) else {
                    return Ok(false);
                };
                body.push(g);
                spine.push((g, Binder::Arrow));
                f.binders.push(None);
            }
            t = cod;
        }
        let Some(head_id) = f.goal(k, t) else {
            return Ok(false);
        };
        let Term::Call(name, mut head) = f.nodes[head_id].clone() else {
            return Ok(false);
        };
        f.nodes.pop();
        for (guard, v) in guards {
            body.push(f.put(Term::Call(guard.to_string(), vec![v])));
        }
        let ids = crate::anf::normalize(&mut f.nodes, &mut head, &mut body);
        for (id, _) in &mut spine {
            *id = ids[*id];
        }
        lower_casts(&mut f.nodes, &mut body);
        self.clauses.push(Clause {
            label: label.to_string(),
            constructor: typed.then(|| label.to_string()),
            spine,
            name,
            head,
            body,
            nodes: f.nodes,
            line,
        });
        Ok(true)
    }
    pub fn query(&mut self, k: &Kernel, t: Id, all: bool) -> Result<(), String> {
        let mut f = Frame::default();
        let call = f.goal(k, t).ok_or("expected a query goal".to_string())?;
        let mut setup = vec![call];
        let ids = crate::anf::normalize(&mut f.nodes, &mut [], &mut setup);
        let root = setup.pop().ok_or("expected a query goal".to_string())?;
        // A top-level equality produces substitutions. Keep source
        // order and translate the variable addresses through ANF.
        let mut bindings = Vec::new();
        if matches!(&f.nodes[root], Term::Call(op,_) if op == "=") {
            bindings.extend(f.vars.into_iter().map(|(name, id)| (name, ids[id])));
            bindings.sort_by_key(|(_, id)| *id);
        }
        self.queries.push(Query {
            bindings,
            setup,
            nodes: f.nodes,
            root,
            all,
        });
        Ok(())
    }
}

// In the search heap, of_nat x has exactly the value of x, restricted to
// nonnegative inputs. Keep the explicit cast in the original query so that
// the LF checker still sees its argument, result sort and variable sharing.
fn lower_casts(nodes: &mut Vec<Term>, goals: &mut Vec<Id>) {
    for i in 0..nodes.len() {
        if let Term::Call(name, args) = &nodes[i] {
            if name == "of_nat" && args.len() == 1 {
                let x = args[0];
                nodes[i] = Term::Link(x);
                goals.push(nodes.len());
                nodes.push(Term::Call("natural".to_string(), vec![x]));
            }
        }
    }
}

// Check that the certificate instantiates the original query. Ground
// arguments, constructor names, and repeated variables are all significant.
impl Query {
    pub fn instantiate(&self) -> (Vec<Term>, Vec<Id>) {
        let mut heap = self.nodes.clone();
        let mut setup = self.setup.clone();
        lower_casts(&mut heap, &mut setup);
        (heap, setup)
    }

    pub fn typed(&self, k: &Kernel) -> bool {
        matches!(&self.nodes[self.root],Term::Call(name,_) if k.declared(name))
    }
    pub fn matches_claim(&self, k: &mut Kernel, goal: Id) -> Result<(), String> {
        let mut bound = HashMap::new();
        let mut stack = vec![(self.root, goal)];
        while let Some((pattern, value)) = stack.pop() {
            let ok = match &self.nodes[pattern] {
                Term::Free => {
                    if let Some(&prev) = bound.get(&pattern) {
                        k.equal(prev, value)?
                    } else {
                        bound.insert(pattern, value);
                        true
                    }
                }
                Term::Num(n) => {
                    let wh = k.whnf(value)?;
                    matches!(k.node(wh),Node::Num(x) | Node::Integer(x) if x.same(*n))
                }
                Term::Nil => matches!((k.list_ops(),k.node(value)),
                    (Some((nil,_)),Node::App(head,_)) if head==nil),
                Term::Cons(first, tail) => {
                    if let (Some((_, cons)), Node::App(cell, rest)) = (k.list_ops(), k.node(value))
                    {
                        if let Node::App(at, head) = k.node(cell) {
                            stack.push((*first, head));
                            stack.push((*tail, rest));
                            matches!(k.node(at),Node::App(id,_) if id==cons)
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Term::Call(name, args) => {
                    let mut h = value;
                    for &arg in args.iter().rev() {
                        let Node::App(f, x) = k.node(h) else {
                            return Err("wrong query arity".to_string());
                        };
                        stack.push((arg, x));
                        h = f;
                    }
                    k.spelling(h) == Some(name.as_str())
                }
                _ => false,
            };
            if !ok {
                return Err("certificate does not match the source query".to_string());
            }
        }
        Ok(())
    }
}

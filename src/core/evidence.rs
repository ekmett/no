//! Canonical evidence for a checked LF signature. Graphs never declare names:
//! replay resolves a constant in the current signature and regenerates its
//! dependency closure from there. Thus compile(replay(g)) = g is also the
//! check on all declaration annotations and graph sharing.
use super::{core_text, Binder, Id, Kernel, Node::*, Qty, Rigid, MAX_CHECK_DEPTH, TYPE};
use crate::scope::{graph_visible, Scope};
use std::collections::HashMap;
use std::fmt::Write;

pub(crate) const HEADER: &str = "NO-LF-1\n";

// The syntax bound protects all consumers of a reconstructed judgment.
// In a terminal proof checked by check_graph_proof, the kernel walks
// application spines and lambda introductions in loops. For inert terms
// count these steps separately from nested argument checks, bounding
// both along *every* path. No edge is free. Keep the full syntax bound
// for terms that can compute, be installed or enter source matching.
#[derive(Clone, Copy)]
struct Depth {
    syntax: u16,
    proof: Option<Layers>,
}

#[derive(Clone, Copy)]
struct Layers {
    calls: u16,
    loops: u16,
    head: bool,
}

impl Depth {
    const LEAF: Self = Self {
        syntax: 1,
        proof: None,
    };

    fn constant(k: &Kernel, id: Id) -> Self {
        let inert = matches!(k.rigid_constant(id), Some(Rigid::Parameter));
        Self {
            syntax: 1,
            proof: inert.then_some(Layers {
                calls: 1,
                loops: 1,
                head: true,
            }),
        }
    }

    fn node(node: super::Node, children: &[Self]) -> Result<Self, String> {
        // Each edge contributes to one counter, so even their sum
        // plus the next candidate edge must fit in the depth record.
        const {
            assert!(MAX_CHECK_DEPTH < u16::MAX as usize / 2);
        }
        let syntax = 1 + children.iter().map(|d| d.syntax).max().unwrap_or(0);
        let proof = match node {
            Var(_) => Some(Layers {
                calls: 1,
                loops: 1,
                head: false,
            }),
            Lam(..) => children[0].proof.map(|b| Layers {
                calls: b.calls,
                loops: b.loops + 1,
                head: false,
            }),
            App(..) => children[0]
                .proof
                .filter(|f| f.head)
                .zip(children[1].proof)
                .map(|(f, x)| Layers {
                    calls: f.calls.max(x.calls + 1),
                    loops: (f.loops + 1).max(x.loops),
                    head: true,
                }),
            _ => None,
        }
        .filter(|l| usize::from(l.calls.max(l.loops)) <= MAX_CHECK_DEPTH);
        if usize::from(syntax) > MAX_CHECK_DEPTH && proof.is_none() {
            return Err("LF graph too deep".into());
        }
        Ok(Self { syntax, proof })
    }

    fn ordinary(self) -> Result<(), String> {
        if usize::from(self.syntax) > MAX_CHECK_DEPTH {
            return Err("LF graph too deep".into());
        }
        Ok(())
    }
}

// A compound term inherits its most restricted child. Only ordinary
// private indices can become visible by the forced-argument check.
// Class internals may occur inside a checked declaration's definition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Access {
    Visible,
    Private,
    Internal,
}

fn access(k: &Kernel, scope: &Scope, id: Id) -> Result<Access, String> {
    let name = k.spelling(id).ok_or("unnamed LF constant")?;
    if k.is_instance(id) {
        return Ok(if k.visible_instance(id, scope) {
            Access::Visible
        } else {
            Access::Internal
        });
    }
    if name.starts_with("@class::") {
        return Ok(Access::Internal);
    }
    Ok(if graph_visible(scope, name)? {
        Access::Visible
    } else {
        Access::Private
    })
}

#[derive(Clone, Copy)]
struct Ref {
    index: usize,
    depth: Depth,
    access: Access,
    uses: super::Uses,
}

pub(crate) struct Graph {
    pub text: String,
    // Arena identity avoids revisiting shared syntax. Structural identity
    // also merges identical subterms allocated separately. Neither caches
    // a typing derivation: each occurrence consumes its own resources.
    visited: HashMap<Id, Ref>,
    shared: HashMap<String, usize>,
    scope: Scope,
}

impl Graph {
    pub(crate) fn binding(
        &mut self,
        k: &mut Kernel,
        kind: &str,
        ty: Id,
        term: Id,
    ) -> Result<(), String> {
        let goal = self.root(k, ty)?;
        let body = self.root(k, term)?;
        writeln!(self.text, "{kind} {goal} {body}").unwrap();
        Ok(())
    }

    pub(crate) fn index(&self, id: Id) -> Option<usize> {
        self.visited.get(&id).map(|r| r.index)
    }

    // Query trials rewind all temporary kernel IDs. Keep structural
    // numbering for the next judgment, but forget arena addresses.
    pub(crate) fn forget_addresses(&mut self) {
        self.visited.clear();
    }

    pub fn new(scope: &Scope) -> Self {
        Self {
            text: HEADER.into(),
            visited: HashMap::new(),
            shared: HashMap::new(),
            scope: scope.clone(),
        }
    }

    // In a public declaration f : {0 a : A} -> ... -> P a -> B, an
    // explicit object x : P h can force a private h. Follow the matching
    // occurrence of a through rigid heads only. Compare canonical syntax,
    // never just convertible terms that might contain other private names.
    fn project(
        &self,
        k: &mut Kernel,
        pattern: Id,
        actual: Id,
        binder: usize,
        candidate: usize,
    ) -> Result<bool, String> {
        k.tick()?;
        match (k.node(pattern), k.node(actual)) {
            (Var(i), _) => Ok(i == binder && self.index(actual) == Some(candidate)),
            (App(f, x), App(g, y))
                if k.rigid_head(f).is_some() && k.rigid_head(f) == k.rigid_head(g) =>
            {
                Ok(self.project(k, f, g, binder, candidate)?
                    || self.project(k, x, y, binder, candidate)?)
            }
            _ => Ok(false),
        }
    }

    // Only this application receives permission. Its children (including
    // any other uses of the very same shared node) keep their own scope.
    fn forced(&self, k: &mut Kernel, mut head: Id) -> Result<bool, String> {
        let mut args = Vec::new();
        while let App(f, x) = k.node(head) {
            args.push(x);
            head = f;
        }
        if self.visited[&head].access != Access::Visible || !matches!(k.node(head), Const) {
            return Ok(false);
        }
        let mut ty = k.constant_type(head);
        let mut pending = Vec::new();
        for (j, x) in args.into_iter().rev().enumerate() {
            k.tick()?;
            let Pi(q, dom, cod, visibility) = k.node(ty) else {
                return Ok(false);
            };
            let arg = self.visited[&x];
            if arg.access != Access::Visible {
                if q != Qty::Zero || visibility != Binder::Implicit {
                    return Ok(false);
                }
                pending.push((j, arg.index));
            } else if visibility != Binder::Implicit && matches!(k.node(x), Const) {
                let actual = k.constant_type(x);
                for i in (0..pending.len()).rev() {
                    let (position, value) = pending[i];
                    if self.project(k, dom, actual, j - 1 - position, value)? {
                        pending.swap_remove(i);
                    }
                }
            }
            ty = cod;
        }
        Ok(pending.is_empty())
    }

    // Iterative postorder lets a chain of independently checked globals
    // extend beyond the depth limit on a single piece of LF syntax.
    pub fn root(&mut self, k: &mut Kernel, root: Id) -> Result<usize, String> {
        let i = self.proof(k, root)?;
        self.visited[&root].depth.ordinary()?;
        Ok(i)
    }

    pub(crate) fn proof(&mut self, k: &mut Kernel, root: Id) -> Result<usize, String> {
        let mut work = vec![(root, None)];
        while let Some((t, pending)) = work.pop() {
            k.tick()?;
            if let Some(old) = self.visited.get_mut(&t) {
                // A later %use can expose a formerly private dependency.
                // Keep its graph address and the spelling at first use.
                // Revisit only hidden expressions in a changed scope.
                if old.access == Access::Visible || old.uses == k.uses {
                    continue;
                }
                if matches!(k.node(t), Const) {
                    old.access = access(k, &self.scope, t)?;
                    old.uses = k.uses;
                    continue;
                }
            }
            let Some((mut line, children)) = pending else {
                let (line, children) = match k.node(t) {
                    Type => ("type".into(), vec![]),
                    Num(n) => (format!("num {}", k.pool.show(n)), vec![]),
                    Integer(n) => (format!("int {}", k.pool.show(n)), vec![]),
                    Const => {
                        let d = k.find_decl(t).ok_or("unnamed LF constant")?;
                        let name = k.spelling(t).unwrap();
                        match d.body {
                            Some(v) => (format!("def {name}"), vec![d.ty, v]),
                            None => (format!("const {name}"), vec![d.ty]),
                        }
                    }
                    node => core_text::syntax(node, true)?,
                };
                let finish = work.len();
                work.push((t, None));
                work.extend(children.iter().rev().map(|&x| (x, None)));
                work[finish].1 = Some((line, children));
                continue;
            };
            let mut ds = [Depth::LEAF; 3];
            let arity = children.len();
            let mut visibility = Access::Visible;
            for (i, id) in children.into_iter().enumerate() {
                let r = self.visited[&id];
                ds[i] = r.depth;
                visibility = visibility.max(r.access);
                write!(line, " {}", r.index).unwrap();
            }
            let depth = if matches!(k.node(t), Const) {
                // Referencing a public declaration does not give its caller
                // direct access to names imported privately by its module.
                visibility = access(k, &self.scope, t)?;
                for d in &ds[..arity] {
                    d.ordinary()?;
                }
                if let Some(info) = k.constructors.get(&t) {
                    write!(line, " constructor {} {}", info.position, info.count).unwrap();
                } else if let Some(arity) = k.eliminators.get(&t) {
                    write!(line, " eliminator {arity}").unwrap();
                } else if let Some((lift, class)) = k.quotient {
                    if t == lift {
                        line.push_str(" lift");
                    } else if t == class {
                        line.push_str(" class");
                    }
                }
                Depth::constant(k, t)
            } else {
                Depth::node(k.node(t), &ds[..arity])?
            };
            if visibility == Access::Private
                && matches!(k.node(t), App(_, x) if self.visited[&x].access == Access::Visible)
                && self.forced(k, t)?
            {
                visibility = Access::Visible;
            }
            let index = if let Some(&i) = self.shared.get(&line) {
                i
            } else {
                let i = self.shared.len();
                writeln!(self.text, "{line}").unwrap();
                self.shared.insert(line, i);
                i
            };
            self.visited.insert(
                t,
                Ref {
                    index,
                    depth,
                    access: visibility,
                    uses: k.uses,
                },
            );
        }
        let r = self.visited[&root];
        match r.access {
            Access::Visible => Ok(r.index),
            Access::Private => Err("explicit term names a private import".into()),
            Access::Internal => Err("explicit term names private class evidence".into()),
        }
    }
}

pub(crate) struct Reader<'a> {
    scope: Scope,
    lines: std::str::Lines<'a>,
    nodes: Vec<(Id, Depth)>,
}

fn index(s: &str) -> Result<usize, String> {
    s.parse().map_err(|_| "invalid LF graph index".into())
}

impl<'a> Reader<'a> {
    pub fn new(body: &'a str, scope: &Scope) -> Self {
        Self {
            scope: scope.clone(),
            lines: body.lines(),
            nodes: Vec::new(),
        }
    }

    // Arithmetic assignments follow their check. The source fixes the
    // number and order of inputs, and owns all operations and sort checks.
    pub fn inputs(&mut self, k: &mut Kernel, n: usize) -> Result<Vec<crate::number::Word>, String> {
        let mut values = Vec::with_capacity(n);
        for _ in 0..n {
            k.tick()?;
            let field = self
                .lines
                .next()
                .and_then(|row| row.strip_prefix("input "))
                .ok_or("missing LF graph input")?;
            let &(id, _) = self
                .nodes
                .get(index(field)?)
                .ok_or("invalid LF input index")?;
            let Integer(value) = k.node(id) else {
                return Err("expected integer LF input".into());
            };
            values.push(value);
        }
        Ok(values)
    }

    // Read one judgment under the signature checked up to this point.
    // Names, metadata, grades and references must all round-trip exactly.
    pub fn judgment(&mut self, k: &mut Kernel) -> Result<(Id, Id), String> {
        self.read(k, false)
    }

    pub(crate) fn query(&mut self, k: &mut Kernel) -> Result<(Id, Id), String> {
        self.read(k, true)
    }

    fn read(&mut self, k: &mut Kernel, terminal: bool) -> Result<(Id, Id), String> {
        let hint = k.remember_name("_".into());
        for line in self.lines.by_ref() {
            k.tick()?;
            let mut ds = [Depth::LEAF; 3];
            let mut arity = 0;
            let mut child = |s: &str| -> Result<Id, String> {
                let &(id, d) = self
                    .nodes
                    .get(index(s)?)
                    .ok_or("forward LF graph reference")?;
                ds[arity] = d;
                arity += 1;
                Ok(id)
            };
            // Longest instruction: a constructor declaration with position
            // and count. Query patterns and annotations are compared in full
            // through canonical replay, never interpreted as source.
            let fields: Vec<_> = line.splitn(6, ' ').collect();
            let node = match fields.as_slice() {
                ["query", ..] => continue,
                ["check", goal, term]
                | ["bind", _, goal, term]
                | ["find" | "contra", _, _, goal, term] => {
                    let roots = (child(goal)?, child(term)?);
                    ds[0].ordinary()?;
                    if !terminal {
                        ds[1].ordinary()?;
                    }
                    if !k.fixed_under(roots.0, 0) || !k.fixed_under(roots.1, 0) {
                        return Err("out-of-scope LF graph variable".into());
                    }
                    return Ok(roots);
                }
                ["type"] => {
                    self.nodes.push((TYPE, Depth::LEAF));
                    continue;
                }
                ["const" | "def", name, ..] => {
                    // The canonical graph checks where a private node
                    // occurs. Reject alias spellings before kernel lookup.
                    graph_visible(&self.scope, name)?;
                    let id = k.lookup(name)?;
                    self.nodes.push((id, Depth::constant(k, id)));
                    continue;
                }
                ["num" | "int", n] => {
                    let signed = fields[0] == "int";
                    let digits = if signed {
                        n.strip_prefix('-').unwrap_or(n)
                    } else {
                        n
                    };
                    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                        return Err("invalid LF graph literal".into());
                    }
                    for _ in digits.bytes() {
                        k.tick()?;
                    }
                    let w = k.pool.integer(n);
                    if signed {
                        Integer(w)
                    } else {
                        Num(w)
                    }
                }
                ["var", i] => Var(index(i)?),
                ["decide"] => Decide,
                [tag @ ("pi" | "implicit" | "arrow"), q, a, b] => {
                    let grade = match *q {
                        "0" => Qty::Zero,
                        "1" => Qty::One,
                        "w" => Qty::Many,
                        _ => return Err("invalid LF graph grade".into()),
                    };
                    let binder = match *tag {
                        "pi" => Binder::Named(hint),
                        "implicit" => Binder::Implicit,
                        _ => Binder::Arrow,
                    };
                    Pi(grade, child(a)?, child(b)?, binder)
                }
                ["lam", b] => Lam(hint, child(b)?),
                ["app", f, x] => App(child(f)?, child(x)?),
                ["with", a, b] => With(child(a)?, child(b)?),
                ["pair", a, b] => Pair(child(a)?, child(b)?),
                ["fst" | "snd", x] => Proj(fields[0] == "fst", child(x)?),
                ["inl" | "inr", x] => Inj(fields[0] == "inl", child(x)?),
                ["cases", x, l, r] => Cases(child(x)?, child(l)?, child(r)?),
                ["not", x] => Not(child(x)?),
                ["cut", x, n] => Cut(child(x)?, child(n)?),
                ["counter", x, n] => Counter(child(x)?, child(n)?),
                ["unpack", x, h] => Unpack(child(x)?, child(h)?),
                _ => return Err("unknown LF graph node".into()),
            };
            let depth = Depth::node(node, &ds[..arity])?;
            self.nodes.push((k.push(node), depth));
        }
        Err("missing LF graph judgment".into())
    }
}

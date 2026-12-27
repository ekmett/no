//! Canonical evidence for a checked LF signature. Graphs never declare names:
//! replay resolves a constant in the current signature and regenerates its
//! dependency closure from there. Thus compile(replay(g)) = g is also the
//! check on all declaration annotations and graph sharing.
use super::{core_text, Binder, Id, Kernel, Node::*, Qty, Rigid, MAX_CHECK_DEPTH, TYPE};
use crate::scope::{graph_visible, Scope};
use std::collections::HashMap;
use std::fmt::Write;

pub(crate) const HEADER: &str = "NO-LF-1\n";

// A representation limit can depend on the selected term even when
// its LF derivation is valid. Grammar, checker and canonicality errors
// must never be mistaken for an alternative that search can discard.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum GraphError {
    Limit(String),
    Other(String),
}

impl From<String> for GraphError {
    fn from(message: String) -> Self {
        Self::Other(message)
    }
}

impl From<&str> for GraphError {
    fn from(message: &str) -> Self {
        Self::Other(message.into())
    }
}

impl From<GraphError> for String {
    fn from(error: GraphError) -> Self {
        match error {
            GraphError::Limit(message) | GraphError::Other(message) => message,
        }
    }
}

// Only the declaration can fix the expected type. Never substitute
// earlier arguments or unfold an alias to justify a private index.
impl Kernel {
    pub(crate) fn declared_argument(
        &mut self,
        head: Id,
        position: usize,
    ) -> Result<Option<Id>, String> {
        let Some((_, domain, _, binder)) = self.declared_binder(head, position)? else {
            return Ok(None);
        };
        Ok((binder != Binder::Implicit).then_some(domain))
    }

    fn declared_binder(
        &mut self,
        head: Id,
        mut position: usize,
    ) -> Result<Option<(Qty, Id, Id, Binder)>, String> {
        if !matches!(self.node(head), Const) {
            return Ok(None);
        }
        let mut ty = self.constant_type(head);
        while let Pi(q, domain, rest, binder) = self.node(ty) {
            self.tick()?;
            if position == 0 {
                return Ok(Some((q, domain, rest, binder)));
            }
            position -= 1;
            ty = rest;
        }
        Ok(None)
    }

    // Read this occurrence in the result of the child declaration. Its
    // argument and its enclosing field are checked independently by LF.
    pub(crate) fn forced_carrier(
        &mut self,
        head: Id,
        arity: usize,
        position: usize,
        expected: Id,
    ) -> Result<Option<Id>, String> {
        if position >= arity {
            return Ok(None);
        }
        let Some((Qty::Zero, TYPE, mut result, Binder::Implicit)) =
            self.declared_binder(head, position)?
        else {
            return Ok(None);
        };
        let binder = arity - 1 - position;
        for _ in 0..binder {
            self.tick()?;
            let Pi(_, _, rest, _) = self.node(result) else {
                return Ok(None);
            };
            result = rest;
        }
        self.project_index(result, expected, binder, |k, id| {
            matches!(k.node(id), Const) && k.constant_type(id) == TYPE && k.rigid_head(id).is_some()
        })
    }

    // Walk only corresponding arguments of identical rigid heads.
    // Do not use convertibility to authorize a different private name.
    fn project_index(
        &mut self,
        pattern: Id,
        actual: Id,
        binder: usize,
        accept: impl Fn(&Kernel, Id) -> bool,
    ) -> Result<Option<Id>, String> {
        self.rigid_pairs(pattern, actual, |k, p, a| {
            matches!(k.node(p), Var(i) if i == binder) && accept(k, a)
        })
    }

    // Present each matched position before considering its descendants.
    // Stop on the first requested position, or visit the whole equation.
    pub(crate) fn rigid_pairs(
        &mut self,
        pattern: Id,
        actual: Id,
        mut accept: impl FnMut(&Kernel, Id, Id) -> bool,
    ) -> Result<Option<Id>, String> {
        self.rigid_fields(pattern, actual, |_| None, |k, p, a, _| accept(k, p, a))
    }

    // A supplied partial family can account for the leading arguments
    // of the rigid head. Its captured values are never projected. Match
    // only head and arity and report which paths used this alignment.
    pub(crate) fn rigid_fields(
        &mut self,
        pattern: Id,
        actual: Id,
        prefix: impl Fn(Id) -> Option<Id>,
        mut accept: impl FnMut(&Kernel, Id, Id, bool) -> bool,
    ) -> Result<Option<Id>, String> {
        let mut pending = Vec::new();
        // Descendants of the outermost matched prefix occupy a contiguous
        // suffix of the work stack. No per-pair flag or second scan.
        let mut boundary = None;
        let mut next = Some((pattern, actual));
        while let Some((mut p, mut a)) = next {
            self.tick()?;
            if accept(self, p, a, boundary.is_some()) {
                return Ok(Some(a));
            }
            let mark = pending.len();
            while let (App(f, x), App(g, y)) = (self.node(p), self.node(a)) {
                self.tick()?;
                pending.push((x, y));
                p = f;
                a = g;
            }
            if matches!(self.node(a), Symbol(_)) && pending.len() > mark {
                if let Some(value) = prefix(a) {
                    a = value;
                    while let (App(f, _), App(g, _)) = (self.node(p), self.node(a)) {
                        self.tick()?;
                        p = f;
                        a = g;
                    }
                    boundary.get_or_insert(mark);
                }
            }
            if p != a || !matches!(self.node(p), Const) || self.rigid_head(p).is_none() {
                pending.truncate(mark);
            }
            if boundary == Some(pending.len()) {
                boundary = None;
            }
            next = pending.pop();
        }
        Ok(None)
    }
}

// The ordinary bound applies to all reusable terms. In a terminal query
// proof only, a rigid application can suspend an inert argument in the
// kernel's heap work list (checking::drive). Each such edge pays for the
// operand check or cache hit. Keep a bound on each uninterrupted prefix:
// even a neutral function may be scanned for an eliminator on every apply.
#[derive(Clone, Copy)]
struct Depth {
    syntax: u16,
    proof: Option<Prefix>,
}

#[derive(Clone, Copy)]
struct Prefix {
    length: u16,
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
            proof: inert.then_some(Prefix {
                length: 1,
                head: true,
            }),
        }
    }

    fn node(node: super::Node, children: &[Self]) -> Result<Self, GraphError> {
        // A long proof can be shared by a later judgment. Its ordinary
        // depth must stay over the limit even after it outgrows a u16.
        const {
            assert!(MAX_CHECK_DEPTH < u16::MAX as usize);
        }
        let syntax = children
            .iter()
            .map(|d| d.syntax)
            .max()
            .unwrap_or(0)
            .saturating_add(1);
        let proof = match node {
            Var(_) => Some(Prefix {
                length: 1,
                head: false,
            }),
            Lam(..) => children[0].proof.map(|b| Prefix {
                length: b.length + 1,
                head: false,
            }),
            App(..) if children[1].proof.is_some() => {
                children[0].proof.filter(|f| f.head).map(|f| Prefix {
                    length: f.length + 1,
                    head: true,
                })
            }
            _ => None,
        }
        .filter(|p| usize::from(p.length) <= MAX_CHECK_DEPTH);
        if usize::from(syntax) > MAX_CHECK_DEPTH && proof.is_none() {
            return Err(GraphError::Limit("LF graph too deep".into()));
        }
        Ok(Self { syntax, proof })
    }

    fn ordinary(self) -> Result<(), GraphError> {
        if usize::from(self.syntax) > MAX_CHECK_DEPTH {
            return Err(GraphError::Limit("LF graph too deep".into()));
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
    ) -> Result<(), GraphError> {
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

    // Each new structural key gets the next unused index. Successful
    // appends retain that numbering, never the trial's arena addresses.
    pub(crate) fn append_query<E>(
        &mut self,
        write: impl FnOnce(&mut Self) -> Result<(), E>,
    ) -> Result<(), E> {
        let bytes = self.text.len();
        let next = self.shared.len();
        let result = write(self);
        self.forget_addresses();
        if result.is_err() {
            self.text.truncate(bytes);
            if self.shared.len() != next {
                self.shared.retain(|_, id| *id < next);
            }
        }
        result
    }

    pub fn new(scope: &Scope) -> Self {
        Self {
            text: HEADER.into(),
            visited: HashMap::new(),
            shared: HashMap::new(),
            scope: scope.clone(),
        }
    }

    // Only this application receives permission. Its children (including
    // any other uses of the very same shared node) keep their own scope.
    fn forced(&self, k: &mut Kernel, term: Id, expected: Option<Id>) -> Result<bool, String> {
        let mut args = Vec::new();
        let head = k.read_spine(term, &mut args)?;
        if self.visited[&head].access != Access::Visible || !matches!(k.node(head), Const) {
            return Ok(false);
        }
        if let Some(domain) = expected {
            // Every hidden carrier must be forced by this domain alone.
            for (position, &x) in args.iter().enumerate() {
                let arg = self.visited[&x];
                if arg.access != Access::Visible {
                    let Some(actual) = k.forced_carrier(head, args.len(), position, domain)? else {
                        return Ok(false);
                    };
                    if self.index(actual) != Some(arg.index) {
                        return Ok(false);
                    }
                }
            }
            return Ok(true);
        }
        // In f : {0 a : A} -> ... -> P a -> B, an explicit object
        // x : P h can also force a private h.
        let mut ty = k.constant_type(head);
        let mut pending = Vec::new();
        for (j, x) in args.into_iter().enumerate() {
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
                    if k.project_index(dom, actual, j - 1 - position, |_, id| {
                        self.index(id) == Some(value)
                    })?
                    .is_some()
                    {
                        pending.swap_remove(i);
                    }
                }
            }
            ty = cod;
        }
        Ok(pending.is_empty())
    }

    fn application(&self, k: &mut Kernel, t: Id) -> Result<bool, String> {
        let App(mut f, x) = k.node(t) else {
            return Ok(false);
        };
        if self.visited[&x].access == Access::Visible {
            return self.forced(k, t, None);
        }
        if self.visited[&f].access != Access::Visible || !matches!(k.node(x), App(..)) {
            return Ok(false);
        }
        let mut position = 0;
        while let App(head, _) = k.node(f) {
            k.tick()?;
            f = head;
            position += 1;
        }
        if self.visited[&f].access != Access::Visible {
            return Ok(false);
        }
        let Some(domain) = k.declared_argument(f, position)? else {
            return Ok(false);
        };
        self.forced(k, x, Some(domain))
    }

    // Iterative postorder lets a chain of independently checked globals
    // extend beyond the depth limit on a single piece of LF syntax.
    pub fn root(&mut self, k: &mut Kernel, root: Id) -> Result<usize, GraphError> {
        let i = self.proof(k, root)?;
        self.visited[&root].depth.ordinary()?;
        Ok(i)
    }

    pub(crate) fn proof(&mut self, k: &mut Kernel, root: Id) -> Result<usize, GraphError> {
        self.intern(k, root, true)
    }

    // Compare open terms in a single checked context. The declarations
    // are fixed. Keep the graph's structural keys and forget trial IDs.
    pub(super) fn spine(&mut self, k: &mut Kernel, root: Id) -> Result<usize, String> {
        let result = self.intern(k, root, false);
        self.forget_addresses();
        result.map_err(String::from)
    }

    fn intern(&mut self, k: &mut Kernel, root: Id, export: bool) -> Result<usize, GraphError> {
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
                    Const if !export => (format!("global {t}"), vec![]),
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
            let depth = if !export {
                Depth::LEAF
            } else if matches!(k.node(t), Const) {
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
            if visibility == Access::Private && self.application(k, t)? {
                visibility = Access::Visible;
            }
            let index = if let Some(&i) = self.shared.get(&line) {
                i
            } else {
                let i = self.shared.len();
                if export {
                    writeln!(self.text, "{line}").unwrap();
                }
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
            Access::Private => Err(GraphError::Limit(
                "explicit term names a private import".into(),
            )),
            Access::Internal => Err(GraphError::Limit(
                "explicit term names private class evidence".into(),
            )),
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
    pub fn judgment(&mut self, k: &mut Kernel) -> Result<(Id, Id), GraphError> {
        self.read(k, false)
    }

    pub(crate) fn query(&mut self, k: &mut Kernel) -> Result<(Id, Id), GraphError> {
        self.read(k, true)
    }

    fn read(&mut self, k: &mut Kernel, terminal: bool) -> Result<(Id, Id), GraphError> {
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

#[test]
fn terminal_operands_on_a_small_stack() -> Result<(), String> {
    use crate::lf_parse::{compile_proof, replay, Modules};
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let modules = Modules::default();
            let source = "o : type\nz : o\nother : o\nstep : o -> o\n\
                same : o -> o -> type\nr : (x : o) -> same x x\n\
                use : (f : o -> o) -> same (f z) (f z) -> o\n\
                wrap : (o -o o) -> o\nerase : (0 x : o) -> (0 y : o) -> o\n%query o";
            let budget = 1_000_000;
            let depth = 8 * MAX_CHECK_DEPTH;
            let steps = |x| format!("{}{x}{}", "step (".repeat(depth), ")".repeat(depth));

            // The domain applies the submitted lambda. Conversion must see
            // the argument at the very bottom, even on a failing comparison.
            let term = format!("%check use (x => {}) (r ({})) : o", steps("x"), steps("z"));
            let graph = compile_proof(&modules, source, &term, budget)?;
            assert_eq!(compile_proof(&modules, source, &graph, budget)?, graph);
            let wrong = source.replace("(f z)", "(f other)");
            let err = replay(&modules, &wrong, &graph, budget).unwrap_err();
            assert!(err.contains("type mismatch"), "{err}");

            // The same graph edge is legal erased, but cannot discard
            // a linear binder when its second occurrence is live.
            let wrapped = format!("(wrap (x => {}))", steps("z"));
            let term = format!("%check erase {wrapped} {wrapped} : o");
            let graph = compile_proof(&modules, source, &term, budget)?;
            assert_eq!(replay(&modules, source, &graph, budget)?, 1);
            let live = source.replace("(0 y : o)", "o");
            let err = replay(&modules, &live, &graph, budget).unwrap_err();
            assert!(err.contains("unused at scope exit"), "{err}");
            Ok(())
        })
        .unwrap()
        .join()
        .unwrap()
}

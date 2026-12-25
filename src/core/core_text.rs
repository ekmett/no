//! Export a reachable, explicit LF term graph. Keep binders and usages
//! as checked, including implicit applications. Do not quote normal forms.
use super::{Binder, Id, Kernel, Node, Node::*, Qty, NAT, TYPE};
use std::collections::HashMap;

// Both graph readers use the same locally nameless syntax. The Lean
// fragment omits product visibility. Source-bound replay preserves it.
pub(super) fn syntax(node: Node, visibility: bool) -> Result<(String, Vec<Id>), String> {
    let (tag, children) = match node {
        Var(i) => return Ok((format!("var {i}"), Vec::new())),
        Decide => ("decide", vec![]),
        Pi(q, a, b, binder) => {
            let product = match binder {
                Binder::Implicit if visibility => "implicit",
                Binder::Arrow if visibility => "arrow",
                _ => "pi",
            };
            let grade = if q == Qty::Many { "w" } else { q.name() };
            return Ok((format!("{product} {grade}"), vec![a, b]));
        }
        Lam(_, b) => ("lam", vec![b]),
        App(f, x) => ("app", vec![f, x]),
        With(a, b) => ("with", vec![a, b]),
        Pair(x, y) => ("pair", vec![x, y]),
        Proj(l, x) => (if l { "fst" } else { "snd" }, vec![x]),
        Inj(l, x) => (if l { "inl" } else { "inr" }, vec![x]),
        Cases(x, l, r) => ("cases", vec![x, l, r]),
        Not(a) => ("not", vec![a]),
        Cut(x, n) => ("cut", vec![x, n]),
        Counter(x, n) => ("counter", vec![x, n]),
        Unpack(p, h) => ("unpack", vec![p, h]),
        _ => return Err("unclassified core node".into()),
    };
    Ok((tag.into(), children))
}

struct Graph {
    nodes: HashMap<Id, usize>,
    text: String,
    next: usize,
}

impl Graph {
    fn visit(&mut self, k: &mut Kernel, t: Id) -> Result<usize, String> {
        if let Some(&i) = self.nodes.get(&t) {
            return Ok(i);
        }
        k.tick()?;
        // Instantiate fully applied transparent type families even in
        // binder domains and type arguments. Never unfold an object
        // application: its original argument uses must reach the checker.
        if matches!(k.node(t), App(..)) {
            let mut head = t;
            let mut arity = 0;
            while let App(f, _) = k.node(head) {
                arity += 1;
                head = f;
            }
            if let Some(d) = k.find_decl(head).filter(|d| d.body.is_some()) {
                let mut kind = d.ty;
                while arity > 0 {
                    let Pi(_, _, cod, _) = k.node(kind) else {
                        break;
                    };
                    arity -= 1;
                    kind = cod;
                }
                if arity == 0 && kind == TYPE {
                    let expanded = k.whnf(t)?;
                    if expanded != t {
                        let i = self.visit(k, expanded)?;
                        self.nodes.insert(t, i);
                        return Ok(i);
                    }
                }
            }
        }
        let line = match k.node(t) {
            Type => "type".into(),
            Integer(_) => return Err("signed integer outside the natural core graph".into()),
            Const if k.integer_head(t) => {
                return Err("signed integer outside the natural core graph".into())
            }
            Const if t == NAT => "nat".into(),
            Const if t == k.add => "add".into(),
            Const if t == k.mul => "mul".into(),
            Const if t == k.lt => "lt".into(),
            Const if t == k.ne => "ne".into(),
            Const => {
                let d = k.decl(t);
                let ty = d.ty;
                match d.body {
                    Some(v) if ty == TYPE => {
                        let i = self.visit(k, v)?;
                        self.nodes.insert(t, i);
                        return Ok(i);
                    }
                    Some(v) => format!("as {} {}", self.visit(k, ty)?, self.visit(k, v)?),
                    None if ty == TYPE => format!("atom {}", d.name),
                    None => return Err(format!("unsupported core constant {}", k.render(t, 1))),
                }
            }
            Num(n) => format!("num {}", k.pool.show(n)),
            node => {
                let (mut text, children) = syntax(node, false)?;
                for child in children {
                    text.push(' ');
                    text.push_str(&self.visit(k, child)?.to_string());
                }
                text
            }
        };
        let id = self.next;
        self.next += 1;
        self.nodes.insert(t, id);
        self.text.push_str(&line);
        self.text.push('\n');
        Ok(id)
    }
}

impl Kernel {
    pub fn core_text(&mut self, name: &str) -> Result<String, String> {
        let id = self.lookup(name)?;
        let d = self.decl(id);
        let goal = d.ty;
        let Some(term) = d.body else {
            return Err("core export requires a definition".into());
        };
        self.check_closed(goal, TYPE, false)?;
        self.check_closed(term, goal, true)?;
        let mut graph = Graph {
            next: 0,
            nodes: HashMap::new(),
            text: "NO-CORE-1\n".into(),
        };
        // Instantiate a transparent predicate at its chosen arguments.
        // Do not normalize the arithmetic syntax inside the formula or
        // any part of the proposed proof.
        let target = if matches!(self.node(goal), App(..)) {
            self.whnf(goal)?
        } else {
            goal
        };
        let a = graph.visit(self, target)?;
        let t = graph.visit(self, term)?;
        graph.text.push_str(&format!("check {} {}\n", a, t));
        Ok(graph.text)
    }
}

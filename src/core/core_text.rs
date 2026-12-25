//! Export a reachable, explicit LF term graph. Keep binders and usages
//! as checked, including implicit applications. Do not quote normal forms.
use super::{Id, Kernel, Node::*, Qty, NAT, TYPE};
use std::collections::HashMap;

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
            if let Some(&(mut kind, Some(_))) = k.decls.get(&head) {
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
                let (ty, value) = k.decls[&t];
                match value {
                    Some(v) if ty == TYPE => {
                        let i = self.visit(k, v)?;
                        self.nodes.insert(t, i);
                        return Ok(i);
                    }
                    Some(v) => format!("as {} {}", self.visit(k, ty)?, self.visit(k, v)?),
                    None if ty == TYPE => format!("atom {}", k.spelling(t).unwrap()),
                    None => return Err(format!("unsupported core constant {}", k.render(t, 1))),
                }
            }
            Var(i) => format!("var {}", i),
            Num(n) => format!("num {}", k.pool.show(n)),
            Decide => "decide".into(),
            Pi(q, a, b, _) => format!(
                "pi {} {} {}",
                if q == Qty::Many { "w" } else { q.name() },
                self.visit(k, a)?,
                self.visit(k, b)?
            ),
            Lam(_, b) => format!("lam {}", self.visit(k, b)?),
            App(f, x) => format!("app {} {}", self.visit(k, f)?, self.visit(k, x)?),
            With(a, b) => format!("with {} {}", self.visit(k, a)?, self.visit(k, b)?),
            Pair(x, y) => format!("pair {} {}", self.visit(k, x)?, self.visit(k, y)?),
            Proj(l, x) => format!("{} {}", if l { "fst" } else { "snd" }, self.visit(k, x)?),
            Inj(l, x) => format!("{} {}", if l { "inl" } else { "inr" }, self.visit(k, x)?),
            Cases(x, l, r) => format!(
                "cases {} {} {}",
                self.visit(k, x)?,
                self.visit(k, l)?,
                self.visit(k, r)?
            ),
            Not(a) => format!("not {}", self.visit(k, a)?),
            Cut(x, n) => format!("cut {} {}", self.visit(k, x)?, self.visit(k, n)?),
            Counter(x, n) => format!("counter {} {}", self.visit(k, x)?, self.visit(k, n)?),
            Unpack(p, h) => format!("unpack {} {}", self.visit(k, p)?, self.visit(k, h)?),
            Kind | Symbol(_) => return Err("unclassified core node".into()),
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
        let (goal, body) = self.decls[&id];
        let Some(term) = body else {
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

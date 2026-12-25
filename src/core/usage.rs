//! Reverse accumulation of usage on the multiplicative part of a proof.
//! A shared node is visited once per sweep, after all its incoming edges.
//! Alternatives and binders delimit sweeps. Their summaries reenter the DAG.
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Qty {
    Zero,
    One,
    Many,
}
use Qty::*;

impl Qty {
    pub fn name(self) -> &'static str {
        match self {
            Zero => "0",
            One => "1",
            Many => "many",
        }
    }
    pub fn plus(self, b: Self) -> Self {
        if self == Zero {
            b
        } else if b == Zero {
            self
        } else {
            Many
        }
    }
    pub fn scale(self, b: Self) -> Self {
        if self == Zero || b == Zero {
            Zero
        } else if self == One && b == One {
            One
        } else {
            Many
        }
    }
    pub fn join(self, b: Self) -> Self {
        if self == b {
            self
        } else {
            Many
        }
    }
}

pub type Use = usize;
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Empty,
    Var(usize), // lexical level, starting at zero
    App(Use, Qty, Use),
}
pub struct Tape {
    partial: bool,
    nodes: Vec<Node>,
    index: HashMap<Node, Use>,
}
impl Tape {
    pub fn new(partial: bool) -> Self {
        Self {
            partial,
            nodes: vec![Node::Empty],
            index: HashMap::new(),
        }
    }
    fn intern(&mut self, n: Node) -> Use {
        if let Some(&i) = self.index.get(&n) {
            return i;
        }
        let i = self.nodes.len();
        self.nodes.push(n);
        self.index.insert(n, i);
        i
    }
    pub fn var(&mut self, level: usize) -> Use {
        self.intern(Node::Var(level))
    }
    pub fn app(&mut self, f: Use, q: Qty, a: Use) -> Use {
        if q == Zero || a == 0 {
            return f;
        }
        if f == 0 && q == One {
            return a;
        }
        self.intern(Node::App(f, q, a))
    }
    fn sweep(&self, root: Use, depth: usize) -> Vec<Qty> {
        let mut uses = vec![Zero; depth];
        let mut demand = vec![Zero; root + 1];
        demand[root] = One;
        for i in (1..=root).rev() {
            let d = demand[i];
            if d == Zero {
                continue;
            }
            match self.nodes[i] {
                Node::Var(j) => uses[j] = uses[j].plus(d),
                Node::App(f, q, a) => {
                    demand[f] = demand[f].plus(d);
                    demand[a] = demand[a].plus(d.scale(q));
                }
                Node::Empty => (),
            }
        }
        uses
    }
    fn summary(&mut self, usage: &[Qty]) -> Use {
        let mut out = 0;
        for (i, &q) in usage.iter().enumerate() {
            if q != Zero {
                let v = self.var(i);
                out = self.app(out, q, v);
            }
        }
        out
    }
    pub fn alternatives(&mut self, a: Use, b: Use, depth: usize) -> Use {
        if a == b {
            return a;
        }
        let mut left = self.sweep(a, depth);
        let right = self.sweep(b, depth);
        for i in 0..depth {
            // Further holes can repair an unused branch, but cannot
            // repair two uses along a single path. Until the final hole,
            // compute the maximum demand so far over alternative paths.
            left[i] = if self.partial && left[i] == Zero {
                right[i]
            } else if self.partial && right[i] == Zero {
                left[i]
            } else {
                left[i].join(right[i])
            };
        }
        self.summary(&left)
    }
    pub fn discharge(&mut self, body: Use, depth: usize) -> (Use, Qty) {
        let mut uses = self.sweep(body, depth + 1);
        let actual = uses.pop().unwrap();
        (self.summary(&uses), actual)
    }
}

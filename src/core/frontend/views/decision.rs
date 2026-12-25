//! A positive call to a transparent decision has its own decide branch.
//! Explicit evidence can also apply through a convertible family name.
use super::{visible, HashMap, HashSet, Id, Kernel, Node, Program, INT, NAT};
use crate::frontend::{Arithmetic, Clause};
use crate::lf::TYPE;
use crate::number::Word;

// A structural index on the checked LF body, never the flattened guards.
// Keep comparison direction, connective shape, and the ordered input sorts.
#[derive(Hash, Eq, PartialEq)]
enum Part {
    Sort(Id),
    Var(usize),
    Const(Id),
    Num(Word),
    Integer(Word),
    App,
    Not,
    With,
}

struct Signature {
    key: Vec<Part>,
    body: Id,
    covered: bool,
}

// Equal saturated bodies at the same scalar inputs justify reuse of
// evidence. Recovering the inputs from a conclusion is stronger: each
// slot needs a path through rigid heads, not just a computed occurrence.
fn signature(k: &mut Kernel, head: Id, arity: usize) -> Result<Option<Signature>, String> {
    let mut key = Vec::new();
    let mut kind = k.constant_type(head);
    let mut t = head;
    for i in 0..arity {
        let Node::Pi(_, domain, body, _) = k.node(kind) else {
            return Ok(None);
        };
        let sort = k.whnf(domain)?;
        if !matches!(sort, NAT | INT) {
            return Ok(None);
        }
        key.push(Part::Sort(sort));
        let x = k.push(Node::Var(i));
        t = k.push(Node::App(t, x));
        kind = body;
    }
    let root = k.whnf(t)?;
    if kind != TYPE || !Arithmetic::decision(k, root) {
        return Ok(None);
    }
    let mut todo = vec![(root, true)];
    let mut retained = vec![false; arity];
    while let Some((t, rigid)) = todo.pop() {
        let id = k.whnf(t)?;
        key.push(match k.node(id) {
            Node::Var(i) if i < arity => {
                retained[i] |= rigid;
                Part::Var(i)
            }
            Node::Const => Part::Const(id),
            Node::Num(w) => Part::Num(w),
            Node::Integer(w) => Part::Integer(w),
            Node::With(a, b) => {
                todo.extend([(b, rigid), (a, rigid)]);
                Part::With
            }
            Node::Not(a) => {
                todo.push((a, rigid));
                Part::Not
            }
            Node::App(f, x) => {
                let rigid = rigid && k.rigid_head(id).is_some();
                todo.extend([(x, rigid), (f, rigid)]);
                Part::App
            }
            _ => return Ok(None),
        });
    }
    Ok(Some(Signature {
        key,
        body: root,
        covered: retained.into_iter().all(|b| b),
    }))
}

struct Family<'a> {
    representative: Id,
    body: Id,
    members: Vec<&'a str>,
    covered: bool,
}

impl Program {
    // Each spelling keeps its own decide branch in source order, with
    // its own weight label. Only named constructors cross this boundary.
    pub fn admits(&self, name: &str, c: &Clause) -> bool {
        c.name == name
            || (!self.decisions.is_empty()
                && c.constructor
                    .as_deref()
                    .is_some_and(|ctor| ctor != "decide")
                && self
                    .decisions
                    .get(name)
                    .is_some_and(|class| self.decisions.get(&c.name) == Some(class)))
    }

    // Every registered class includes an explicit proof besides decide.
    pub fn shared_decision(&self, name: &str) -> bool {
        self.decisions.contains_key(name)
    }

    pub fn resolve_decisions(&mut self, k: &mut Kernel) -> Result<(), String> {
        let decisions = self
            .clauses
            .iter()
            .filter(|c| c.constructor.as_deref() == Some("decide"));
        if decisions.clone().nth(1).is_none() {
            return Ok(());
        }
        let named: HashSet<_> = self
            .clauses
            .iter()
            .filter(|c| {
                c.constructor
                    .as_deref()
                    .is_some_and(|label| label != "decide")
            })
            .map(|c| c.name.as_str())
            .collect();
        if !decisions.clone().any(|c| named.contains(c.name.as_str())) {
            return Ok(());
        }
        // Compare each member only to its bucket representative.
        // A rejected or unsupported probe never supplies evidence.
        let mut groups = HashMap::new();
        for c in decisions {
            if !visible(&self.scope, &c.name) {
                continue;
            }
            let id = k.lookup(&c.name)?;
            let Some(Signature { key, body, covered }) = signature(k, id, c.head.len())? else {
                continue;
            };
            let family = groups.entry(key).or_insert_with(|| Family {
                representative: id,
                body,
                members: Vec::new(),
                covered,
            });
            if k.equal_at(family.body, body, c.head.len())? {
                family.members.push(c.name.as_str());
                family.covered &= covered;
            } else {
                self.blocked.insert(c.name.clone());
                family.covered = false;
            }
        }
        for family in groups.into_values() {
            if family.members.len() < 2 || !family.members.iter().any(|name| named.contains(name)) {
                continue;
            }
            for name in family.members {
                self.decisions
                    .insert(name.to_owned(), family.representative);
                if !family.covered {
                    self.blocked.insert(name.to_owned());
                }
            }
        }
        Ok(())
    }
}

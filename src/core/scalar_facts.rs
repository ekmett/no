//! Literal observations at reached, rigid family heads. The actual query
//! or next fill still has to find and check its own proof.
use super::{Candidates, HashMap, HashSet, Id, Kernel, Query, ScalarTest};
use crate::frontend::Term;
use crate::lf::{Node, INT, NAT, TYPE};
use crate::number::Word;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Field {
    Name(Id),
    Number(Word),
    Slot(usize),
    Repeat(usize),
}

#[derive(Default)]
pub(super) struct Demands {
    families: HashMap<(Id, usize), Vec<Vec<Field>>>,
    indexed: HashSet<(Id, Vec<Field>)>,
}

fn field(k: &Kernel, id: Id) -> Option<Field> {
    if matches!(k.node(id), Node::Const) {
        Some(Field::Name(id))
    } else {
        ScalarTest::literal(k, id).map(Field::Number)
    }
}

impl Demands {
    fn observe(
        &mut self,
        k: &mut Kernel,
        slots: &HashMap<Id, usize>,
        head: Id,
        mut args: Vec<Field>,
    ) -> Result<(), String> {
        if !k.inert_constant(head) || k.comparison_head(head) {
            return Ok(());
        }
        let mut ty = k.constant_type(head);
        let mut positions = HashMap::new();
        for (at, field) in args.iter_mut().enumerate() {
            k.tick()?;
            let Node::Pi(_, domain, body, _) = k.node(ty) else {
                return Ok(());
            };
            ty = body;
            if let Field::Name(x) = *field {
                if let Some(&slot) = slots.get(&x) {
                    if !matches!(domain, NAT | INT) || k.constant_type(x) != domain {
                        return Ok(());
                    }
                    *field = match positions.insert(slot, at) {
                        Some(prev) => Field::Repeat(prev),
                        None => Field::Slot(slot),
                    };
                }
            }
        }
        if !positions.is_empty() && ty == TYPE {
            k.charge(args.len() * 2);
            k.check_budget()?;
            if !self.indexed.insert((head, args.clone())) {
                return Ok(());
            }
            self.families
                .entry((head, args.len()))
                .or_default()
                .push(args);
        }
        Ok(())
    }

    pub(super) fn next(
        k: &mut Kernel,
        slots: &HashMap<Id, usize>,
        goal: Id,
    ) -> Result<Self, String> {
        let mut found = Self::default();
        let mut args = Vec::new();
        let head = k.read_spine(goal, &mut args)?;
        if !args.is_empty() && matches!(k.node(head), Node::Const) {
            if let Some(fields) = args
                .into_iter()
                .map(|i| field(k, i))
                .collect::<Option<Vec<_>>>()
            {
                found.observe(k, slots, head, fields)?;
            }
        }
        Ok(found)
    }

    pub(super) fn query(
        &mut self,
        k: &mut Kernel,
        slots: &HashMap<Id, usize>,
        q: &Query,
    ) -> Result<(), String> {
        if !q.setup.is_empty() || !q.typed(k) || q.plans().is_some() {
            return Ok(());
        }
        let ts = q.pattern();
        let Term::Call(name, params) = &ts[q.root] else {
            return Ok(());
        };
        let Ok(head) = k.lookup(name) else {
            return Ok(());
        };
        if params.is_empty() || k.comparison_head(head) || !k.inert_constant(head) {
            return Ok(());
        }
        k.charge(params.len());
        k.check_budget()?;
        let mut fields = Vec::with_capacity(params.len());
        for &i in params {
            fields.push(match &ts[i] {
                Term::Call(name, xs) if xs.is_empty() => {
                    let Ok(id) = k.lookup(name) else {
                        return Ok(());
                    };
                    Field::Name(id)
                }
                Term::Integer(n) | Term::Num(n) => Field::Number(*n),
                _ => return Ok(()),
            });
        }
        self.observe(k, slots, head, fields)
    }

    pub(super) fn collect(
        &self,
        k: &mut Kernel,
        source: Candidates<'_>,
        limits: &mut [(Id, Vec<ScalarTest>)],
    ) -> Result<(), String> {
        if self.families.is_empty() {
            return Ok(());
        }
        let mut seen = HashSet::new();
        let mut points = HashMap::new();
        let mut args = Vec::new();
        let mut values = Vec::new();
        'fact: for &id in source.objects {
            k.tick()?;
            let ty = k.constant_type(id);
            if !matches!(k.node(ty), Node::App(..)) || !source.visible_name(k, id) {
                continue;
            }
            let head = k.read_spine(ty, &mut args)?;
            let Some(goals) = self.families.get(&(head, args.len())) else {
                continue;
            };
            values.clear();
            for &x in &args {
                k.tick()?;
                let Some(v) = field(k, x) else { continue 'fact };
                values.push(v);
            }
            'next: for (row, fields) in goals.iter().enumerate() {
                k.charge(1 + fields.len() * 3);
                k.check_budget()?;
                for (&want, &got) in fields.iter().zip(&values) {
                    match (want, got) {
                        (Field::Slot(_), Field::Number(_)) => (),
                        (Field::Repeat(prev), _) if values[prev] == got => (),
                        _ if want == got => (),
                        _ => continue 'next,
                    }
                }
                // One mark per distinct demand, not per proof of it.
                // Repeated literals keep their original rank.
                for (&want, &got) in fields.iter().zip(&values) {
                    if let (Field::Slot(i), Field::Number(n)) = (want, got) {
                        if seen.insert((head, row, i, n)) {
                            let tests = &mut limits[i].1;
                            let pos = *points.entry((i, n)).or_insert_with(|| {
                                tests.push(ScalarTest::Point(n, 0));
                                tests.len() - 1
                            });
                            if let ScalarTest::Point(_, score) = &mut tests[pos] {
                                *score += 1;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

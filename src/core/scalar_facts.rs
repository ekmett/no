//! Literal observations at reached, rigid family heads. The actual query
//! or next fill still has to find and check its own proof.
use super::{Candidates, HashMap, HashSet, Id, Kernel, Query, ScalarTest};
use crate::frontend::Term;
use crate::lf::{Binder, Node, INT, NAT, TYPE};
use crate::number::Word;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Field {
    Name(Id),
    Number(Word),
    Slot(usize),
    Variable(Id),
    Repeat(usize),
}

#[derive(Default)]
pub(super) struct Demands {
    families: HashMap<(Id, usize), Vec<Vec<Field>>>,
    indexed: HashSet<(Id, Vec<Field>)>,
    provisional: HashSet<Id>,
}

fn field(k: &Kernel, id: Id) -> Option<Field> {
    if matches!(k.node(id), Node::Const) {
        Some(Field::Name(id))
    } else {
        ScalarTest::literal(k, id).map(Field::Number)
    }
}

impl Demands {
    // A body, including a pending scalar definition, can make two
    // different spellings convertible. Leave those comparisons open.
    // Distinct opaque declarations stay distinct in Kernel::equal.
    fn compatible(&self, k: &Kernel, a: Field, b: Field) -> bool {
        let flexible = |x| match x {
            Field::Name(id) => self.provisional.contains(&id) || k.definition(id).is_some(),
            _ => false,
        };
        a == b || flexible(a) || flexible(b)
    }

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
        let mut used = false;
        for (at, field) in args.iter_mut().enumerate() {
            k.tick()?;
            let Node::Pi(_, domain, body, binder) = k.node(ty) else {
                return Ok(());
            };
            ty = body;
            match *field {
                Field::Name(x) => {
                    let Some(&slot) = slots.get(&x) else { continue };
                    if !matches!(domain, NAT | INT) || k.constant_type(x) != domain {
                        return Ok(());
                    }
                    *field = Field::Slot(slot);
                    used = true;
                }
                Field::Variable(_) => {
                    // Only a whole explicit query operand has this
                    // identity. Leave inserted binders and nonrigid
                    // domains to ordinary type-directed resolution.
                    if binder == Binder::Implicit || !k.inert_constant(domain) {
                        return Ok(());
                    }
                }
                _ => continue,
            }
            if let Some((prev, sort)) = positions.insert(*field, (at, domain)) {
                if domain != sort {
                    return Ok(());
                }
                *field = Field::Repeat(prev);
            }
        }
        if used && ty == TYPE {
            if self.provisional.is_empty() {
                k.charge(slots.len());
                k.check_budget()?;
                self.provisional.extend(slots.keys().copied());
            }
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
                Term::Free => Field::Variable(i),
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
                    if let Field::Name(id) = got {
                        if want != got && !source.visible_name(k, id) {
                            continue 'next;
                        }
                    }
                    let fits = match want {
                        Field::Slot(_) => matches!(got, Field::Number(_)),
                        Field::Variable(_) => true,
                        Field::Repeat(prev) => self.compatible(k, values[prev], got),
                        _ => self.compatible(k, want, got),
                    };
                    if !fits {
                        continue 'next;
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

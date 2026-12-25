//! A signature shared by the members of an indexed schedule. The
//! matrix already describes the premises and the conclusion of each
//! rule. Keep the other binders at their original lexical levels.
use super::*;

pub(super) const PLAN_BYTES: usize = 1 << 20;

#[derive(Clone, Copy)]
enum Declaration {
    Sort,
    Constructor,
    Relation(usize),
    Rule,
}

struct Table<'a> {
    names: &'a mut Names,
    text: &'a mut String,
    objects: HashSet<Id>,
    rows: usize,
}

impl Table<'_> {
    // Do not approximate an open sort, arithmetic or a higher-order
    // parameter with a first-order symbol. The base schedule remains
    // available to the independent descent and coverage checks.
    fn supported(&self, k: &mut Kernel, t: Id, left: &mut usize) -> Result<bool, String> {
        if *left == 0 {
            return Ok(false);
        }
        *left -= 1;
        k.tick()?;
        Ok(match k.node(t) {
            Symbol(_) => true,
            Const => self.objects.contains(&t),
            App(f, x) if k.rigid_head(t).is_some() => {
                self.supported(k, f, left)? && self.supported(k, x, left)?
            }
            _ => false,
        })
    }

    fn declaration(&mut self, e: &mut Elab<'_>, id: Id, kind: Declaration) -> Result<bool, String> {
        let inst = e.instance(id)?;
        if inst.slots.len() > 256 {
            return Ok(false);
        }
        let k = &mut e.k;
        let mut vars = levels(&inst);
        let mut fields = inst.slots.as_slice();
        match kind {
            Declaration::Sort => {
                if inst.result != TYPE {
                    return Ok(false);
                }
                row(k, "sort", &[id], &mut vars, self.text, self.names, true)?;
            }
            Declaration::Constructor => {
                // The constructor name occupies one of the 512 tokens
                // accepted by the term reader.
                if !self.supported(k, inst.result, &mut 511)? {
                    return Ok(false);
                }
                row(
                    k,
                    "constructor",
                    &[id, inst.result],
                    &mut vars,
                    self.text,
                    self.names,
                    true,
                )?;
            }
            Declaration::Relation(output) => {
                let result = fields.get(output).ok_or("missing relation output")?;
                if result.grade != Qty::Many || !self.supported(k, result.domain, &mut 512)? {
                    return Ok(false);
                }
                let tag = format!("relation {}", k.spelling(id).ok_or("unnamed relation")?);
                row(
                    k,
                    &tag,
                    &[result.domain],
                    &mut vars,
                    self.text,
                    self.names,
                    true,
                )?;
                fields = &fields[..output];
            }
            Declaration::Rule => {
                writeln!(
                    self.text,
                    "rule {}",
                    k.spelling(id).ok_or("unnamed clause")?
                )
                .unwrap();
            }
        }
        self.rows += 1;
        for (i, slot) in fields.iter().enumerate() {
            if matches!(kind, Declaration::Rule) && slot.binder == Binder::Arrow {
                continue;
            }
            self.rows += 1;
            if self.rows > 4096
                || self.text.len() > PLAN_BYTES
                || !self.supported(k, slot.domain, &mut 512)?
            {
                return Ok(false);
            }
            let hidden = slot.binder == Binder::Implicit;
            let role = if hidden { "implicit" } else { "visible" };
            let tag = format!("bind {i} {} {role}", slot.grade.name());
            row(
                k,
                &tag,
                &[slot.domain],
                &mut vars,
                self.text,
                self.names,
                true,
            )?;
        }
        Ok(self.rows <= 4096 && self.text.len() <= PLAN_BYTES)
    }
}

pub(super) fn write(
    e: &mut Elab<'_>,
    all: &BTreeSet<Id>,
    heads: &HashMap<Id, Vec<Id>>,
    outputs: &BTreeMap<Id, usize>,
    names: &mut Names,
    text: &mut String,
) -> Result<bool, String> {
    let mut objects = HashSet::new();
    for &sort in all {
        if !outputs.contains_key(&sort) {
            objects.insert(sort);
            objects.extend(heads[&sort].iter().copied());
        }
    }
    text.push_str("signature\n");
    let mut table = Table {
        names,
        text,
        objects,
        rows: 0,
    };
    // Iterate in declaration order. A sort shared by several axes or
    // members is emitted exactly once, even when unused by the proof.
    for &family in all {
        let (header, members) = match outputs.get(&family) {
            Some(&last) => (Declaration::Relation(last), Declaration::Rule),
            None => (Declaration::Sort, Declaration::Constructor),
        };
        if !table.declaration(e, family, header)? {
            return Ok(false);
        }
        for &id in &heads[&family] {
            if !table.declaration(e, id, members)? {
                return Ok(false);
            }
        }
    }
    table.text.push_str("end-signature\n");
    Ok(true)
}

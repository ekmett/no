//! Regular LF contexts. A world is a set of permitted repeated
//! telescope blocks. Check the context extensions of direct clauses.
use super::{Binder, Id, Kernel, Local, Node::*, Qty, NAT, TYPE};

#[derive(Clone)]
pub(super) struct Block {
    pub(super) name: String,
    telescope: Id,
    parameters: usize,
    length: usize,
}
#[derive(Clone)]
pub(super) struct World {
    family: Id,
    // A set stored in declaration order, independent of %worlds order.
    blocks: Vec<usize>,
}

impl Kernel {
    pub(crate) fn block(
        &mut self,
        name: String,
        telescope: Id,
        parameters: usize,
        length: usize,
    ) -> Result<(), String> {
        if self.declared(&name) {
            return Err(format!("duplicate LF name {}", name));
        }
        if length == 0 {
            return Err("a block needs at least one hypothesis".into());
        }
        self.check_closed(telescope, TYPE, false)?;
        self.blocks.push(Block {
            name,
            telescope,
            parameters,
            length,
        });
        Ok(())
    }

    // Instantiation is checked in the prefix preceding the block. In
    // particular, a 'some' parameter cannot refer to a fresh field.
    pub fn check_parameter(&mut self, t: Id, ty: Id, locals: &[Id]) -> Result<(), String> {
        if !self.context.is_empty() {
            return Err("unexpected local block context".into());
        }
        self.context.extend(locals.iter().map(|&ty| Local {
            ty,
            grade: Qty::Zero,
            name: None,
        }));
        let result = self.check_closed(t, ty, false);
        self.context.clear();
        result
    }

    fn allowed(
        &mut self,
        prefix: &[Id],
        fields: &[(Qty, Id)],
        blocks: &[usize],
    ) -> Result<bool, String> {
        let mut reached = vec![false; fields.len() + 1];
        reached[0] = true;
        let mut locals = prefix.to_vec();
        for start in 0..fields.len() {
            if reached[start] {
                for &id in blocks {
                    self.tick()?;
                    let schema = self.blocks[id].clone();
                    let end = start + schema.length;
                    if end > fields.len() || reached[end] {
                        continue;
                    }
                    let mark = self.mark();
                    let mut expected = NAT;
                    for &(q, dom) in fields[start..end].iter().rev() {
                        expected = self.push(Pi(q, dom, expected, Binder::Arrow));
                    }
                    let result = crate::elab::match_block(
                        self,
                        schema.telescope,
                        schema.parameters,
                        expected,
                        &locals,
                    );
                    self.discard_failed(mark);
                    if self.fuel == 0 {
                        return Err("LF step budget exhausted".into());
                    }
                    reached[end] = result.is_ok();
                }
            }
            locals.push(fields[start].1);
        }
        Ok(reached[fields.len()])
    }

    pub(super) fn check_worlds(&mut self, name: &str, mut ty: Id) -> Result<(), String> {
        if self.worlds.is_empty() {
            return Ok(());
        }
        let mut domains = Vec::new();
        while let Pi(_, a, b, vis) = self.node(ty) {
            domains.push((a, vis));
            ty = b;
        }
        let Some(head) = self.rigid_head(ty) else {
            return Ok(());
        };
        let Some(world) = self.worlds.iter().find(|w| w.family == head).cloned() else {
            return Ok(());
        };
        let mut locals = Vec::new();
        let mut premise = 0;
        for (a, vis) in domains {
            if vis == Binder::Arrow {
                premise += 1;
                let mut body = a;
                let mut fields = Vec::new();
                while let Pi(q, t, b, _) = self.node(body) {
                    fields.push((q, t));
                    body = b;
                }
                let target = self
                    .rigid_head(body)
                    .and_then(|p| self.worlds.iter().find(|w| w.family == p))
                    .cloned()
                    .ok_or_else(|| {
                        format!(
                            "world error in {}: premise {} needs a declared world",
                            name, premise
                        )
                    })?;
                if world
                    .blocks
                    .iter()
                    .any(|i| target.blocks.binary_search(i).is_err())
                {
                    return Err(format!(
                        "world error in {}: premise {} excludes a caller block",
                        name, premise
                    ));
                }
                if !self.allowed(&locals, &fields, &target.blocks)? {
                    return Err(format!(
                        "world error in {}: premise {} has an inadmissible context extension",
                        name, premise
                    ));
                }
            }
            locals.push(a);
        }
        Ok(())
    }

    pub(crate) fn worlds(
        &mut self,
        names: &[String],
        families: &[(String, usize)],
    ) -> Result<(), String> {
        let mut blocks = Vec::new();
        for name in names {
            let i = self
                .blocks
                .iter()
                .position(|b| &b.name == name)
                .ok_or_else(|| format!("unknown context block {}", name))?;
            blocks.push(i);
        }
        blocks.sort_unstable();
        if blocks.windows(2).any(|ids| ids[0] == ids[1]) {
            return Err("duplicate context block".into());
        }
        if families.is_empty() {
            return Err("expected at least one family in %worlds".into());
        }
        let mut next = Vec::new();
        for (name, arity) in families {
            let family = self.lookup(name)?;
            if self.worlds.iter().chain(&next).any(|w| w.family == family) {
                return Err(format!("duplicate world for {}", name));
            }
            let mut count = 0;
            let mut ty = self.constant_type(family);
            while let Pi(_, _, b, vis) = self.node(ty) {
                count += usize::from(vis != Binder::Implicit);
                ty = b;
            }
            if ty != TYPE || self.decls[&family].1.is_some() {
                return Err("world requires a declared LF family".into());
            }
            if count != *arity {
                return Err(format!("wrong world pattern arity for {}", name));
            }
            next.push(World {
                family,
                blocks: blocks.clone(),
            });
        }
        let previous = self.worlds.len();
        self.worlds.extend(next);
        let mut prior: Vec<_> = self
            .globals
            .iter()
            .map(|(n, &id)| (id, n.clone()))
            .collect();
        prior.sort_by_key(|(id, _)| *id);
        for (id, name) in prior {
            if let Err(error) = self.check_worlds(&name, self.constant_type(id)) {
                self.worlds.truncate(previous);
                return Err(error);
            }
        }
        Ok(())
    }
}

impl Kernel {
    // Nonempty schedules share one world across the relation and its
    // axes. World declarations are duplicate-free sets of block IDs.
    pub(crate) fn schedule_blocks(
        &self,
        family: Id,
        axes: &[Id],
    ) -> Result<Vec<(String, usize, Id)>, String> {
        let blocks = |id| {
            self.worlds
                .iter()
                .find(|w| w.family == id)
                .map(|w| w.blocks.as_slice())
        };
        let caller = blocks(family).ok_or("schedule requires a declared world")?;
        if !caller.is_empty() && axes.iter().any(|&id| blocks(id) != Some(caller)) {
            return Err("schedule axes must share the caller's context blocks".into());
        }
        Ok(caller
            .iter()
            .map(|&i| {
                let b = &self.blocks[i];
                (b.name.clone(), b.parameters, b.telescope)
            })
            .collect())
    }

    pub fn empty_world(&self, family: Id) -> bool {
        self.worlds
            .iter()
            .any(|w| w.family == family && w.blocks.is_empty())
    }
}

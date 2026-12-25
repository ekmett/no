//! Freeze direct constructor families and their incoming dependencies.
//! Edges point from the result of a product to the head of an argument.
//! An argument that is itself a product contributes its own edges.
use super::{Id, Kernel, Node::*, TYPE};
use std::collections::{HashMap, HashSet};

type Edges = Vec<(Id, Id)>;

impl Kernel {
    fn dependencies(&mut self, mut ty: Id, edges: &mut Edges) -> Result<Option<Id>, String> {
        let mut inputs = Vec::new();
        loop {
            ty = self.whnf(ty)?;
            let Pi(_, a, b, _) = self.node(ty) else { break };
            if let Some(head) = self.dependencies(a, edges)? {
                inputs.push(head);
            }
            ty = b;
        }
        let head = self.rigid_head(ty);
        if let Some(h) = head {
            edges.extend(inputs.into_iter().map(|a| (h, a)));
        }
        Ok(head)
    }

    pub(crate) fn freeze(&mut self, names: &[String]) -> Result<(), String> {
        if names.is_empty() {
            return Err("expected a family after %freeze".into());
        }
        let mut ids = Vec::new();
        for name in names {
            let id = self.lookup(name)?;
            let mut ty = self.constant_type(id);
            while let Pi(_, _, cod, _) = self.node(ty) {
                ty = cod;
            }
            if ty != TYPE || self.decls[&id].1.is_some() {
                return Err(format!(
                    "cannot freeze {}: expected a declared LF family",
                    name
                ));
            }
            if ids.contains(&id) || self.frozen.iter().any(|(f, _)| *f == id) {
                return Err(format!("family {} is already frozen", name));
            }
            ids.push(id);
        }

        let mut graph: HashMap<Id, Vec<Id>> = HashMap::new();
        let mut decls: Vec<_> = self
            .decls
            .iter()
            .filter_map(|(&id, &(t, v))| v.is_none().then_some((id, t)))
            .collect();
        decls.sort_unstable();
        let mut edges = Vec::new();
        for (_, ty) in decls {
            self.dependencies(ty, &mut edges)?;
        }
        for (a, b) in edges {
            graph.entry(a).or_default().push(b);
        }
        for family in ids {
            let mut seen = HashSet::new();
            let mut todo = vec![family];
            while let Some(a) = todo.pop() {
                self.tick()?;
                if seen.insert(a) {
                    if let Some(deps) = graph.get(&a) {
                        todo.extend(deps);
                    }
                }
            }
            self.frozen.push((family, seen));
        }
        Ok(())
    }

    pub(super) fn check_frozen(&mut self, name: &str, ty: Id) -> Result<(), String> {
        if self.frozen.is_empty() {
            return Ok(());
        }
        let mut edges = Vec::new();
        let target = self.dependencies(ty, &mut edges)?;
        for (family, deps) in &self.frozen {
            if Some(*family) == target {
                return Err(format!(
                    "{} extends frozen family {}",
                    name,
                    self.render(*family, 1)
                ));
            }
            for &(head, arg) in &edges {
                if deps.contains(&head) && !deps.contains(&arg) {
                    return Err(format!(
                        "{} makes frozen family {} depend on {}",
                        name,
                        self.render(*family, 1),
                        self.render(arg, 1)
                    ));
                }
            }
        }
        Ok(())
    }
}

impl Kernel {
    pub fn frozen_heads(&mut self, family: Id) -> Result<Vec<Id>, String> {
        if family == self.lt || family == self.ne {
            return Err("coverage cannot enumerate built-in arithmetic evidence".into());
        }
        if !self.frozen.iter().any(|(id, _)| *id == family) {
            return Err(format!(
                "coverage requires frozen family {}",
                self.render(family, 2)
            ));
        }
        let mut ids: Vec<_> = self
            .decls
            .iter()
            .filter_map(|(&id, &(_, v))| v.is_none().then_some(id))
            .collect();
        ids.sort_unstable();
        let mut result = Vec::new();
        for id in ids {
            let mut t = self.constant_type(id);
            loop {
                t = self.whnf(t)?;
                if let Pi(_, _, body, _) = self.node(t) {
                    t = body;
                } else {
                    break;
                }
            }
            if self.rigid_head(t) == Some(family) {
                result.push(id);
            } else if t != TYPE && self.rigid_head(t).is_none() {
                return Err(format!(
                    "coverage requires a rigid result for {}",
                    self.render(id, 2)
                ));
            }
        }
        Ok(result)
    }
}

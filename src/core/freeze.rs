//! Freeze direct constructor families and their incoming dependencies.
//! Edges point from the result of a product to the head of an argument.
//! An argument that is itself a product contributes its own edges.
use super::{Id, Kernel, Node::*, TYPE};
use std::collections::{BTreeSet, HashMap, HashSet};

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
            if ty != TYPE || self.decl(id).body.is_some() {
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
        let mut edges = Vec::new();
        for i in 0..self.decls.len() {
            let d = &self.decls[i];
            if d.body.is_none() {
                self.dependencies(d.ty, &mut edges)?;
            }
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
    // Freezing a result preserves its dependency set, but does not freeze
    // the constructors of those dependencies. Ground replay needs both.
    pub(crate) fn frozen_closure(&self, roots: &BTreeSet<Id>) -> Option<BTreeSet<Id>> {
        let frozen: HashSet<Id> = self.frozen.iter().map(|(f, _)| *f).collect();
        if !roots.iter().all(|id| frozen.contains(id)) {
            return None;
        }
        let mut all = roots.clone();
        for (owner, deps) in &self.frozen {
            if roots.contains(owner) {
                if !deps.is_subset(&frozen) {
                    return None;
                }
                all.extend(deps.iter().copied());
                if all.len() > 4096 {
                    return None;
                }
            }
        }
        Some(all)
    }

    fn require_frozen(&self, family: Id) -> Result<(), String> {
        // A frozen list of declarations omits the primitive decide rule.
        if self.comparison_head(family) {
            return Err("coverage cannot enumerate built-in arithmetic evidence".into());
        }
        if !self.frozen.iter().any(|(id, _)| *id == family) {
            return Err(format!(
                "coverage requires frozen family {}",
                self.render(family, 2)
            ));
        }
        Ok(())
    }

    pub fn frozen_heads(&mut self, family: Id) -> Result<Vec<Id>, String> {
        self.require_frozen(family)?;
        self.collect_heads(|id, head| (head == family).then_some(id))
    }

    // A mutually recursive group shares a single declaration-order scan.
    // Keep the owner to check the original, unnormalized clause head.
    pub(crate) fn frozen_members(
        &mut self,
        families: &BTreeSet<Id>,
    ) -> Result<Vec<(Id, Id)>, String> {
        for &family in families {
            self.require_frozen(family)?;
        }
        self.collect_heads(|id, head| families.contains(&head).then_some((id, head)))
    }

    fn collect_heads<T>(&mut self, select: impl Fn(Id, Id) -> Option<T>) -> Result<Vec<T>, String> {
        let mut result = Vec::new();
        for i in 0..self.decls.len() {
            let d = &self.decls[i];
            if d.body.is_some() {
                continue;
            }
            let id = d.id;
            let mut t = d.ty;
            loop {
                t = self.whnf(t)?;
                if let Pi(_, _, body, _) = self.node(t) {
                    t = body;
                } else {
                    break;
                }
            }
            if let Some(head) = self.rigid_head(t) {
                if let Some(entry) = select(id, head) {
                    result.push(entry);
                }
            } else if t != TYPE {
                return Err(format!(
                    "coverage requires a rigid result for {}",
                    self.render(id, 2)
                ));
            }
        }
        Ok(result)
    }
}

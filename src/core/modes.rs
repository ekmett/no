//! Static data flow for the short LF mode declaration. This analysis
//! checks direct clauses. It neither reorders proof search nor asserts
//! that every input is covered or that recursive calls terminate.
use super::{Binder, Id, Kernel, Node::*, TYPE};
use std::collections::{BTreeMap, HashSet};

// Each directive installs one closed group. Declaration identities give
// a stable order and each member selects its own full argument position.
pub(crate) type Order = BTreeMap<Id, usize>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    Input,
    Output,
    Any,
}

use Direction::*;

#[derive(Clone)]
pub(super) struct Mode {
    family: Id,
    args: Vec<Direction>,
    explicit: Vec<usize>,
}

impl Kernel {
    fn mode_spine(&self, mut t: Id) -> (Id, Vec<Id>) {
        let mut args = Vec::new();
        while let App(f, x) = self.node(t) {
            args.push(x);
            t = f;
        }
        args.reverse();
        (t, args)
    }

    // For a required input collect all variables. For an observed value
    // recover variables only through heads with a justified inverse.
    // In particular, knowing F X need not determine either F or X.
    fn mode_vars(&self, t: Id, depth: usize, recover: bool, vars: &mut HashSet<usize>) {
        if self.fixed_under(t, 0) {
            return;
        }
        let mut visit = |a| self.mode_vars(a, depth, recover, vars);
        match self.node(t) {
            Var(i) => {
                vars.insert(depth - 1 - i);
            }
            App(f, x) if !recover || self.rigid_head(t).is_some() => {
                visit(f);
                visit(x);
            }
            Not(x) => visit(x),
            With(x, y) | Pair(x, y) | Counter(x, y) => {
                visit(x);
                visit(y);
            }
            Pi(_, a, b, _) => {
                visit(a);
                let mut body = HashSet::new();
                self.mode_vars(b, depth + 1, recover, &mut body);
                body.remove(&depth);
                vars.extend(body);
            }
            Lam(_, b) => {
                let mut body = HashSet::new();
                self.mode_vars(b, depth + 1, recover, &mut body);
                body.remove(&depth);
                vars.extend(body);
            }
            Inj(_, x) => visit(x),
            Proj(_, x) if !recover => visit(x),
            Cut(x, y) | Unpack(x, y) if !recover => {
                visit(x);
                visit(y);
            }
            Cases(x, y, z) if !recover => {
                visit(x);
                visit(y);
                visit(z);
            }
            _ => (),
        }
    }

    fn clause_mode(
        &self,
        name: &str,
        mut ty: Id,
        mode: &Mode,
        order: Option<&Order>,
    ) -> Result<(), String> {
        let mut premises = Vec::new();
        let mut depth = 0;
        while let Pi(_, a, b, vis) = self.node(ty) {
            if vis == Binder::Arrow {
                premises.push((depth, a));
            }
            depth += 1;
            ty = b;
        }
        let (family, head) = self.mode_spine(ty);
        if family != mode.family {
            return Ok(());
        }
        if head.len() != mode.args.len() {
            return Err(format!("mode arity mismatch in {}", name));
        }
        let mut known = HashSet::new();
        let require = |x, d, known: &HashSet<usize>, part: &str| -> Result<(), String> {
            let mut needed = HashSet::new();
            self.mode_vars(x, d, false, &mut needed);
            if let Some(level) = needed.difference(known).min() {
                return Err(format!(
                    "mode error in {}: {} needs undetermined parameter {}",
                    name,
                    part,
                    level + 1
                ));
            }
            Ok(())
        };
        for (&x, &dir) in head.iter().zip(&mode.args) {
            if dir == Input {
                self.mode_vars(x, depth, true, &mut known);
            }
        }
        for (&x, &dir) in head.iter().zip(&mode.args) {
            if dir == Input {
                require(x, depth, &known, "input pattern")?;
            }
        }
        for (i, (d, goal)) in premises.into_iter().enumerate() {
            let (p, args) = self.mode_spine(goal);
            let call = if p == family {
                mode
            } else {
                self.modes.iter().find(|m| m.family == p).ok_or_else(|| {
                    format!(
                        "mode error in {}: premise {} needs a mode for {}",
                        name,
                        i + 1,
                        self.render(p, 3)
                    )
                })?
            };
            if call.args.len() != args.len() {
                return Err(format!("mode arity mismatch in {}", name));
            }
            if let Some(group) = order {
                let parent = group[&family];
                let child = *group.get(&p).ok_or_else(|| {
                    format!(
                        "termination in {name}: premise {} calls {} outside the declared group",
                        i + 1,
                        self.render(p, 3)
                    )
                })?;
                // The two spines live at different binder depths. Compare
                // levels. Only a variable reached strictly beneath a free
                // constructor is accepted as the decreasing argument.
                let smaller = match self.node(args[child]) {
                    Var(j) => self.beneath(head[parent], depth, d - 1 - j),
                    _ => false,
                };
                if !smaller {
                    return Err(format!(
                        "termination error in {}: premise {} does not decrease",
                        name,
                        i + 1
                    ));
                }
            }
            // Outputs of this call cannot justify inputs of the same call.
            for (&x, &dir) in args.iter().zip(&call.args) {
                if dir == Input {
                    require(x, d, &known, &format!("premise {} input", i + 1))?;
                }
            }
            for (&x, &dir) in args.iter().zip(&call.args) {
                if dir == Output {
                    self.mode_vars(x, d, true, &mut known);
                }
            }
        }
        for (&x, &dir) in head.iter().zip(&mode.args) {
            if dir == Output {
                require(x, depth, &known, "output")?;
            }
        }
        Ok(())
    }

    fn clause_family(&self, mut t: Id) -> Id {
        while let Pi(_, _, body, _) = self.node(t) {
            t = body;
        }
        while let App(f, _) = self.node(t) {
            t = f;
        }
        t
    }

    pub(super) fn check_modes(&self, name: &str, ty: Id) -> Result<(), String> {
        let family = self.clause_family(ty);
        if let Some(mode) = self.modes.iter().find(|m| m.family == family) {
            self.clause_mode(name, ty, mode, self.descent_group(family))?
        }
        Ok(())
    }

    pub(crate) fn mode(&mut self, name: &str, explicit: &[Direction]) -> Result<(), String> {
        let family = self.lookup(name)?;
        if self.modes.iter().any(|m| m.family == family) {
            return Err(format!("duplicate mode for {}", name));
        }
        if self.decl(family).body.is_some() {
            return Err("mode requires a declared LF family".into());
        }
        let mut ty = self.constant_type(family);
        let mut args = Vec::new();
        let mut next = explicit.iter();
        let mut inputs = HashSet::new();
        let mut outputs = HashSet::new();
        while let Pi(_, dom, body, vis) = self.node(ty) {
            let dir = if vis == Binder::Implicit {
                None
            } else {
                Some(*next.next().ok_or("too few mode arguments")?)
            };
            match dir {
                Some(Input) => self.mode_vars(dom, args.len(), true, &mut inputs),
                Some(Output) => self.mode_vars(dom, args.len(), true, &mut outputs),
                _ => (),
            }
            args.push(dir);
            ty = body;
        }
        if next.next().is_some() {
            return Err("too many mode arguments".into());
        }
        if ty != TYPE {
            return Err("mode requires a declared LF family".into());
        }
        let positions = args
            .iter()
            .enumerate()
            .filter_map(|(i, dir)| dir.is_some().then_some(i))
            .collect();
        let mut directions = Vec::new();
        for (i, dir) in args.into_iter().enumerate() {
            directions.push(match dir {
                Some(q) => q,
                None if inputs.contains(&i) => Input,
                None if outputs.contains(&i) => Output,
                None => {
                    return Err(format!(
                        "cannot infer mode for implicit parameter {}",
                        i + 1
                    ))
                }
            });
        }
        let mode = Mode {
            family,
            args: directions,
            explicit: positions,
        };
        for decl in &self.decls {
            self.clause_mode(&decl.name, decl.ty, &mode, None)?;
        }
        self.modes.push(mode);
        Ok(())
    }
}

impl Kernel {
    fn beneath(&self, t: Id, depth: usize, level: usize) -> bool {
        let (head, args) = self.mode_spine(t);
        self.rigid_head(head).is_some()
            && args.into_iter().any(|x| match self.node(x) {
                Var(i) => depth - 1 - i == level,
                App(..) => self.beneath(x, depth, level),
                _ => false,
            })
    }

    pub(crate) fn order(&mut self, patterns: &[(String, usize, usize)]) -> Result<(), String> {
        if patterns.is_empty() {
            return Err("expected a termination pattern".into());
        }
        let mut group = Order::new();
        for (name, arity, position) in patterns {
            let family = self.lookup(name)?;
            let mode = self
                .modes
                .iter()
                .find(|m| m.family == family)
                .ok_or_else(|| format!("termination requires a mode for {name}"))?;
            if self.descent_group(family).is_some() || group.contains_key(&family) {
                return Err(format!("duplicate termination order for {name}"));
            }
            if mode.explicit.len() != *arity || *position >= *arity {
                return Err("wrong termination pattern arity".into());
            }
            let pos = mode.explicit[*position];
            if mode.args[pos] != Input {
                return Err("termination argument must be an input".into());
            }
            group.insert(family, pos);
        }
        // Validate the entire group before committing anything. The
        // signature's existing mark/rewind boundary is per directive.
        for decl in &self.decls {
            let family = self.clause_family(decl.ty);
            if group.contains_key(&family) {
                let mode = self.modes.iter().find(|m| m.family == family).unwrap();
                self.clause_mode(&decl.name, decl.ty, mode, Some(&group))?;
            }
        }
        self.orders.push(group);
        Ok(())
    }
}

impl Kernel {
    pub(crate) fn descent_group(&self, family: Id) -> Option<&Order> {
        self.orders.iter().find(|g| g.contains_key(&family))
    }

    pub(crate) fn descent_input(&self, family: Id) -> Option<usize> {
        self.descent_group(family)?.get(&family).copied()
    }

    // Return all known positions, plus the explicit inputs to split.
    // Hidden indices are recovered from the latter, not split afresh.
    pub fn coverage_inputs(
        &self,
        family: Id,
        args: Option<&[Direction]>,
    ) -> Result<(Vec<usize>, Vec<usize>), String> {
        let mode = self
            .modes
            .iter()
            .find(|m| m.family == family)
            .ok_or("coverage requires a declared mode")?;
        if args.is_some_and(|dirs| {
            !mode
                .explicit
                .iter()
                .map(|&i| mode.args[i])
                .eq(dirs.iter().copied())
        }) {
            return Err("coverage pattern differs from declared mode".into());
        }
        let inputs = mode
            .args
            .iter()
            .enumerate()
            .filter_map(|(i, &m)| (m == Input).then_some(i))
            .collect();
        let split = mode
            .explicit
            .iter()
            .copied()
            .filter(|&i| mode.args[i] == Input)
            .collect();
        Ok((inputs, split))
    }
}

impl Kernel {
    pub fn final_output(&self, family: Id) -> Result<usize, String> {
        let mode = self
            .modes
            .iter()
            .find(|m| m.family == family)
            .ok_or("missing mode")?;
        let Some((Output, prefix)) = mode.args.split_last() else {
            return Err("output coverage requires one final output".into());
        };
        if !prefix.iter().all(|q| *q == Input) || mode.explicit.last() != Some(&prefix.len()) {
            return Err("output coverage requires inputs followed by one explicit output".into());
        }
        Ok(prefix.len())
    }
}

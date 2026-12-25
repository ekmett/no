//! Empty-world input coverage for one layer of free constructors.
//! Split only explicit inputs. Their result types constrain the hidden
//! indices jointly. An inconsistent branch needs a rigid clash; a timeout,
//! failed refinement or stuck computation cannot discharge an obligation.
use super::*;
use crate::lf::modes::Direction;

// Constructor arguments are represented by distinct first-order symbols.
// Their types can be higher-order, but the indices compared here must be
// first-order patterns. The test is intentionally conservative.
fn pattern(k: &mut Kernel, t: Id) -> Result<(), String> {
    k.tick()?;
    match k.node(t) {
        Symbol(_) | Num(_) => Ok(()),
        Const if k.rigid_head(t).is_some() => Ok(()),
        // Pattern elaboration may eta-expand a family parameter.
        // Accept only λx. F x for one fresh symbol F, never a general body.
        Lam(_, body) if matches!(k.node(body),App(f,x) if matches!(k.node(f), Symbol(_)) && matches!(k.node(x),Var(0))) => {
            Ok(())
        }
        App(f, x) if k.rigid_head(t).is_some() => {
            pattern(k, f)?;
            pattern(k, x)
        }
        _ => Err(format!("unsupported coverage pattern {}", k.render(t, 4))),
    }
}

// Instantiate the binders with fresh variables, collecting both the
// domains and the resulting constructor application.
struct Instance {
    slots: Vec<(Id, Id)>,
    value: Id,
    result: Id,
}

impl Elab<'_> {
    fn instance(&mut self, head: Id) -> Result<Instance, String> {
        let mut result = self.k.constant_type(head);
        let mut value = head;
        let mut slots = Vec::new();
        loop {
            result = self.k.whnf(result)?;
            let Pi(_, dom, body, _) = self.k.node(result) else {
                break;
            };
            let hole = self.fresh(head, slots.len() + 1);
            slots.push((dom, hole));
            value = self.k.push(App(value, hole));
            result = self.k.subst(body, hole)?;
        }
        Ok(Instance {
            slots,
            value,
            result,
        })
    }

    fn refine_case(
        &mut self,
        family: Id,
        inputs: &[usize],
        split: &[usize],
        heads: &[Id],
    ) -> Result<Option<Vec<Id>>, String> {
        let goal = self.instance(family)?;
        let mut equations = Vec::new();
        for (&i, &head) in split.iter().zip(heads) {
            let constructor = self.instance(head)?;
            let (domain, input) = goal.slots[i];
            equations.push((domain, constructor.result));
            equations.push((input, constructor.value));
        }
        for &(x, y) in &equations {
            pattern(self.k, x)?;
            pattern(self.k, y)?;
            self.constrain(x, y, 0)?;
        }
        for (x, y) in equations {
            let a = self.copy(x, 0, 0, None, false)?;
            let b = self.copy(y, 0, 0, None, false)?;
            if !self.compatible(a, b, 0)? {
                return Ok(None);
            }
            if !self.k.equal(a, b)? {
                return Err("stuck coverage refinement".into());
            }
        }
        let fields = inputs
            .iter()
            .map(|&i| self.copy(goal.slots[i].1, 0, 0, None, false))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Some(fields))
    }

    // Only clause variables are flexible here. In particular, do not
    // instantiate variables of the case to make a specialized clause fit.
    fn matches_inputs(&mut self, rule: Id, inputs: &[usize], case: &[Id]) -> Result<bool, String> {
        let mut result = self.instance(rule)?.result;
        let mut args = Vec::new();
        while let App(f, x) = self.k.node(result) {
            args.push(x);
            result = f;
        }
        args.reverse();
        for (&index, &field) in inputs.iter().zip(case) {
            let arg = *args.get(index).ok_or("missing coverage index")?;
            pattern(self.k, arg)?;
            self.constrain(arg, field, 0)?;
        }
        for (&index, &field) in inputs.iter().zip(case) {
            let actual = self.copy(args[index], 0, 0, None, false)?;
            if !self.k.equal(actual, field)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

pub fn covers(k: &mut Kernel, name: &str, dirs: &[Direction]) -> Result<String, String> {
    let family = k.lookup(name)?;
    let (inputs, split) = k.coverage_inputs(family, dirs)?;
    if !k.empty_world(family) {
        return Err("coverage requires a declared empty world".into());
    }
    let rules = k.frozen_heads(family)?;
    let mut axes = Vec::new();
    let mut ty = k.constant_type(family);
    let mut j = 0;
    while let Pi(_, domain, body, _) = k.node(ty) {
        if split.contains(&j) {
            let input = k
                .rigid_head(domain)
                .ok_or("coverage needs a direct input family")?;
            if input == NAT {
                return Err("cannot split the unbounded nat family".into());
            }
            let choices = k.frozen_heads(input)?;
            if choices.is_empty() {
                return Err("coverage needs inhabited constructor signatures".into());
            }
            axes.push(choices);
        }
        j += 1;
        ty = body;
    }
    let mut cursor = vec![0; axes.len()];
    let written = HashSet::new();
    let mut matched = 0;
    let mut clashes = 0;
    loop {
        k.tick()?;
        let mark = k.mark();
        let heads: Vec<_> = axes.iter().zip(&cursor).map(|(axis, &i)| axis[i]).collect();
        let case =
            Elab::new(k, &written, &[], None).refine_case(family, &inputs, &split, &heads)?;
        if let Some(fields) = case {
            let mut covered = false;
            for &rule in &rules {
                let attempt = k.mark();
                covered =
                    Elab::new(k, &written, &[], None).matches_inputs(rule, &inputs, &fields)?;
                k.discard_failed(attempt);
                if covered {
                    break;
                }
            }
            if !covered {
                let missing = heads
                    .iter()
                    .map(|&h| k.render(h, 1))
                    .collect::<Vec<_>>()
                    .join(" ");
                return Err(format!("uncovered input of {}: {}", name, missing));
            }
            matched += 1;
        } else {
            clashes += 1;
        }
        k.discard_failed(mark);
        let mut i = 0;
        while i < axes.len() {
            cursor[i] += 1;
            if cursor[i] < axes[i].len() {
                break;
            }
            cursor[i] = 0;
            i += 1;
        }
        if i == axes.len() {
            break;
        }
    }
    Ok(format!(
        "%covers {} ({} covered, {} incompatible)",
        name, matched, clashes
    ))
}

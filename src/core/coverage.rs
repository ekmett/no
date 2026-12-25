//! Empty-world input coverage for one layer of free constructors.
//! Split only explicit inputs. Their result types constrain the hidden
//! indices jointly. An inconsistent branch needs a rigid clash; a timeout,
//! failed refinement or stuck computation cannot discharge an obligation.
#[path = "rule_tree.rs"]
mod rule_tree;
#[path = "schedule.rs"]
mod schedule;
use super::*;
use crate::lf::modes::Direction;
pub use rule_tree::export as export_rule_tree;
pub use schedule::export as schedule;

// Constructor arguments are represented by distinct first-order symbols.
// Their types can be higher-order, but the indices compared here must be
// first-order patterns. The test is intentionally conservative.
fn pattern(k: &mut Kernel, t: Id) -> Result<(), String> {
    expression(k, t, true)
}

// A premise argument may *apply* an already known higher-order parameter.
// Such applications cannot be inverted when learning new parameters.
fn expression(k: &mut Kernel, t: Id, invert: bool) -> Result<(), String> {
    k.tick()?;
    match k.node(t) {
        Symbol(_) | Num(_) => Ok(()),
        Const if k.rigid_head(t).is_some() => Ok(()),
        // Pattern elaboration may eta-expand a family parameter.
        // Accept only λx. F x for one fresh symbol F, never a general body.
        Lam(_, body) if matches!(k.node(body),App(f,x) if matches!(k.node(f), Symbol(_)) && matches!(k.node(x),Var(0))) => {
            Ok(())
        }
        App(f, x) if !invert || k.rigid_head(t).is_some() => {
            expression(k, f, invert)?;
            expression(k, x, invert)
        }
        _ => Err(format!("unsupported coverage pattern {}", k.render(t, 4))),
    }
}

// Instantiate the binders with fresh variables, collecting both the
// domains and the resulting constructor application.
struct Slot {
    domain: Id,
    variable: Id,
    grade: Qty,
    binder: Binder,
}

struct Instance {
    slots: Vec<Slot>,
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
            let Pi(grade, domain, body, binder) = self.k.node(result) else {
                break;
            };
            let hole = self.fresh(head, slots.len() + 1);
            // Classify the exposed family in every projection, including
            // recursive fields and calls hidden behind a transparent alias.
            slots.push(Slot {
                domain: self.k.whnf(domain)?,
                variable: hole,
                grade,
                binder,
            });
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
            let Slot {
                domain,
                variable: input,
                ..
            } = goal.slots[i];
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
            .map(|&i| self.copy(goal.slots[i].variable, 0, 0, None, false))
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

struct Matrix {
    family: Id,
    inputs: Vec<usize>,
    split: Vec<usize>,
    axes: Vec<Vec<Id>>,
    rules: Vec<Id>,
}

// Identify the participating families before enumerating constructors.
// A schedule can resolve several of these selections from a single scan.
struct Selection {
    family: Id,
    inputs: Vec<usize>,
    split: Vec<usize>,
    axes: Vec<Id>,
}

fn check_axis(k: &Kernel, family: Id) -> Result<(), String> {
    if matches!(family, NAT | INT) {
        return Err(format!(
            "cannot split the unbounded {} family",
            k.render(family, 1)
        ));
    }
    Ok(())
}

impl Selection {
    fn new(k: &mut Kernel, family: Id, dirs: Option<&[Direction]>) -> Result<Self, String> {
        let (inputs, split) = k.coverage_inputs(family, dirs)?;
        let mut axes = Vec::new();
        let mut ty = k.constant_type(family);
        let mut j = 0;
        while let Pi(_, domain, body, _) = k.node(ty) {
            if split.contains(&j) {
                let domain = k.whnf(domain)?;
                let input = k
                    .rigid_head(domain)
                    .ok_or("coverage needs a direct input family")?;
                check_axis(k, input)?;
                axes.push(input);
            }
            j += 1;
            ty = body;
        }
        Ok(Self {
            family,
            inputs,
            split,
            axes,
        })
    }

    fn resolve(
        self,
        mut heads: impl FnMut(Id) -> Result<Vec<Id>, String>,
    ) -> Result<Matrix, String> {
        let rules = heads(self.family)?;
        let mut axes = Vec::new();
        for id in self.axes {
            let choices = heads(id)?;
            if choices.is_empty() {
                return Err("coverage needs inhabited constructor signatures".into());
            }
            axes.push(choices);
        }
        Ok(Matrix {
            family: self.family,
            inputs: self.inputs,
            split: self.split,
            axes,
            rules,
        })
    }
}

fn matrix(k: &mut Kernel, name: &str, dirs: Option<&[Direction]>) -> Result<Matrix, String> {
    let family = k.lookup(name)?;
    let selection = Selection::new(k, family, dirs)?;
    if !k.empty_world(family) {
        return Err("coverage requires a declared empty world".into());
    }
    selection.resolve(|id| k.frozen_heads(id))
}

pub fn covers(k: &mut Kernel, name: &str, dirs: &[Direction]) -> Result<String, String> {
    let Matrix {
        family,
        inputs,
        split,
        axes,
        rules,
    } = matrix(k, name, Some(dirs))?;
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

// Export the unsplit problem. Each axis contains the entire input
// constructor signature. The independent checker regenerates all tuples.
enum Names {
    // Replaying an earlier binding as text or a graph can allocate
    // different syntax nodes. Both paths install the same declarations.
    Declaration,
    Indexed(HashMap<Id, usize>),
}

fn encode(
    k: &mut Kernel,
    t: Id,
    vars: &mut HashMap<Id, usize>,
    out: &mut String,
    names: &mut Names,
) -> Result<(), String> {
    k.tick()?;
    match k.node(t) {
        Symbol(_) => {
            let next = vars.len();
            let id = vars.entry(t).or_insert(next);
            out.push_str(&format!(" v{}", id));
        }
        Const => {
            let id = match names {
                Names::Declaration => k
                    .declaration_index(t)
                    .ok_or("undeclared coverage constant")?,
                Names::Indexed(ids) => {
                    let next = ids.len();
                    *ids.entry(t).or_insert(next)
                }
            };
            out.push_str(&format!(" c{id}"));
        }
        Num(n) => out.push_str(&format!(" n{}", k.pool.show(n))),
        App(f, x) => {
            out.push_str(" @");
            encode(k, f, vars, out, names)?;
            encode(k, x, vars, out, names)?;
        }
        Lam(_, body) => {
            // 'pattern' has established that this is exactly λx. F x.
            if let App(f, _) = k.node(body) {
                encode(k, f, vars, out, names)?;
            } else {
                return Err("unsupported coverage abstraction".into());
            }
        }
        _ => return Err("unsupported coverage expression".into()),
    }
    Ok(())
}

fn row(
    k: &mut Kernel,
    tag: &str,
    terms: &[Id],
    vars: &mut HashMap<Id, usize>,
    out: &mut String,
    names: &mut Names,
    invert: bool,
) -> Result<(), String> {
    out.push_str(tag);
    for &t in terms {
        expression(k, t, invert)?;
        encode(k, t, vars, out, names)?;
    }
    out.push('\n');
    Ok(())
}

fn line(
    k: &mut Kernel,
    tag: &str,
    terms: &[Id],
    vars: &mut HashMap<Id, usize>,
    out: &mut String,
) -> Result<(), String> {
    row(k, tag, terms, vars, out, &mut Names::Declaration, true)
}

struct AxisSlots {
    levels: HashMap<Id, usize>,
    fields: Vec<Slot>,
}

fn input_axes(
    e: &mut Elab<'_>,
    m: &Matrix,
    goal: &Instance,
    out: &mut String,
    names: &mut Names,
) -> Result<AxisSlots, String> {
    let mut vars = HashMap::new();
    let mut fields = Vec::new();
    let args: Vec<_> = m.inputs.iter().map(|&i| goal.slots[i].variable).collect();
    row(e.k, "inputs", &args, &mut vars, out, names, true)?;
    for (&i, heads) in m.split.iter().zip(&m.axes) {
        let slot = &goal.slots[i];
        row(
            e.k,
            &format!("axis {}", heads.len()),
            &[slot.variable, slot.domain],
            &mut vars,
            out,
            names,
            true,
        )?;
        for &head in heads {
            let head = e.instance(head)?;
            row(
                e.k,
                "choice",
                &[head.value, head.result],
                &mut vars,
                out,
                names,
                true,
            )?;
            if matches!(names, Names::Indexed(_)) {
                let family = e.k.rigid_head(head.result);
                for field in head.slots {
                    let nested = e.k.clause(field.domain)?;
                    if e.k.rigid_head(nested.result) == family {
                        fields.push(field);
                    }
                }
            }
        }
    }
    Ok(AxisSlots {
        levels: vars,
        fields,
    })
}

pub fn export(k: &mut Kernel, name: &str) -> Result<String, String> {
    let m = matrix(k, name, None)?;
    let written = HashSet::new();
    let mut e = Elab::new(k, &written, &[], None);
    let mut out = format!("NO-COVER-1 {} {}\n", m.axes.len(), m.rules.len());
    let goal = e.instance(m.family)?;
    input_axes(&mut e, &m, &goal, &mut out, &mut Names::Declaration)?;
    let Matrix { rules, inputs, .. } = m;
    for rule in rules {
        let mut t = e.instance(rule)?.result;
        let mut fields = Vec::new();
        while let App(f, x) = e.k.node(t) {
            fields.push(x);
            t = f;
        }
        fields.reverse();
        let row: Vec<_> = inputs.iter().map(|&i| fields[i]).collect();
        // Each clause's variables have their own namespace.
        line(e.k, "rule", &row, &mut HashMap::new(), &mut out)?;
    }
    Ok(out)
}

fn spine(k: &Kernel, mut t: Id) -> (Id, Vec<Id>) {
    let mut args = Vec::new();
    while let App(f, x) = k.node(t) {
        args.push(x);
        t = f
    }
    args.reverse();
    (t, args)
}

fn collect(k: &Kernel, t: Id, known: &mut HashSet<Id>) {
    match k.node(t) {
        Symbol(_) => {
            known.insert(t);
        }
        App(f, x) => {
            collect(k, f, known);
            collect(k, x, known)
        }
        Lam(_, b) => collect(k, b, known),
        _ => (),
    }
}

// Each output must cover every possible constructor returned at the
// instantiated output type. Previously determined parameters are carried
// as extra columns so they cannot be rebound by a result pattern.
pub fn outputs(k: &mut Kernel, name: &str) -> Result<String, String> {
    let Matrix {
        family,
        inputs,
        rules,
        ..
    } = matrix(k, name, None)?;
    let last = k.final_output(family)?;
    let written = HashSet::new();
    let mut matrices = Vec::new();
    for rule in rules {
        let mut e = Elab::new(k, &written, &[], None);
        let instance = e.instance(rule)?;
        let (_, head) = spine(e.k, instance.result);
        let mut known = HashSet::new();
        for &i in &inputs {
            pattern(e.k, head[i])?;
            collect(e.k, head[i], &mut known);
        }
        for slot in instance.slots.iter().filter(|s| s.binder == Binder::Arrow) {
            let call = slot.domain;
            let (callee, args) = spine(e.k, call);
            if callee != family || args.len() != last + 1 {
                return Err("output coverage requires direct calls to the same family".into());
            }
            let mut ty = e.k.constant_type(callee);
            for &x in &args[..last] {
                let Pi(_, _, body, _) = e.k.node(ty) else {
                    return Err("invalid call telescope".into());
                };
                ty = e.k.subst(body, x)?;
            }
            let Pi(_, domain, _, _) = e.k.node(ty) else {
                return Err("missing output type".into());
            };
            let domain = e.k.whnf(domain)?;
            let target =
                e.k.rigid_head(domain)
                    .ok_or("expected a constructor family for the output")?;
            check_axis(e.k, target)?;
            pattern(e.k, domain)?;
            let mut required = HashSet::new();
            collect(e.k, domain, &mut required);
            if !required.is_subset(&known) {
                return Err("output type depends on an unknown index".into());
            }
            let choices = e.k.frozen_heads(target)?;
            if choices.is_empty() {
                return Err("expected constructors for an output family".into());
            }
            let mut text = String::from("NO-COVER-1 1 1\n");
            let answer = e.fresh(callee, last);
            let mut cols: Vec<_> = known.iter().copied().collect();
            cols.sort_unstable();
            cols.push(answer);
            let mut vars = HashMap::new();
            line(e.k, "inputs", &cols, &mut vars, &mut text)?;
            line(
                e.k,
                &format!("axis {}", choices.len()),
                &[answer, domain],
                &mut vars,
                &mut text,
            )?;
            for choice in choices {
                let c = e.instance(choice)?;
                line(e.k, "choice", &[c.value, c.result], &mut vars, &mut text)?;
            }
            *cols.last_mut().unwrap() = args[last];
            line(e.k, "rule", &cols, &mut HashMap::new(), &mut text)?;
            collect(e.k, args[last], &mut known);
            matrices.push(text);
        }
    }
    Ok(format!(
        "NO-OUTPUT-1 {}\n{}",
        matrices.len(),
        matrices.join("end\n")
    ))
}

//! Exact counting up to two in the closed, purely linear arrow fragment.
//! Each polarity occurrence in the type is one possible goal or binder.
//! Every long normal inhabitant must pair each atomic goal with a distinct
//! in-scope head, then fill that head's arguments from left to right.
use crate::lf::{Binder, Id, Kernel, Node, INT, NAT, TYPE};
use crate::usage::Qty;

// Only opaque atomic sorts admit the local-head counting argument.
// Numeric literals inhabit the two primitive sorts. The Church units
// and transparent aliases are not rigid constants.
pub(super) fn fresh_atom(k: &Kernel, ty: Id) -> bool {
    !matches!(ty, NAT | INT) && k.rigid_head(ty) == Some(ty) && k.constant_type(ty) == TYPE
}

struct Site {
    atom: Id,
    children: Vec<usize>,
    positive: bool,
    name: String,
}
#[derive(Clone)]
struct Task {
    goal: usize,
    scope: Vec<usize>,
}
#[derive(Clone)]
struct State {
    pending: Vec<Task>,
    // Head choices are indexed by the goal occurrence, not its spelling.
    choices: Vec<Option<usize>>,
    used: Vec<bool>,
}
struct Problem {
    sites: Vec<Site>,
    root: usize,
    ty: Id,
    name: String,
}
struct Proof<'a> {
    input: Option<std::str::SplitWhitespace<'a>>,
    steps: String,
    answers: Vec<State>,
}
impl Proof<'_> {
    fn step(&mut self, expected: &str) -> Result<(), String> {
        if let Some(s) = &mut self.input {
            if s.next() != Some(expected) {
                return Err(format!("expected evidence {}", expected));
            }
        } else {
            self.steps.push(' ');
            self.steps.push_str(expected);
        }
        Ok(())
    }
}

impl Problem {
    fn site(
        &mut self,
        k: &mut Kernel,
        mut ty: Id,
        positive: bool,
        hint: &str,
    ) -> Result<usize, String> {
        if self.sites.len() >= 256 {
            return Err("linear type exceeds 256 atomic occurrences".to_string());
        }
        let idx = self.sites.len();
        let mut name = hint.to_string();
        while k.lookup(&name).is_ok() || self.sites.iter().any(|s| !s.positive && s.name == name) {
            name.push('\'');
        }
        self.sites.push(Site {
            atom: TYPE,
            children: Vec::new(),
            positive,
            name,
        });
        while let Node::Pi(q, a, b, vis) = k.node(ty) {
            if q != Qty::One || vis == Binder::Implicit {
                return Err("uniqueness requires explicit linear arrows".to_string());
            }
            let label = match vis {
                Binder::Named(i) => k.binder_name(i).to_string(),
                _ => "x".to_string(),
            };
            let child = self.site(k, a, !positive, &label)?;
            self.sites[idx].children.push(child);
            ty = b;
        }
        if !fresh_atom(k, ty) {
            return Err("expected a fresh atomic sort or simple linear arrow".to_string());
        }
        self.sites[idx].atom = ty;
        Ok(idx)
    }
    fn start(&self) -> State {
        State {
            pending: vec![Task {
                goal: self.root,
                scope: Vec::new(),
            }],
            choices: vec![None; self.sites.len()],
            used: vec![false; self.sites.len()],
        }
    }
    fn heads(&self, state: &State, task: &Task) -> Vec<usize> {
        let atom = self.sites[task.goal].atom;
        task.scope
            .iter()
            .copied()
            .rev()
            .filter(|&j| !state.used[j] && self.sites[j].atom == atom)
            .collect()
    }
    fn advance(&self, state: &mut State, task: &Task, head: usize) {
        state.used[head] = true;
        state.choices[task.goal] = Some(head);
        for &goal in self.sites[head].children.iter().rev() {
            state.pending.push(Task {
                goal,
                scope: task.scope.clone(),
            });
        }
    }
    fn consumed(&self, state: &State) -> bool {
        self.sites.iter().enumerate().all(|(i, v)| {
            if v.positive {
                state.choices[i].is_some()
            } else {
                state.used[i]
            }
        })
    }
    fn visit(&self, k: &mut Kernel, mut state: State, proof: &mut Proof<'_>) -> Result<(), String> {
        k.tick()?;
        let Some(mut task) = state.pending.pop() else {
            if self.consumed(&state) {
                proof.step("done")?;
                proof.answers.push(state);
            } else {
                proof.step("unused")?;
            }
            return Ok(());
        };
        task.scope
            .extend_from_slice(&self.sites[task.goal].children);
        let heads = self.heads(&state, &task);
        match heads.len() {
            0 => proof.step("closed"),
            1 => {
                proof.step("force")?;
                proof.step(&heads[0].to_string())?;
                self.advance(&mut state, &task, heads[0]);
                self.visit(k, state, proof)
            }
            n => {
                proof.step("split")?;
                proof.step(&n.to_string())?;
                for h in heads {
                    let mut child = state.clone();
                    self.advance(&mut child, &task, h);
                    self.visit(k, child, proof)?;
                    if proof.answers.len() == 2 {
                        break;
                    }
                }
                Ok(())
            }
        }
    }
    fn build(
        &self,
        k: &mut Kernel,
        s: &State,
        target: usize,
        scope: &mut Vec<usize>,
    ) -> Result<Id, String> {
        let before = scope.len();
        scope.extend_from_slice(&self.sites[target].children);
        let h = s.choices[target].ok_or("missing head".to_string())?;
        let index = scope
            .iter()
            .rev()
            .position(|&i| i == h)
            .ok_or("escaped hypothesis".to_string())?;
        let mut term = k.push(Node::Var(index));
        for &arg in &self.sites[h].children {
            let a = self.build(k, s, arg, scope)?;
            term = k.push(Node::App(term, a));
        }
        while scope.len() > before {
            let key = scope.pop().unwrap();
            term = k.lambda(self.sites[key].name.clone(), term);
        }
        Ok(term)
    }
    fn answer(&self, k: &mut Kernel, s: &State) -> Result<String, String> {
        let term = self.build(k, s, self.root, &mut Vec::new())?;
        k.check_closed(term, self.ty, true)?;
        crate::synth::display(k, term)
    }
    // For two inhabitants, replay just their head choices and exhibit one
    // goal occurrence where the selected binders differ.
    fn path(
        &self,
        k: &mut Kernel,
        input: &mut std::str::SplitWhitespace<'_>,
    ) -> Result<State, String> {
        let mut s = self.start();
        while let Some(mut t) = s.pending.pop() {
            k.tick()?;
            t.scope.extend_from_slice(&self.sites[t.goal].children);
            let h = input
                .next()
                .and_then(|x| x.parse::<usize>().ok())
                .ok_or("missing rival head".to_string())?;
            if !self.heads(&s, &t).contains(&h) {
                return Err("illegal rival head".to_string());
            }
            self.advance(&mut s, &t, h);
        }
        if !self.consumed(&s) {
            return Err("unused rival resource".to_string());
        }
        Ok(s)
    }
    fn encode_path(&self, answer: &State) -> String {
        let mut stack = vec![self.root];
        let mut result = String::new();
        while let Some(i) = stack.pop() {
            let h = answer.choices[i].unwrap();
            result.push_str(&format!(" {}", h));
            for &j in self.sites[h].children.iter().rev() {
                stack.push(j);
            }
        }
        result
    }
    fn evidence(&self, k: &mut Kernel, file: Option<&str>) -> Result<String, String> {
        let mut src = file.map(|x| x.split_whitespace());
        let tag = src.as_mut().and_then(|t| t.next());
        let mut pf = Proof {
            input: src,
            steps: String::new(),
            answers: Vec::new(),
        };
        if tag == Some("rival") {
            let words = pf.input.as_mut().unwrap();
            pf.answers.push(self.path(k, words)?);
            pf.answers.push(self.path(k, words)?);
        } else {
            self.visit(k, self.start(), &mut pf)?;
        }
        let result = match pf.answers.len() {
            0 => format!("empty{}\n", pf.steps),
            1 => format!(
                "unique{}\n{} = {}.\n",
                pf.steps,
                self.name,
                self.answer(k, &pf.answers[0])?
            ),
            _ => {
                let (a, b) = (&pf.answers[0], &pf.answers[1]);
                let i = a
                    .choices
                    .iter()
                    .zip(&b.choices)
                    .position(|(x, y)| x != y)
                    .ok_or("identical rival terms".to_string())?;
                format!(
                    "rival{}{} at {}\n{} = {}.\n{} = {}.\n",
                    self.encode_path(a),
                    self.encode_path(b),
                    i,
                    self.name,
                    self.answer(k, a)?,
                    self.name,
                    self.answer(k, b)?
                )
            }
        };
        if let Some(raw) = file {
            let expected = match pf.answers.len() {
                0 => "empty",
                1 => "unique",
                _ => "rival",
            };
            if tag != Some(expected) {
                return Err("incorrect linear claim".to_string());
            }
            let rest = pf.input.unwrap().collect::<Vec<_>>().join(" ");
            let suffix = if expected == "rival" {
                result.split_once(" at ").unwrap().1
            } else {
                result.split_once('\n').unwrap().1
            };
            let actual = if expected == "rival" {
                rest.strip_prefix("at ").unwrap_or("")
            } else {
                &rest
            };
            if actual != suffix.split_whitespace().collect::<Vec<_>>().join(" ")
                || raw.trim().is_empty()
            {
                return Err("incorrect linear term or distinction".to_string());
            }
            return Ok(format!("verified {}\n", expected));
        }
        Ok(result)
    }
}

pub fn run(k: &mut Kernel, ty: Id, name: &str, file: Option<&str>) -> Result<String, String> {
    let mut p = Problem {
        sites: Vec::new(),
        root: 0,
        ty,
        name: name.to_string(),
    };
    p.root = p.site(k, ty, true, "result")?;
    p.evidence(k, file)
}

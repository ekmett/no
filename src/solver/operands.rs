//! A caller can supply arithmetic through a parameter, a list cell or
//! a later binding. Reissue only a blocked numeric test. Keep the original
//! application for proof readback and the original slots for all choices.
use super::{builtin, Conversion, Goal, HeadIndex, Id, Kernel, Pool, Program, State, Step, Term};
use crate::frontend::View;

impl State {
    // The template for a named proof has both sort guards and ANF
    // equations. Keep normal scalar inversion unless a supplied field
    // can be a neutral LF application. Only a checked, closed read can
    // produce such a value. Leave the original input slots untouched.
    pub(super) fn match_operand(
        &mut self,
        id: Id,
        prog: &Program,
        k: &mut Kernel,
        p: &mut Pool,
        left: &mut usize,
    ) -> Result<Option<bool>, String> {
        let Term::Define(out, expr) = self.heap[id] else {
            return prog.check_domain(k, p, &self.heap, &self.indices, id, left);
        };
        let Term::Call(f, args) = &self.heap[expr] else {
            return Ok(None);
        };
        let &[x, y] = args.as_slice() else {
            return Ok(None);
        };
        let mut slots = [x, y, out];
        if !self.resolve_operands(&mut slots, left) {
            return Err("budget exhausted".into());
        }
        let [x, y, target] = slots;
        let mut symbolic = matches!(self.heap[target], Term::Call(..))
            && matches!(self.head_index(target), Some(HeadIndex::Neutral));
        let mut suspend = symbolic;
        for i in [x, y] {
            let Term::Call(name, args) = &self.heap[i] else {
                continue;
            };
            if matches!(
                self.head_index(i),
                Some(HeadIndex::Applied(Some(_)) | HeadIndex::Named(_))
            ) {
                continue;
            }
            symbolic = true;
            // An open arithmetic definition still has its ordinary
            // inverse. A blocked case may instead need a later pin.
            suspend |= !matches!(prog.view(name, args.len()), Some(View::Arithmetic(_)));
        }
        if !symbolic {
            return Ok(None);
        }
        let op = match f.as_str() {
            "+" => "add",
            "*" => "mul",
            "int_add" | "int_mul" | "sub" => f,
            _ => return Ok(None),
        };
        let call = self.push(Term::Call(op.to_owned(), vec![x, y]));
        match prog.read_scalar(k, p, &self.heap, &self.indices, call, left) {
            Ok(Some(Term::Link(_))) => self.indices.push((call, HeadIndex::Neutral)),
            Ok(Some(value)) => self.heap[call] = value,
            Ok(None) => {
                self.heap.pop();
                return Ok(suspend.then_some(false));
            }
            Err(e) => {
                self.heap.pop();
                return Err(e);
            }
        }
        self.goals.push(Goal::Equal(out, call));
        Ok(Some(true))
    }

    pub(super) fn calculate(
        &mut self,
        out: Id,
        call: Id,
        prog: &Program,
        left: &mut usize,
        field: bool,
    ) -> Step {
        let Term::Call(f, args) = &self.heap[call] else {
            return Step::Wait;
        };
        match prog.view(f, args.len()) {
            Some(View::Arithmetic(_)) => self.numeric_equal(out, call, prog, left),
            Some(View::Subject { .. }) => {
                // The eliminator needs a constructor, never a guess of
                // its result. Only this new private slot is written.
                let out = if matches!(self.heap[out], Term::Free) {
                    self.replace(out, Term::Pending);
                    out
                } else {
                    // A partial clause head can already have bound out.
                    let result = self.push(Term::Pending);
                    self.goals.push(Goal::Equal(out, result));
                    result
                };
                self.goals.push(if field {
                    Goal::FieldValue(out, call)
                } else {
                    Goal::Number(out, call)
                });
                Step::Done
            }
            _ => Step::Wait,
        }
    }

    pub(super) fn guard_step(&mut self, step: Step, id: Id, conversion: Conversion<'_>) -> Step {
        let (Step::Wait, Some((prog, left))) = (&step, conversion) else {
            return step;
        };
        let mark = (self.heap.len(), self.goals.len());
        let Some(test) = self.project_test(id, prog, left) else {
            self.heap.truncate(mark.0);
            self.goals.truncate(mark.1);
            *left = 0;
            return Step::Exhausted;
        };
        if test == id {
            return Step::Wait;
        }
        // Install outputs before their consumer. Only the freshly
        // charged suffix of this stack moves.
        self.goals.insert(mark.1, Goal::Run(test));
        Step::Done
    }

    // Follow only the same internal connectives as Decision::evaluate.
    // Each occurrence is charged before descent. Preserve negated pairs
    // as one decision, even if only one operand changes.
    fn project_test(&mut self, id: Id, prog: &Program, left: &mut usize) -> Option<Id> {
        *left = left.checked_sub(1)?;
        if let Term::Define(out, expr) = self.heap[id] {
            let new = self.project_test(expr, prog, left)?;
            return Some(if new == expr {
                id
            } else {
                self.push(Term::Define(out, new))
            });
        }
        let Term::Call(name, args) = &self.heap[id] else {
            return Some(id);
        };
        let nested = matches!(name.as_str(), builtin::NEGATE | builtin::BOTH);
        *left = left.checked_sub(args.len())?;
        let mut edits = Vec::new();
        for i in 0..args.len() {
            let Term::Call(_, xs) = &self.heap[id] else {
                unreachable!()
            };
            let x = xs[i];
            let y = if nested {
                self.project_test(x, prog, left)?
            } else {
                self.project_value(x, prog, left)?
            };
            if x != y {
                edits.push((i, y));
            }
        }
        if edits.is_empty() {
            return Some(id);
        }
        let Term::Call(name, mut args) = self.heap[id].clone() else {
            unreachable!()
        };
        for (i, y) in edits {
            args[i] = y;
        }
        Some(self.push(Term::Call(name, args)))
    }

    fn project_value(&mut self, arg: Id, prog: &Program, left: &mut usize) -> Option<Id> {
        let mut id = arg;
        if !self.resolve_operands(std::slice::from_mut(&mut id), left) {
            return None;
        }
        if let Term::Call(name, xs) = &self.heap[id] {
            if matches!(
                prog.view(name, xs.len()),
                Some(View::Arithmetic(_) | View::Subject { .. })
            ) && !matches!(self.head_index(id), Some(HeadIndex::Applied(Some(_))))
            {
                let out = self.push(Term::Free);
                let goal = self.push(Term::Calculate(out, id));
                self.goals.push(Goal::Run(goal));
                return Some(out);
            }
        }
        Some(arg)
    }
}

#[cfg(test)]
mod tests {
    use crate::{decoder, discovery, solver};
    use crate::{jit::specialize, lf::Kernel};
    use std::collections::HashMap;

    fn checked(source: &str) -> Result<Vec<String>, String> {
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(source)?;
        parser.run(&mut k, false)?;
        let program = &mut parser.program;
        specialize(program, &mut k, false)?;
        let mut pool = k.pool().clone();
        program
            .queries
            .iter()
            .map(|q| {
                solver::solve(
                    program,
                    q,
                    &mut pool,
                    false,
                    solver::Output::Checked(&mut k),
                    &mut 10_000,
                )
            })
            .collect()
    }

    #[test]
    fn numeric_operands_preserve_checked_answers() -> Result<(), String> {
        for op in ["add 1", "inc"] {
            let source = format!(
                "%use constraints\n\
                inc = add 1\n\
                pin : nat -> type\n\
                a : pin 1\n\
                b : pin 2\n\
                small : nat -> type = x => lt ({op} x) 4 & ne ({op} x) 3\n\
                p : nat -> type\n\
                r : small X -o pin X -o p X\n\
                q : nat -> type\n\
                s : pin X -o allDifferent [({op} X),3] -o q X\n\
                %query all p _\n\
                %query all q _"
            );
            assert_eq!(checked(&source)?, ["p 1\n", "q 1\n"]);
            // An extension makes the second placement legal as well.
            let extended = source.replace("q : nat", "extra : apart 3 [3]\nq : nat");
            assert_eq!(checked(&extended)?, ["p 1\n", "q 1\nq 2\n"]);
        }
        assert_eq!(
            checked(
                "square : int -> int = x => mul x x\n\
                p : int -> int -> type\n\
                r : not (ne (square X) (square Y)) -o p X Y\n\
                %query p (-2) 2\n\
                %query p (-3) 2"
            )?,
            ["p (-2) 2\n", "no_answer\n"]
        );
        assert_eq!(
            checked(
                "down : nat -o int = x => sub x 2\n\
                p : nat -> type\n\
                r : lt (down X) 0 -o p X\n\
                %query all p _"
            )?,
            ["p 0\np 1\n"]
        );
        Ok(())
    }

    #[test]
    fn caller_permutations_saturate() -> Result<(), String> {
        // The final 1 leaves exactly the six permutations of 2,3,4.
        // Check multiplicities and the original applications, in any order.
        let src = "%use constraints\n\
            inc = add 1\n\
            %query all permutation 4 [(inc X), (inc Y), (inc Z), 1]";
        let mut expected = Vec::new();
        for x in 1..=3 {
            for y in 1..=3 {
                if x != y {
                    let z = 6 - x - y;
                    expected.push(format!("permutation 4 [inc {x}, inc {y}, inc {z}, 1]"));
                }
            }
        }
        finite(src, expected)
    }

    // Each partial walk must be a submultiset of the oracle. Check the
    // whole support as soon as the walk reports completion, without
    // requiring any particular budget to interrupt it.
    fn finite(src: &str, mut expected: Vec<String>) -> Result<(), String> {
        expected.sort_unstable();
        let mut ordinary = checked(src)?[0]
            .lines()
            .map(str::to_owned)
            .collect::<Vec<_>>();
        ordinary.sort_unstable();
        assert_eq!(ordinary, expected);
        let mut k = Kernel::new(1_000_000);
        let mut parser = discovery::parser(src)?;
        parser.run(&mut k, false)?;
        let objects = parser.objects().to_vec();
        let p = &mut parser.program;
        specialize(p, &mut k, false)?;
        for cold in [false, true] {
            let walk = decoder::Walk {
                mode: decoder::Mode::Tree(24),
                finite: false,
                weights: HashMap::new(),
                seed: 0,
                adaptive: false,
                mutate: false,
                log: false,
                cold,
            };
            let mut complete = false;
            for shift in 5..=17 {
                let rows = decoder::walk(
                    &walk,
                    (p, &objects),
                    &p.queries[0],
                    &mut k.pool().clone(),
                    1 << shift,
                    false,
                    &mut k,
                )?
                .unwrap();
                let mut remaining = expected.clone();
                for line in rows.lines() {
                    if line == "budget_exhausted" {
                        break;
                    }
                    let (_, answer) = line.split_once(") ").unwrap_or_else(|| panic!("{rows}"));
                    let i = remaining
                        .iter()
                        .position(|x| x == answer)
                        .unwrap_or_else(|| panic!("{rows}"));
                    remaining.swap_remove(i);
                }
                let finished = !rows.ends_with("budget_exhausted\n");
                if finished {
                    assert!(remaining.is_empty(), "{remaining:?}");
                }
                assert!(!complete || finished);
                complete = finished;
            }
            assert!(complete);
        }
        Ok(())
    }

    #[test]
    fn case_analysis_supplies_the_original_guard_operand() -> Result<(), String> {
        let signature = "%data color : type where
              red : color
              blue : color\n\
            cost : color -> nat = x => case x of
              red => 5
              blue => 6\n\
            a : nat -> type = x => lt x 3\n\
            raw : lt 5 3\n\
            direct : nat -> type\n\
            fact : direct 5\n\
            wrapped : nat -> type\n\
            wrap : (0 n : nat) -> direct n -o wrapped n";
        for goal in ["a", "direct", "wrapped"] {
            let src = format!("{signature}\n%query all {goal} (cost X)");
            finite(&src, vec![format!("{goal} (cost red)")])?;
            let fixed =
                format!("{signature}\n%query all {goal} (cost red)\n%query all {goal} (cost blue)");
            assert_eq!(
                checked(&fixed)?,
                [format!("{goal} (cost red)\n"), "no_answer\n".to_owned()]
            );
        }
        // The true branch above is a declared assumption. It must
        // disappear when the only proof method left is decide.
        let without_raw = signature.replace("raw : lt 5 3", "");
        assert_eq!(
            checked(&format!("{without_raw}\n%query all a (cost X)"))?,
            ["no_answer\n"]
        );
        Ok(())
    }

    #[test]
    fn named_and_decided_preimages_keep_their_multiplicity() -> Result<(), String> {
        // Two proofs can share one public key. Two constructors can
        // also choose the same value without identifying the inputs.
        for (red, blue) in [(1, 4), (1, 1), (3, 0)] {
            let src = format!(
                "%data color : type where
                  red : color
                  blue : color\n\
                cost : color -> nat = x => case x of
                  red => {red}
                  blue => {blue}\n\
                inc = add 1\n\
                a : nat -> type = x => lt (inc x) 4\n\
                b : nat -> type = x => lt (add 1 x) 4\n\
                raw : lt 2 4\n\
                moved : b 4\n\
                %query all a (cost X)"
            );
            let mut expected = Vec::new();
            for (color, value) in [("red", red), ("blue", blue)] {
                let n = value + 1;
                for holds in [n < 4, n == 2, n == 5] {
                    if holds {
                        expected.push(format!("a (cost {color})"));
                    }
                }
            }
            finite(&src, expected)?;
        }
        Ok(())
    }

    #[test]
    fn a_late_operand_keeps_the_entire_decision() -> Result<(), String> {
        assert_eq!(
            checked(
                "inc = add 1\n\
                pin : nat -> type\n\
                a : pin 1\n\
                b : pin 2\n\
                test : nat -> type = x => not (lt x 4 & ne x 2)\n\
                p : nat -> type\n\
                r : test (inc X) -o pin X -o p X\n\
                %query all p _"
            )?,
            ["p 1\n"]
        );
        assert_eq!(
            checked(
                "inc = add 1\n\
                sum : nat -o nat -o nat = x y => add x y\n\
                p : nat -> type\n\
                r : lt (sum X (inc 1)) 4 -o p X\n\
                %query p 1\n\
                %query p 2"
            )?,
            ["p 1\n", "no_answer\n"]
        );
        Ok(())
    }
}

//! Public inputs and the exact computations that depend only on them.
//! The choice of coordinates precedes any evaluation of their values.
use super::{record, Element, Field, Layout, Plan, Tape};

/// Public part of a plan for a verifier-selected set of supplied wires.
pub struct Disclosure<'a> {
    tape: Tape<'a>,
    inputs: Vec<usize>,
    public: Vec<bool>,
}

/// Two independent properties of a gate occurrence. Nonpublic gates
/// outside the residual rows still need exact checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GateDisclosure {
    /// Every operand, including any claimed destination, is public.
    pub public: bool,
    /// This occurrence consumes one row of the original residual trace.
    pub residual_row: bool,
}

/// Exact public words for one disclosure. A success certifies only the
/// public gates and word bounds. It says nothing about the existence of
/// a completion, or agreement with a particular committed assignment.
pub struct PublicEvaluation<'a> {
    tape: &'a Tape<'a>,
    words: Vec<Option<Vec<u64>>>,
}

impl Plan {
    /// Select distinct supplied variables by original wire ID. Literals
    /// are already public. A fresh result becomes public only through
    /// its definition, including a product kept by the residual tape.
    pub fn disclosure(&self, inputs: &[usize]) -> Result<Disclosure<'_>, String> {
        let tape = Tape::compile(self)?;
        let mut public: Vec<_> = self.wires.iter().map(Option::is_some).collect();
        for &id in inputs {
            if id >= public.len() || !tape.transmitted(id) || public[id] {
                return Err(format!("expected a distinct supplied wire at {id}"));
            }
            public[id] = true;
        }
        for d in self.definitions() {
            public[d.output] = d.inputs.iter().all(|&i| public[i]);
        }
        Ok(Disclosure {
            tape,
            inputs: inputs.to_vec(),
            public,
        })
    }
}

impl Disclosure<'_> {
    /// Original wire IDs, including constants and derived results.
    pub fn public_wires(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.public.len()).filter(|&id| self.public[id])
    }

    /// In original gate order. Only first-use definitions extend the
    /// public set, so no later step can change an earlier classification.
    pub fn gates(&self) -> impl Iterator<Item = GateDisclosure> + '_ {
        self.tape
            .graph
            .gates
            .iter()
            .enumerate()
            .map(|(i, gate)| GateDisclosure {
                public: gate.reads().iter().all(|&id| self.public[id]),
                residual_row: !self.tape.requires_exact(Layout::Residual, i),
            })
    }

    /// Check decimal values in the same order as the IDs passed to
    /// [Plan::disclosure]. No other assignment values enter this check.
    pub fn check(&self, values: &[&str]) -> Result<PublicEvaluation<'_>, String> {
        if values.len() != self.inputs.len() {
            return Err("wrong public input count".into());
        }
        let n = self.tape.graph.bits / 16;
        let mut result = PublicEvaluation {
            tape: &self.tape,
            words: vec![None; self.public.len()],
        };
        for (&id, &token) in self.inputs.iter().zip(values) {
            result.words[id] = Some(record::digits(token, n)?);
        }
        for (i, gate) in self.gates().enumerate() {
            if !gate.public {
                continue;
            }
            // A fresh destination is never read before its definition.
            if let Some((id, word)) = self.tape.compact_step(i, |id| {
                result.word(id).expect("public operand before its use")
            })? {
                result.words[id] = Some(word[..n].to_vec());
            }
        }
        Ok(result)
    }
}

impl PublicEvaluation<'_> {
    pub(crate) fn plan(&self) -> &Plan {
        self.tape.graph
    }

    /// Little-endian base-65536 digits of a public word. Private and
    /// out-of-range wire IDs have no public value.
    pub fn word(&self, id: usize) -> Option<&[u64]> {
        if self.tape.graph.wires.get(id)?.is_some() {
            Some(&self.tape.literals[self.tape.limbs(id)])
        } else {
            self.words[id].as_deref()
        }
    }

    /// Use one weight in the given field per original residual row, in
    /// forward order. Return the five public offsets and emit the three
    /// coefficients of each remaining retained word by original wire ID.
    /// Public products contribute to the offsets even on mixed rows.
    ///
    /// A verifier must bind every public word (including a recomputed
    /// product) to the same assignment and check all nonpublic obligations.
    /// [Self::verify_exact] does so for disclosed openings. These coefficients
    /// alone authenticate no answers, remove no proof rows and provide no hiding.
    pub fn residual_coefficients(
        &self,
        field: &Field,
        weights: &[Element],
        mut emit: impl FnMut(usize, [Element; 3]),
    ) -> Result<[Element; 5], String> {
        if weights.len() != self.tape.committed(Layout::Residual).count() {
            return Err("wrong residual weight count".into());
        }
        let (bias, _) = self.tape.pullback(
            Layout::Residual,
            field,
            weights.iter().rev().copied(),
            &[],
            |id, seed| match self.word(id) {
                Some(word) => Some(field.project(word)),
                None => {
                    emit(id, seed);
                    None
                }
            },
        )?;
        Ok(bias)
    }
}

#[cfg(test)]
mod tests {
    use super::{Field, Plan};
    use crate::field::ZERO;

    // examples/pythagoras.no with `%query triple _ _ _` and `--air 16`.
    const TRIANGLE: &str =
        "NO-NAT-1 16\nv\nv\nv\nk 1\nk 24\nle 3 0\nle 0 4\nle 3 1\nle 1 4\nlt 0 1\n\
        v\nmul 2 2 5\nv\nmul 0 0 6\nv\nmul 1 1 7\nv\nadd 6 7 8\neq 8 5\n";

    #[test]
    fn shared_hypotenuse_and_all_disclosures() -> Result<(), String> {
        let plan = Plan::parse(TRIANGLE)?;
        let f = &Field::select(&[29; 32])?;
        let weights = [3, 5, 7, 11].map(|x| f.project(&[x]));
        let rows = [5, 6, 7, 9];
        let mut shared = None;
        for full in [
            "$values 7 24 25 625 49 576 625",
            "$values 15 20 25 625 225 400 625",
        ] {
            let words = plan.words(full)?;
            plan.check_words(&words, |_| true)?;
            // Direct weighted sum of the original four rows, including
            // the public square and both selectors.
            let mut direct = [ZERO; 5];
            for (i, weight) in rows.into_iter().zip(weights) {
                let row = f.gather(plan.gates[i].row().unwrap(), |id| f.project(&words[id]));
                for (sum, cell) in direct.iter_mut().zip(row) {
                    *sum = f.add(*sum, f.mul(weight, cell));
                }
            }
            for mask in 0..8 {
                let [a, b, c] = [1, 2, 4].map(|bit| mask & bit != 0);
                let visible = [a, b, c, true, true, c, a, b, a && b];
                let ids: Vec<_> = (0..3).rev().filter(|&i| visible[i]).collect();
                let disclosure = plan.disclosure(&ids)?;
                assert!(disclosure.public_wires().eq((0..9).filter(|&i| visible[i])));
                let flags: Vec<_> = disclosure.gates().collect();
                let ab = a && b;
                let expected = [a, a, b, b, ab, c, a, b, ab, ab && c];
                assert!(flags.iter().map(|g| g.public).eq(expected));
                assert!((0..10).filter(|&i| flags[i].residual_row).eq(rows));
                let fields: Vec<_> = full.split_whitespace().skip(1).collect();
                let inputs: Vec<_> = ids.iter().map(|&i| fields[i]).collect();
                let known = disclosure.check(&inputs)?;
                for (id, word) in words.iter().enumerate() {
                    assert_eq!(known.word(id), visible[id].then_some(word.as_slice()));
                }
                let mut requests = Vec::new();
                let bias =
                    known.residual_coefficients(f, &weights, |id, w| requests.push((id, w)))?;
                requests.sort_by_key(|&(id, _)| id);
                assert!(requests
                    .iter()
                    .map(|r| r.0)
                    .eq([0, 1, 2, 5, 6, 7].into_iter().filter(|&i| !visible[i])));
                if mask == 4 {
                    // Publishing only c checks one of four rows and
                    // reduces six retained contributions to four.
                    assert_eq!(inputs, ["25"]);
                    assert_eq!(requests.len(), 4);
                    assert_eq!(
                        flags.iter().filter(|g| g.public && g.residual_row).count(),
                        1
                    );
                    let view = (bias, requests.clone());
                    assert_eq!(shared.get_or_insert_with(|| view.clone()), &view);
                }
                let mut sum = bias;
                for (id, weights) in requests {
                    for (value, weight) in sum.iter_mut().zip(weights) {
                        *value = f.add(*value, f.mul(weight, f.project(&words[id])));
                    }
                }
                assert_eq!(sum, direct);
            }
        }
        Ok(())
    }

    #[test]
    fn a_public_cut_must_match_the_committed_word() -> Result<(), String> {
        let plan = Plan::parse(TRIANGLE)?;
        let d = plan.disclosure(&[2])?;
        let known = d.check(&["25"])?;
        // All nonpublic checks pass for legs 3 and 4 if the stored
        // square is allowed to disagree with the public computation.
        let words = plan.words("$values 3 4 25 25 9 16 25")?;
        let flags: Vec<_> = d.gates().collect();
        plan.check_words(&words, |i| !flags[i].public)?;
        assert_eq!(known.word(2), Some(words[2].as_slice()));
        assert_ne!(known.word(5), Some(words[5].as_slice()));
        assert!(plan.check_words(&words, |_| true).is_err());
        let full = "$values 3 4 25 25 9 16 25";
        let nonce = [4; 32];
        let pin = plan.opening(full)?.commitment(&nonce)?;
        assert_eq!(
            known.verify_exact(pin, &nonce, full).unwrap_err(),
            "public word mismatch"
        );
        Ok(())
    }

    #[test]
    fn pinned_verification_is_exact_and_agrees_with_the_disclosure() -> Result<(), String> {
        let plan = Plan::parse(TRIANGLE)?;
        let nonce = [9; 32];
        let samples = [
            (
                "$values 7 24 25 625 49 576 625",
                "$boundary 7 24 25",
                ["7", "24", "25"],
            ),
            (
                "$values 15 20 25 625 225 400 625",
                "$boundary 15 20 25",
                ["15", "20", "25"],
            ),
            (
                "$values 3 4 5 25 9 16 25",
                "$boundary 3 4 5",
                ["3", "4", "5"],
            ),
        ];
        for mask in 0..8 {
            let ids: Vec<_> = (0..3).filter(|i| mask & (1 << i) != 0).collect();
            let d = plan.disclosure(&ids)?;
            let published: Vec<_> = ids.iter().map(|&i| samples[0].2[i]).collect();
            let known = d.check(&published)?;
            for (full, compact, coords) in samples {
                let pin = plan.opening(full)?.commitment(&nonce)?;
                let agrees = ids.iter().all(|&i| coords[i] == samples[0].2[i]);
                for input in [full, compact] {
                    for salt in [nonce, [0; 32]] {
                        let exact = plan.opening(input)?.verify_exact(pin, &salt).is_ok();
                        assert_eq!(
                            known.verify_exact(pin, &salt, input).is_ok(),
                            exact && agrees
                        );
                    }
                }
            }
            // Same public inputs as the first assignment. Every forged
            // intermediate gets its own correct pin.
            for id in 3..7 {
                let mut fields: Vec<_> = samples[0].0.split_whitespace().collect();
                fields[id + 1] = "0";
                let full = fields.join(" ");
                let pin = plan.opening(&full)?.commitment(&nonce)?;
                assert!(plan.opening(&full)?.verify_exact(pin, &nonce).is_err());
                assert!(known.verify_exact(pin, &nonce, &full).is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn published_destination_does_not_release_its_operands() -> Result<(), String> {
        // Comparison first makes 0 a supplied result. Equality and
        // multiplication by public zero do not change the disclosure.
        let plan = Plan::parse(
            "NO-NAT-1 16\nv\nv\nk 0\nv\nv\nle 2 0\nadd 1 2 0\neq 1 0\nmul 1 2 3\nadd 0 0 0\n",
        )?;
        let d = plan.disclosure(&[0])?;
        assert!(d.public_wires().eq([0, 2]));
        assert!(d
            .gates()
            .map(|g| g.public)
            .eq([true, false, false, false, true]));
        assert!(d.check(&["1"]).is_err()); // conflicting alias
        d.check(&["0"])?;
        let both = plan.disclosure(&[1, 0])?;
        assert!(both.check(&["1", "0"]).is_err()); // cannot overwrite 0
        both.check(&["0", "0"])?;
        for invalid in [&[0, 0][..], &[2], &[3], &[5], &[usize::MAX]] {
            assert!(plan.disclosure(invalid).is_err());
        }
        let unused = plan.disclosure(&[4])?;
        for invalid in [&[][..], &["0", "0"], &["-1"], &["65536"]] {
            assert!(unused.check(invalid).is_err());
        }
        Ok(())
    }

    #[test]
    fn bounded_public_replay_and_request_shape() -> Result<(), String> {
        // Destination 0 is declared before its inputs. The literal is
        // selected by the plan and cannot be changed to fit the sum.
        let plan = Plan::parse("NO-NAT-1 16\nv\nv\nv\nk 9\nadd 1 2 0\nmul 0 0 3\nlt 1 2\n")?;
        let d = plan.disclosure(&[2, 1])?;
        d.check(&["2", "1"])?;
        assert!(d.check(&["1", "2"]).is_err()); // comparison
        assert!(d.check(&["3", "1"]).is_err()); // literal result
        assert!(d.check(&["65535", "1"]).is_err()); // overflow
        let f = Field::select(&[31; 32])?;
        let mixed = plan.disclosure(&[2])?;
        let public = mixed.check(&["2"])?;
        for invalid in [&[][..], &[ZERO, ZERO]] {
            assert!(public
                .residual_coefficients(&f, invalid, |_, _| unreachable!())
                .is_err());
        }
        let mut requests = Vec::new();
        let bias = public.residual_coefficients(&f, &[ZERO], |id, w| requests.push((id, w)))?;
        assert_eq!(requests, [(1, [ZERO; 3])]);
        assert_eq!(bias, [ZERO; 5]);
        Ok(())
    }
}

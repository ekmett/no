//! Continue a projected proof at its unassigned callback slots. The
//! scalar state owns the preceding choices; only checked text escapes.
use super::{Argument, Cell, Decoder, Id, Kernel, Level, Pool, Program, Query, State};
use crate::lf::{Binder, Node};
use crate::lf_parse::{read_argument, Candidates};
use crate::usage::Qty;
use std::collections::BTreeMap;

pub(super) type Callbacks = BTreeMap<Id, String>;

impl State {
    pub(super) fn fill_callbacks(
        &self,
        (k, objects): (&mut Kernel, &[Id]),
        (prog, q): (&Program, &Query),
        d: &mut Decoder,
        p: &mut Pool,
        left: &mut usize,
        fields: &mut Callbacks,
    ) -> Result<bool, String> {
        let source = Candidates {
            objects,
            scope: &prog.scope,
        };
        let mut total = d.total(*left);
        let mut filled = 0;
        d.restore_slice(k);
        let result = k.trial(&mut total, |k| {
            for instance in &self.proofs {
                k.charge(1 + instance.args.len());
                k.check_budget()?;
                let Some(last) = instance.args.iter().rposition(
                    |arg| matches!(arg, Argument::Implicit(i) if fields.contains_key(i)),
                ) else {
                    continue;
                };
                let owner = k.lookup(&instance.name)?;
                if !source.visible_name(k, owner) {
                    return Err("callback owner is hidden".into());
                }
                let mut ty = k.constant_type(owner);
                for (pos, &arg) in instance.args.iter().take(last + 1).enumerate() {
                    k.tick()?;
                    let head = k.whnf(ty)?;
                    let Node::Pi(grade, dom, body, vis) = k.node(head) else {
                        return Err("missing projected argument domain".into());
                    };
                    if let Argument::Implicit(i) = arg {
                        if let Some(slot) = fields.get_mut(&i) {
                            let domain = k.whnf(dom)?;
                            if vis != Binder::Implicit
                                || k.class_goal(dom)?.is_some()
                                || !k.braced_premise(dom, body)?
                                || !matches!(k.node(domain), Node::Pi(..))
                            {
                                return Err("unsupported projected argument".into());
                            }
                            let Some(text) = crate::synth::callback(k, source, dom, grade, d, p)?
                            else {
                                return Ok(String::new());
                            };
                            *slot = text;
                            filled += 1;
                        }
                    }
                    if pos == last {
                        break;
                    }
                    // Instantiate only dependencies. An independent
                    // callback never changes the later telescope.
                    ty = if let Some(t) = k.strengthen(body)? {
                        t
                    } else {
                        let (Argument::Implicit(i) | Argument::Explicit(i)) = arg else {
                            return Err("missing dependent operand".into());
                        };
                        let visits = Cell::new(0);
                        let text =
                            self.proof_field(instance, pos, i, p, Level::root(&visits), prog);
                        k.charge(visits.get());
                        k.check_budget()?;
                        let x = read_argument(k, q, &text?, dom, grade != Qty::Zero)?;
                        k.subst(body, x)?
                    };
                }
            }
            Ok(String::new())
        });
        *left = d.available(total);
        k.reserve_steps(0);
        if *left == 0 || d.pending != 0 || d.deferred {
            return Ok(false);
        }
        if result.is_err() || filled != fields.len() {
            k.check_budget()?;
            d.unresolved();
            return Ok(false);
        }
        Ok(true)
    }
}

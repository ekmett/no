//! Iterative descent through applications and logical eliminations.
//! Checked and synthesized positions have different continuations.
//! Each suspended argument retains its own phase and cache policy.
//! The annotations and conversion scratch belong to the whole judgment.
use super::{
    Annotations, Argument, Binder, CheckError, Id, Kernel, Node, Node::*, Residual, Return, Target,
    TYPE,
};

// Keep the first pending prefix inline for a binary application.
// The outer term supplies the last address during readback.
struct Spine {
    term: Id,
    arg: Id,
    outer: Option<(Id, Id)>,
    base: usize,
}

struct Applied {
    spine: Spine,
    domain: Id,
    codomain: Id,
    binder: Binder,
}

enum Step {
    Infer(Id),
    Synthesize(Id),
    Check(Id, Id, Option<Return>),
    Apply(Spine, Id),
    Body(Id, Id),
    Branches(Id, Id, Option<(Id, Id)>),
    Done(Id),
}

enum Resume {
    Record(Id),
    Checked(Target, Option<Return>, bool),
    Function(Spine),
    Operand(Applied),
    Project(bool),
    Right(Id, Option<Id>, Residual),
    Join(Id, bool, Residual),
    Cases(Id, Id, Id),
    Unpack(Id, Id),
    Counter(Id, Id, Id),
    Cut(Id),
    Void,
}

impl Step {
    fn field(term: Id, expected: Option<Id>) -> Self {
        match expected {
            Some(ty) => Self::Check(term, ty, None),
            None => Self::Infer(term),
        }
    }
}

impl Node {
    // Only these forms need their expected type during descent.
    // A checked application can compare after the spine returns, so
    // the common unary and binary paths need no saved continuation.
    pub(super) fn check_only(self, expected: Node) -> bool {
        matches!(self, Inj(..) | Cases(..) | Counter(..) | Unpack(..))
            || matches!((self, expected), (Pair(..), With(..)))
    }

    fn composite(self) -> bool {
        matches!(
            self,
            App(..)
                | Pair(..)
                | Proj(..)
                | Cut(..)
                | Cases(..)
                | Inj(..)
                | Unpack(..)
                | Counter(..)
        )
    }
}

impl Kernel {
    pub(super) fn infer_composite(
        &mut self,
        t: Id,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<(Id, Residual), CheckError> {
        self.composite(Step::Synthesize(t), env, ann)
    }

    pub(super) fn check_composite(
        &mut self,
        t: Id,
        expected: Id,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<Residual, CheckError> {
        Ok(self.composite(Step::Body(t, expected), env, ann)?.1)
    }

    fn composite(
        &mut self,
        start: Step,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<(Id, Residual), CheckError> {
        // An error can unwind through several open lambda telescopes.
        let base = self.context.len();
        let result = self.drive(start, env, ann);
        self.context.truncate(base);
        result
    }

    // Inspect one prefix only after its operand succeeds. In particular
    // dictionary annotations precede substitution and apply at the
    // original prefix address, even when the head is a local variable.
    fn advance(
        &mut self,
        app: Applied,
        ann: &mut Annotations,
        prefixes: &mut Vec<(Id, Id)>,
    ) -> Result<Step, String> {
        let Applied {
            mut spine,
            domain,
            codomain,
            binder,
        } = app;
        // Observe the selected application's independent scalar slots
        // after substitution. A checked operand can spend linear inputs
        // and still admit arithmetic with an arbitrary literal. This
        // observation only informs discovery about incomplete coverage.
        if let Annotations::Scalar(field) = ann {
            if !field.open
                && spine.term == field.root
                && binder != Binder::Implicit
                && matches!(self.whnf(domain)?, super::NAT | super::INT)
                && self.braced_premise(domain, codomain)?
            {
                field.open = true;
            }
        }
        let pending = if prefixes.len() == spine.base {
            spine.outer.take()
        } else {
            prefixes.pop()
        };
        if let Annotations::Recheck(nf) = ann {
            if binder == Binder::Implicit && self.class_application(domain).is_some() {
                nf.dictionaries
                    .insert(pending.map_or(spine.term, |(prefix, _)| prefix));
            }
        }
        let ty = match ann {
            Annotations::Shared(c) => {
                self.rewrite_in(codomain, 0, Some(spine.arg), 0, &mut c.parents)?
            }
            _ => self.subst(codomain, spine.arg)?,
        };
        if let Some((prefix, next)) = pending {
            ann.record(prefix, ty);
            spine.arg = next;
            Ok(Step::Apply(spine, ty))
        } else {
            Ok(Step::Done(ty))
        }
    }

    fn checked(
        &mut self,
        target: Target,
        ret: Option<Return>,
        env: Residual,
        ann: &mut Annotations,
    ) -> Result<(Id, Residual), CheckError> {
        let ty = target.binders.first().map_or(target.ty, |&(_, ty, _)| ty);
        let rest = if let Some(ret) = ret {
            let rest = self.finish_target::<true>(target, Ok(env), ann)?;
            self.finish_argument(ret, rest, ann)
        } else {
            self.finish_target::<false>(target, Ok(env), ann)?
        };
        Ok((ty, rest))
    }

    fn drive(
        &mut self,
        mut step: Step,
        mut env: Residual,
        ann: &mut Annotations,
    ) -> Result<(Id, Residual), CheckError> {
        // The active spine owns the suffix beginning at its saved base.
        // Finish each nested prefix before returning to the parent.
        let mut prefixes = Vec::new();
        let mut stack = Vec::new();
        loop {
            step = match step {
                Step::Infer(t) => {
                    if let Some(a) = ann.lookup(t) {
                        self.judgment(a, TYPE, false, ann)?;
                        Step::Check(t, a, None)
                    } else if matches!(self.node(t), App(..) | Pair(..) | Proj(..) | Cut(..)) {
                        self.charge_synthesis()?;
                        stack.push(Resume::Record(t));
                        Step::Synthesize(t)
                    } else {
                        let ty;
                        (ty, env) = self.infer(t, env, ann)?;
                        Step::Done(ty)
                    }
                }
                Step::Synthesize(t) => match self.node(t) {
                    App(mut f, x) => {
                        let mut spine = Spine {
                            term: t,
                            arg: x,
                            outer: None,
                            base: prefixes.len(),
                        };
                        while let App(head, arg) = self.node(f) {
                            if ann.lookup(f).is_some() {
                                break;
                            }
                            self.tick()?;
                            if spine.outer.is_none() {
                                spine.outer = Some((f, spine.arg));
                            } else {
                                prefixes.push((f, spine.arg));
                            }
                            f = head;
                            spine.arg = arg;
                        }
                        if matches!(self.node(f), App(..) | Pair(..) | Proj(..) | Cut(..)) {
                            stack.push(Resume::Function(spine));
                            Step::Infer(f)
                        } else {
                            let ty;
                            (ty, env) = self.infer(f, env, ann)?;
                            Step::Apply(spine, ty)
                        }
                    }
                    Pair(x, y) => Step::Branches(x, y, None),
                    Cut(x, y) => {
                        stack.push(Resume::Cut(y));
                        Step::Infer(x)
                    }
                    Proj(left, x) => {
                        stack.push(Resume::Project(left));
                        Step::Infer(x)
                    }
                    _ => unreachable!(),
                },
                Step::Apply(spine, ty) => {
                    let wh = self.whnf(ty)?;
                    let Pi(q, domain, codomain, binder) = self.node(wh) else {
                        return Err(format!(
                            "application expects a function, found {}",
                            self.render(wh, 6)
                        )
                        .into());
                    };
                    let x = spine.arg;
                    let app = Applied {
                        spine,
                        domain,
                        codomain,
                        binder,
                    };
                    if self.node(x).composite() || matches!(self.node(x), Lam(..)) {
                        match self.begin_argument(x, domain, q, env, ann)? {
                            Argument::Cached(rest) => {
                                env = rest;
                                self.advance(app, ann, &mut prefixes)?
                            }
                            Argument::Check(input, ret) => {
                                env = input;
                                stack.push(Resume::Operand(app));
                                Step::Check(x, domain, Some(ret))
                            }
                        }
                    } else {
                        env = self.argument(x, domain, q, env, ann)?;
                        self.advance(app, ann, &mut prefixes)?
                    }
                }
                Step::Check(t, a, ret) => {
                    let target = self.begin_target(t, a, &mut env)?;
                    let t = target.term;
                    let expected = target.expected;
                    if self.node(t).composite() {
                        let compare = !self.node(t).check_only(self.node(expected));
                        stack.push(Resume::Checked(target, ret, compare));
                        if compare {
                            self.charge_synthesis()?;
                            Step::Synthesize(t)
                        } else {
                            Step::Body(t, expected)
                        }
                    } else {
                        env = self.check_body(t, target.ty, expected, env, ann)?;
                        let ty;
                        (ty, env) = self.checked(target, ret, env, ann)?;
                        Step::Done(ty)
                    }
                }
                Step::Body(t, expected) => match (self.node(t), self.node(expected)) {
                    (Pair(x, y), With(a, b)) => Step::Branches(x, y, Some((a, b))),
                    (Inj(left, x), _) => {
                        let (a, b) = self.sum_parts(expected)?;
                        Step::Check(x, if left { a } else { b }, None)
                    }
                    (Cases(x, l, r), _) => {
                        self.object_type(expected, ann)?;
                        stack.push(Resume::Cases(l, r, expected));
                        Step::Infer(x)
                    }
                    (Unpack(s, h), _) => {
                        stack.push(Resume::Unpack(h, expected));
                        Step::Infer(s)
                    }
                    (Counter(x, n), _) => {
                        let (q, dom, cod) = self.negative_product(expected)?;
                        stack.push(Resume::Counter(x, n, cod));
                        match self.begin_argument(x, dom, q, env, ann)? {
                            Argument::Cached(rest) => {
                                env = rest;
                                Step::Done(dom)
                            }
                            Argument::Check(input, ret) => {
                                env = input;
                                Step::Check(x, dom, Some(ret))
                            }
                        }
                    }
                    _ => unreachable!(),
                },
                Step::Branches(x, y, expected) => {
                    stack.push(Resume::Right(y, expected.map(|(_, b)| b), env.clone()));
                    Step::field(x, expected.map(|(a, _)| a))
                }
                Step::Done(ty) => match stack.pop() {
                    None => return Ok((ty, env)),
                    Some(Resume::Record(t)) => {
                        ann.record(t, ty);
                        Step::Done(ty)
                    }
                    Some(Resume::Checked(target, ret, compare)) => {
                        if compare {
                            self.compare_target(ty, target.expected, ann)?;
                        }
                        ann.record(target.term, target.ty);
                        let outer;
                        (outer, env) = self.checked(target, ret, env, ann)?;
                        Step::Done(outer)
                    }
                    Some(Resume::Function(spine)) => Step::Apply(spine, ty),
                    Some(Resume::Operand(app)) => self.advance(app, ann, &mut prefixes)?,
                    Some(Resume::Project(left)) => {
                        let wh = self.whnf(ty)?;
                        let With(x, y) = self.node(wh) else {
                            return Err("projection expects an additive pair".into());
                        };
                        Step::Done(if left { x } else { y })
                    }
                    Some(Resume::Right(y, expected, input)) => {
                        stack.push(Resume::Join(ty, expected.is_some(), env));
                        env = input;
                        Step::field(y, expected)
                    }
                    Some(Resume::Join(x, checked, left)) => {
                        if checked {
                            env = self.agree(left, env)?;
                            Step::Done(ty)
                        } else {
                            self.object_type(x, ann)?;
                            self.object_type(ty, ann)?;
                            env = self.agree(left, env)?;
                            Step::Done(self.push(With(x, ty)))
                        }
                    }
                    Some(Resume::Cases(l, r, expected)) => {
                        let (a, b) = self.sum_parts(ty)?;
                        let lt = self.arrow(a, expected)?;
                        let rt = self.arrow(b, expected)?;
                        Step::Branches(l, r, Some((lt, rt)))
                    }
                    Some(Resume::Unpack(h, expected)) => {
                        self.object_type(expected, ann)?;
                        let handler = self.unpack_handler(ty, expected)?;
                        Step::Check(h, handler, None)
                    }
                    Some(Resume::Counter(x, n, cod)) => {
                        let instance = self.subst(cod, x)?;
                        let negative = self.push(Not(instance));
                        Step::Check(n, negative, None)
                    }
                    Some(Resume::Cut(b)) => {
                        self.object_type(ty, ann)?;
                        let dual = self.push(Not(ty));
                        stack.push(Resume::Void);
                        Step::Check(b, dual, None)
                    }
                    Some(Resume::Void) => Step::Done(self.void),
                },
            }
        }
    }
}

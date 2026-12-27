//! Expression parser. Grouping, arguments and binders suspend only the
//! enclosing production. A flat application uses no continuation frames.
use super::{
    ident, precedence, search_symbol, zero, AtomOp, Binder, CheckError, Comma, Id, Kernel, Node,
    Parser, Qty, Telescope, TYPE,
};

// One entry per local in the current right-associated expression.
// Named binders acquire their LF names only when the body is complete.
enum PendingBinder {
    Lambda,
    Constraint(Id),
    Named(Qty, Id),
    Implicit(Qty, Id),
    Arrow(Qty, Id),
}

// The requested grammar fragment determines where to stop reducing.
// The base of a full expression separates its binders from its parent's.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Expr(usize),
    Infix(u8),
    Product,
    App,
    Atom,
}

struct Context {
    part: Part,
    // An ordinary argument can itself start a nested expression.
    function: Option<(Id, bool)>,
}

struct Domain {
    form: Telescope,
    first: bool,
    implicit: bool,
    q: Qty,
    names: Vec<(usize, String)>,
}

struct Case {
    scrutinee: Id,
    motive: Option<Id>,
    elim: Option<Id>,
    arms: Vec<Option<Id>>,
}

struct List {
    cons: Option<Id>,
    tail: Id,
    items: Vec<Id>,
}

// Resume with exactly one completed child. The cursor and the lexical
// environment stay on Parser, including on a failed parse.
enum Frame {
    Paren,
    Written(Id),
    Domain(Domain),
    Constraint,
    Left,
    Right(Id),
    Item(List),
    Tail(List),
    Negative,
    Prefix(AtomOp),
    Second(fn(Id, Id) -> Node, Id),
    Middle(fn(Id, Id, Id) -> Node, Id),
    Third(fn(Id, Id, Id) -> Node, Id, Id),
    Scrutinee,
    Motive(Id),
    Arm(Case, usize, usize),
    Binary(Id, String),
    With(Id),
    Sum(Id),
}

// Tokens drive the loop forward. A frame is suspended only after
// consuming an opener, an operator, or a binder, so live frames are
// bounded by input length. Parentheses introduce no LF depth.
enum Step {
    Head,
    Atom,
    Value(Id),
    Done(Id),
}

struct State {
    enclosing: Comma,
    here: Context,
    frames: Vec<(Context, Frame)>,
    pending: Vec<PendingBinder>,
}

impl State {
    fn comma(&self) -> Comma {
        match self.frames.last() {
            Some((_, Frame::Item(_) | Frame::Left | Frame::Domain(_) | Frame::Constraint)) => {
                Comma::Reserved
            }
            Some(_) => Comma::Free,
            None => self.enclosing,
        }
    }

    fn enter(&mut self, part: Part, frame: Frame) -> Step {
        let context = Context {
            part,
            function: None,
        };
        self.frames
            .push((std::mem::replace(&mut self.here, context), frame));
        if matches!(part, Part::Expr(_)) {
            Step::Head
        } else {
            Step::Atom
        }
    }

    fn nested(&mut self, frame: Frame) -> Step {
        self.enter(Part::Expr(self.pending.len()), frame)
    }
}

impl Parser {
    pub(super) fn expr(&mut self, k: &mut Kernel) -> Result<Id, String> {
        self.expr_until(k, Comma::Free)
    }

    pub(super) fn expr_until(&mut self, k: &mut Kernel, enclosing: Comma) -> Result<Id, String> {
        self.source_expr(k, enclosing).map_err(String::from)
    }

    pub(super) fn source_expr(
        &mut self,
        k: &mut Kernel,
        enclosing: Comma,
    ) -> Result<Id, CheckError> {
        let first = self.at;
        let mut state = State {
            enclosing,
            here: Context {
                part: Part::Expr(0),
                function: None,
            },
            frames: Vec::new(),
            pending: Vec::new(),
        };
        let mut step = Step::Head;
        loop {
            step = match step {
                Step::Head => self.expression_head(k, &mut state)?,
                Step::Atom => {
                    // Only the first source atom can report an
                    // unconditional failure. A qualified query head
                    // must already resolve in the fixed import scope.
                    // Unqualified query heads can be declared later.
                    let fixed = self.at == first
                        && self.locals.is_empty()
                        && !k.has_classes()
                        && (!self.search
                            || self.query.as_ref().is_some_and(|(head, _)| {
                                *head == first && self.peek().contains("::")
                            }));
                    self.atom(k, &mut state).map_err(|err| match err {
                        CheckError::Source(reason) if !fixed => CheckError::Other(reason),
                        other => other,
                    })?
                }
                Step::Value(x) => self.after_atom(k, &mut state, x)?,
                Step::Done(mut body) => {
                    if let Part::Expr(base) = state.here.part {
                        body = self.finish_binders(k, &mut state.pending, base, body);
                    }
                    let Some((parent, frame)) = state.frames.pop() else {
                        return Ok(body);
                    };
                    state.here = parent;
                    self.resume_expression(k, &mut state, frame, body)?
                }
            };
        }
    }

    fn expression_head(&mut self, k: &mut Kernel, state: &mut State) -> Result<Step, String> {
        k.tick()?;
        if !self.search && self.peek() == "let" && self.tokens[self.at + 1].starts_locals() {
            return Ok(Step::Done(self.local_group(
                k,
                self.at,
                false,
                state.comma(),
            )?));
        }
        if !self.search && self.eat("Π") {
            // Commit to a dotted telescope. Disable the arrow shorthand
            // after a leading group of implicit parameters.
            let implicit = self.eat("{");
            return self.parameter_group(state, Telescope::Open, false, implicit);
        }
        if !self.search
            && self.peek() == "["
            && self.ends[self.at] != 0
            && self.group_continues(self.ends[self.at], state.comma())
        {
            self.at += 1;
            return self.constraint(state);
        }
        let explicit = !self.search && self.eat("λ");
        let lambda = self.lambda_head();
        if explicit && !lambda {
            return Err("expected lambda binders followed by '=>'".into());
        }
        if self.search && lambda {
            return Err("use a typed declaration for explicit LF binders".to_string());
        }
        if let Some(form) = self.binder_head() {
            if form == Telescope::Arrow {
                self.expect("(")?;
            }
            let implicit = form == Telescope::Open && self.eat("{");
            return self.parameter_group(state, form, true, implicit);
        }
        if lambda {
            loop {
                let name = self.name()?;
                self.tokens[self.at - 1].local = Some(self.at - 1);
                self.locals.push((name, Some(self.at - 1)));
                state.pending.push(PendingBinder::Lambda);
                if self.eat("=>") {
                    return Ok(Step::Head);
                }
            }
        }
        Ok(Step::Atom)
    }

    // Groups inside one pair of braces share visibility. Their
    // domains are parsed before putting any sibling in scope.
    fn parameter_group(
        &mut self,
        state: &mut State,
        form: Telescope,
        first: bool,
        implicit: bool,
    ) -> Result<Step, String> {
        if form == Telescope::Open && !implicit && self.eat("[") {
            return self.constraint(state);
        }
        let q = if self.eat("0") {
            Qty::Zero
        } else if self.eat("1") {
            Qty::One
        } else if ident(self.peek()) {
            Qty::Many
        } else {
            return Err("expected quantity 0, 1 or a binder name".to_string());
        };
        let mut names = vec![(self.at, self.name()?)];
        while ident(self.peek()) {
            names.push((self.at, self.name()?));
        }
        self.expect(":")?;
        Ok(state.nested(Frame::Domain(Domain {
            form,
            first,
            implicit,
            q,
            names,
        })))
    }

    fn constraint(&self, state: &mut State) -> Result<Step, String> {
        if matches!(self.peek(), "]" | ",") {
            return Err("expected a class constraint".into());
        }
        Ok(state.nested(Frame::Constraint))
    }

    // Weakening can copy a constraint product or a written application.
    // Transfer each mark to exactly its corresponding node. Shared
    // subtrees keep their original IDs and need no further traversal.
    fn group_domain(&mut self, k: &mut Kernel, domain: Id, by: usize) -> Result<Id, String> {
        let shifted = k.weaken(domain, by)?;
        if domain != shifted && !self.written.is_empty() {
            let mut stack = vec![(domain, shifted)];
            while let Some((old, new)) = stack.pop() {
                if old == new {
                    continue;
                }
                k.tick()?;
                if self.written.contains(&old) {
                    self.written.insert(new);
                }
                let (mut x, mut y) = (k.node(old), k.node(new));
                let mut i = 0;
                while let (Some((left, _)), Some((right, _))) = (x.child(i), y.child(i)) {
                    stack.push((*left, *right));
                    i += 1;
                }
            }
        }
        Ok(shifted)
    }

    fn add_parameters(
        &mut self,
        k: &mut Kernel,
        state: &mut State,
        group: Domain,
        ty: Id,
    ) -> Result<Step, String> {
        let Domain {
            form,
            first,
            implicit,
            q,
            names,
        } = group;
        // The shared domain was parsed before any sibling was in scope.
        for (i, (at, name)) in names.into_iter().enumerate() {
            self.tokens[at].local = Some(at);
            self.locals.push((name, Some(at)));
            let dom = self.group_domain(k, ty, i)?;
            state.pending.push(if implicit {
                PendingBinder::Implicit(q, dom)
            } else {
                PendingBinder::Named(q, dom)
            });
        }

        self.after_group(k, state, form, first, implicit)
    }

    fn after_group(
        &mut self,
        k: &mut Kernel,
        state: &mut State,
        form: Telescope,
        first: bool,
        implicit: bool,
    ) -> Result<Step, String> {
        if implicit {
            if self.eat(",") {
                k.tick()?;
                return self.parameter_group(state, form, first, true);
            }
            self.expect("}")?;
            k.has_implicits = true;
            if first && self.eat("->") {
                return Ok(Step::Head);
            }
        }
        if self.eat(",") {
            k.tick()?;
            let implicit = form == Telescope::Open && self.eat("{");
            return self.parameter_group(state, form, false, implicit);
        }
        if form == Telescope::Open {
            if self.peek() != "." || self.tokens[self.at].is_virtual() {
                return Err("expected '.' after binder groups".into());
            }
            self.at += 1;
        } else {
            self.expect(")")?;
            self.expect("->")?;
        }
        Ok(Step::Head)
    }

    fn finish_binders(
        &mut self,
        k: &mut Kernel,
        pending: &mut Vec<PendingBinder>,
        base: usize,
        mut body: Id,
    ) -> Id {
        while pending.len() > base {
            let prefix = pending.pop().unwrap();
            let (name, _) = self.locals.pop().unwrap();
            let (q, dom, binder) = match prefix {
                PendingBinder::Lambda => {
                    body = k.lambda(name, body);
                    continue;
                }
                PendingBinder::Constraint(dom) => {
                    body = k.push(Node::Pi(Qty::Many, dom, body, Binder::Implicit));
                    self.written.insert(body);
                    continue;
                }
                PendingBinder::Named(q, dom) => (q, dom, Binder::Named(k.remember_name(name))),
                PendingBinder::Implicit(q, dom) => (q, dom, Binder::Implicit),
                PendingBinder::Arrow(q, dom) => (q, dom, Binder::Arrow),
            };
            body = k.push(Node::Pi(q, dom, body, binder));
        }
        body
    }

    // Stop at the requested precedence. Flat application is a loop
    // through Atom and Value, so ordinary arguments need no frame.
    fn after_atom(&mut self, k: &mut Kernel, state: &mut State, x: Id) -> Result<Step, String> {
        let f = if let Some((f, public)) = state.here.function.take() {
            let app = k.push(Node::App(f, x));
            if public {
                self.query.as_mut().unwrap().1.push(app);
            }
            app
        } else if state.here.part == Part::Atom {
            return Ok(Step::Done(x));
        } else {
            x
        };
        if !self.has_argument(self.at) {
            return Ok(match state.here.part {
                Part::App => Step::Done(f),
                Part::Product => self.product(state, f),
                _ => self.infix(state, f),
            });
        }
        let public = self.query.is_some() && self.tokens[self.at].public_marker;
        if public {
            self.at += 1;
            if !self.has_argument(self.at) || matches!(self.peek(), "public" | "{") {
                return Err("expected one explicit query argument after public".into());
            }
        }
        if (!self.search || self.query.is_some()) && self.eat("{") {
            return Ok(state.nested(Frame::Written(f)));
        }
        state.here.function = Some((f, public));
        Ok(Step::Atom)
    }

    fn infix(&mut self, state: &mut State, left: Id) -> Step {
        if self.search {
            let min = match state.here.part {
                Part::Infix(min) => min,
                _ => 1,
            };
            let prec = precedence(self.peek());
            if prec >= min {
                let op = self.peek().to_string();
                self.at += 1;
                let right = if prec == 7 { prec } else { prec + 1 };
                return state.enter(Part::Infix(right), Frame::Binary(left, op));
            }
            if matches!(state.here.part, Part::Infix(_)) {
                return Step::Done(left);
            }
        }
        self.product(state, left)
    }

    fn product(&mut self, state: &mut State, left: Id) -> Step {
        if self.eat("&") {
            state.enter(Part::App, Frame::With(left))
        } else if state.here.part == Part::Product {
            Step::Done(left)
        } else {
            self.sum(state, left)
        }
    }

    fn sum(&mut self, state: &mut State, left: Id) -> Step {
        if !self.search && self.eat("+") {
            return state.enter(Part::Product, Frame::Sum(left));
        }
        let q = if self.eat("-o") {
            Qty::One
        } else if self.eat("->") {
            if left == TYPE {
                Qty::Zero
            } else {
                Qty::Many
            }
        } else {
            return Step::Done(left);
        };
        self.locals.push((String::new(), None));
        state.pending.push(PendingBinder::Arrow(q, left));
        Step::Head
    }

    fn atom(&mut self, k: &mut Kernel, state: &mut State) -> Result<Step, CheckError> {
        if self.tokens[self.at].is_virtual() {
            return Err(CheckError::Source(format!(
                "expected name, found {}",
                self.tokens[self.at].describe()
            )));
        }
        if self.eat("(") {
            if self.eat(")") {
                k.has_implicits = true;
                return Ok(Step::Value(k.one));
            }
            return Ok(state.nested(Frame::Paren));
        }
        if self.eat("[") {
            let (tail, cons) = if self.search {
                (k.symbol("[]".to_string()), None)
            } else {
                let (nil, cons) = k.list_ops().ok_or("LF list literals require %use lists.")?;
                (nil, Some(cons))
            };
            if self.eat("]") {
                return Ok(Step::Value(tail));
            }
            return Ok(state.nested(Frame::Item(List {
                cons,
                tail,
                items: Vec::new(),
            })));
        }
        if self.search && self.eat("-") {
            return Ok(state.enter(Part::Infix(7), Frame::Negative));
        }
        if self.eat("<") {
            return Ok(state.nested(Frame::Left));
        }
        if self.eat("case") {
            return Ok(state.enter(Part::Atom, Frame::Scrutinee));
        }
        if let Some(op) = AtomOp::read(self.peek()) {
            if !self.search || !search_symbol(self.peek()) {
                self.at += 1;
                return Ok(state.enter(Part::Atom, Frame::Prefix(op)));
            }
        }
        Ok(Step::Value(self.leaf(k)?))
    }

    fn resume_expression(
        &mut self,
        k: &mut Kernel,
        state: &mut State,
        frame: Frame,
        x: Id,
    ) -> Result<Step, String> {
        Ok(match frame {
            Frame::Paren => {
                self.expect(")")?;
                Step::Value(x)
            }
            Frame::Written(f) => {
                self.expect("}")?;
                let app = k.push(Node::App(f, x));
                self.written.insert(app);
                Step::Value(app)
            }
            Frame::Domain(group) => self.add_parameters(k, state, group, x)?,
            Frame::Constraint => {
                // The next constraint or domain sees this slot, but no
                // spelling can resolve to an anonymous dictionary.
                self.locals.push((String::new(), None));
                state.pending.push(PendingBinder::Constraint(x));
                if self.eat(",") {
                    self.constraint(state)?
                } else {
                    self.expect("]")?;
                    k.has_implicits = true;
                    self.after_group(k, state, Telescope::Open, false, false)?
                }
            }
            Frame::Left => {
                self.expect(",")?;
                state.nested(Frame::Right(x))
            }
            Frame::Right(a) => {
                self.expect(">")?;
                Step::Value(k.push(Node::Pair(a, x)))
            }
            Frame::Item(mut list) => {
                list.items.push(x);
                if self.eat("|") {
                    state.nested(Frame::Tail(list))
                } else if self.eat("]") {
                    Step::Value(list.finish(k))
                } else {
                    self.expect(",")?;
                    state.nested(Frame::Item(list))
                }
            }
            Frame::Tail(mut list) => {
                self.expect("]")?;
                list.tail = x;
                Step::Value(list.finish(k))
            }
            Frame::Negative => {
                if let Node::Num(v) = k.node(x) {
                    // Preserve a literal as a literal for typed query replay.
                    let mut negative = zero();
                    k.pool.sub(&mut negative, v);
                    Step::Value(k.push(Node::Integer(negative)))
                } else {
                    let z = k.push(Node::Num(zero()));
                    Step::Value(Self::op(k, "-", z, x))
                }
            }
            Frame::Prefix(AtomOp::One(op)) => Step::Value(k.push(op(x))),
            Frame::Prefix(AtomOp::Two(op)) => state.enter(Part::Atom, Frame::Second(op, x)),
            Frame::Prefix(AtomOp::Three(op)) => state.enter(Part::Atom, Frame::Middle(op, x)),
            Frame::Second(op, a) => Step::Value(k.push(op(a, x))),
            Frame::Middle(op, a) => state.enter(Part::Atom, Frame::Third(op, a, x)),
            Frame::Third(op, a, b) => Step::Value(k.push(op(a, b, x))),
            Frame::Scrutinee if self.eat("return") => state.enter(Part::Atom, Frame::Motive(x)),
            Frame::Scrutinee => self.case_of(k, state, x, None)?,
            Frame::Motive(s) => self.case_of(k, state, s, Some(x))?,
            Frame::Arm(mut case, base, pos) => {
                let mut body = x;
                while self.locals.len() > base {
                    let (n, _) = self.locals.pop().unwrap();
                    body = k.lambda(if n.is_empty() { "_".to_string() } else { n }, body);
                }
                case.arms[pos] = Some(body);
                if self.tokens[self.at].is_virtual() && self.eat("|") {
                    self.arm(k, state, case)?
                } else {
                    self.finish_case(k, case)?
                }
            }
            Frame::Binary(a, op) => self.infix(state, Self::op(k, &op, a, x)),
            Frame::With(a) => self.product(state, k.push(Node::With(a, x))),
            Frame::Sum(a) => {
                let l = k.push(Node::Not(a));
                let r = k.push(Node::Not(x));
                let w = k.push(Node::With(l, r));
                self.sum(state, k.push(Node::Not(w)))
            }
        })
    }

    // Constructor spelling selects a declared eliminator. The rest of
    // the kernel sees ordinary applications, lambdas and additive pairs.
    fn case_of(
        &mut self,
        k: &mut Kernel,
        state: &mut State,
        scrutinee: Id,
        motive: Option<Id>,
    ) -> Result<Step, String> {
        self.expect("of")?;
        self.arm(
            k,
            state,
            Case {
                scrutinee,
                motive,
                elim: None,
                arms: Vec::new(),
            },
        )
    }

    fn arm(&mut self, k: &mut Kernel, state: &mut State, mut case: Case) -> Result<Step, String> {
        let label = self.reference()?;
        let name = self.resolved(label)?;
        let c = k.lookup(&name)?;
        let info = k.constructor(c)?;
        let chosen = info.cases[usize::from(case.motive.is_some())];
        if let Some(previous) = case.elim {
            if previous != chosen {
                return Err("case mixes constructors of different families".to_string());
            }
        } else {
            case.elim = Some(chosen);
            case.arms.resize(info.count, None);
        }
        if case.arms[info.position].is_some() {
            return Err(format!("duplicate case arm {}", name));
        }
        let base = self.locals.len();
        for hidden in info.implicit {
            if hidden && !self.eat("{") {
                self.locals.push((String::new(), None));
                continue;
            }
            let site = self.at;
            let n = self.name()?;
            self.tokens[site].local = Some(site);
            self.locals.push((n, Some(site)));
            if hidden {
                self.expect("}")?;
            }
        }
        self.expect("=>")?;
        Ok(state.nested(Frame::Arm(case, base, info.position)))
    }

    fn finish_case(&mut self, k: &mut Kernel, case: Case) -> Result<Step, String> {
        self.expect("end")?;
        let mut handlers = None;
        for arm in case.arms.into_iter().rev() {
            let body = arm.ok_or("non-exhaustive case".to_string())?;
            handlers = Some(match handlers {
                None => body,
                Some(t) => k.push(Node::Pair(body, t)),
            });
        }
        let mut f = case.elim.unwrap();
        if let Some(m) = case.motive {
            f = k.push(Node::App(f, m));
        }
        f = k.push(Node::App(f, case.scrutinee));
        Ok(Step::Value(k.push(Node::App(f, handlers.unwrap()))))
    }
}

impl List {
    fn finish(mut self, k: &mut Kernel) -> Id {
        if let Some(cons) = self.cons {
            while let Some(h) = self.items.pop() {
                let cell = k.push(Node::App(cons, h));
                self.tail = k.push(Node::App(cell, self.tail));
            }
            self.tail
        } else {
            Parser::list(k, self.items, self.tail)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lf::MAX_CHECK_DEPTH;

    #[test]
    fn nested_arguments_keep_their_binders_and_visibility() -> Result<(), String> {
        // Exercise the surface tree before elaboration enforces LF depth.
        let n = MAX_CHECK_DEPTH * 4;
        let text = format!("f x => {}x{}", "f (f {".repeat(n), "})".repeat(n));
        let mut parser = Parser::new(&text)?;
        let mut k = Kernel::new(2 * n + 2);
        let mut term = parser.expr(&mut k)?;
        assert!(parser.locals.is_empty() && parser.eat(".") && parser.peek().is_empty());
        assert!(k.tick().is_err());
        for _ in 0..2 {
            let Node::Lam(_, body) = k.node(term) else {
                panic!()
            };
            term = body;
        }
        for index in 0..2 * n {
            assert_eq!(parser.written.contains(&term), index % 2 == 1);
            let Node::App(f, x) = k.node(term) else {
                panic!()
            };
            assert!(matches!(k.node(f), Node::Var(1)));
            term = x;
        }
        assert!(matches!(k.node(term), Node::Var(0)));
        Ok(())
    }

    #[test]
    fn square_groups_respect_enclosing_delimiters() -> Result<(), String> {
        let mut k = Kernel::new(100_000);
        Parser::new("%use lists\nf : nat -> nat")?.run(&mut k, false)?;
        // Inspect the tree before the heterogeneous items are type checked.
        let (nil, _) = k.list_ops().unwrap();
        for (text, count) in [
            ("[[f 1], y : nat. nat]", 2),
            ("[Π[f 1], y : nat. nat]", 1),
            ("[([f 1], y : nat. nat)]", 1),
            ("[[f 1]. nat, [f 2]]", 2),
        ] {
            let mut p = Parser::new(text)?;
            let mut tail = p.expr(&mut k)?;
            for _ in 0..count {
                let Node::App(_, next) = k.node(tail) else {
                    panic!("short list in {text}");
                };
                tail = next;
            }
            assert_eq!(tail, nil, "{text}");
            assert!(p.locals.is_empty() && p.eat(".") && p.peek().is_empty());
        }
        let pair = Parser::new("<[f 1], y : nat. nat>")?.expr(&mut k)?;
        assert!(matches!(k.node(pair), Node::Pair(_, _)));
        Ok(())
    }

    #[test]
    fn let_bodies_keep_their_delimiter() -> Result<(), String> {
        let src = "%use lists
%class action a where
  step : a ⊸ a
%check <let x = 1 in let y = 2 in [x,y], [3]> : list nat & list nat
%check [let x = 1 in [x | []], [2]] : list (list nat)
%check <let x = 1 in λy => [x,y], []> : (nat ⊸ list nat) & list nat
%check [let f : [action nat], n : nat. nat = n => n in [1], [2]] : list (list nat)
inner : (x : let y = 1 in [action nat]. nat) -> nat
mixed : 0 a : type, f : let y = 1 in Π[action a], n : nat. nat, x : a. a";
        Parser::new(src)?.run(&mut Kernel::new(100_000), false)?;

        // The probe must leave the comma and the dot to the outer binder,
        // even when its domain will subsequently fail kind checking.
        let mut p = Parser::new("x : nat -> [1], y : nat. nat")?;
        assert!(matches!(p.binder_head(), Some(Telescope::Open)));
        Ok(())
    }

    #[test]
    fn grouping_does_not_add_evidence_depth() -> Result<(), String> {
        let n = MAX_CHECK_DEPTH * 8;
        let text = format!("go = {}0{}", "(".repeat(n), ")".repeat(n));
        let compile =
            |s| super::super::compile_proof(&Default::default(), "%synth go : nat", s, 100_000);
        assert_eq!(compile(&text)?, compile("go = 0")?);
        Ok(())
    }
}

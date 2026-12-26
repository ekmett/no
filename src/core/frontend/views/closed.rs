//! Only a blocked comparison asks the kernel to expose a checked
//! application. Rebuild it from the current branch, never from a previous
//! assignment or an unchecked source suggestion.
use super::{Builder, Reduction, Structure};
mod indices;
use crate::frontend::{builtin, HashMap, HeadIndex, Id, Kernel, Node, Program, Term};
use crate::lf::{INT, MAX_CHECK_DEPTH, NAT, TYPE};
use crate::number::{Digits, Pool};
use crate::scope::{visible, Scope};
pub use indices::SubjectIndices;

enum Source<'a, 'b> {
    Search(&'a Pool),
    Open(&'a Pool, Inputs),
    Pattern(HashMap<Id, Id>),
    Claim(&'a mut crate::frontend::computed::Bindings<'b>),
}

#[derive(Default)]
struct Inputs {
    scalar: bool,
    wires: Vec<Id>,
    domains: Vec<Id>,
}

struct Reader<'a, 'b> {
    source: Source<'a, 'b>,
    heap: &'a [Term],
    indices: &'a [(Id, HeadIndex)],
    scope: &'a Scope,
    open: bool,
    memo: HashMap<(Id, Option<Id>), Id>,
}
impl<'a> Reader<'a, '_> {
    fn new(
        pool: &'a Pool,
        heap: &'a [Term],
        indices: &'a [(Id, HeadIndex)],
        scope: &'a Scope,
    ) -> Self {
        Self {
            source: Source::Search(pool),
            heap,
            indices,
            scope,
            open: false,
            memo: HashMap::new(),
        }
    }

    fn neutral(&mut self, k: &mut Kernel, slot: Id) -> Id {
        let Source::Pattern(slots) = &mut self.source else {
            unreachable!()
        };
        *slots.entry(slot).or_insert_with(|| k.symbol("_".into()))
    }
    fn judgment(
        &mut self,
        k: &mut Kernel,
        shape: &[super::decision::Part],
        args: &[Id],
        off: usize,
        retained: Option<(&[bool], &[Id])>,
    ) -> Result<Option<Id>, String> {
        // Private calls have no LF declaration. Rebuild each
        // operand at the exact sort of its source comparison.
        let mut fields = Vec::new();
        for part in shape {
            k.tick()?;
            let super::decision::Part::Compare(op) = *part else {
                continue;
            };
            let Node::Pi(_, sort, _, _) = k.node(k.constant_type(op)) else {
                return Ok(None);
            };
            for _ in 0..2 {
                let Some(&arg) = args.get(fields.len()) else {
                    return Ok(None);
                };
                // For a nested injection, the unselected side has no
                // witness fields. Keep that exact part of the caller.
                if let Some((skip, supplied)) = retained {
                    // Injection arguments are positions in the whole
                    // caller, even for a suffix selected by inr.
                    let Some((&unused, &actual)) = skip.get(arg).zip(supplied.get(arg)) else {
                        return Ok(None);
                    };
                    if unused {
                        fields.push(actual);
                        continue;
                    }
                }
                let Some(field) = self.term(k, off + arg, Some(sort), 0)? else {
                    return Ok(None);
                };
                fields.push(field);
            }
        }
        super::decision::assemble(k, shape, &fields).map(Some)
    }

    fn checked(&mut self, k: &mut Kernel, id: Id) -> Result<Option<(Id, Id, Id)>, String> {
        let Some(term) = self.term(k, id, None, 0)? else {
            return Ok(None);
        };
        let Ok((ty, sort)) = k.infer_definition(term) else {
            k.check_budget()?;
            return Ok(None);
        };
        let kind = k.whnf(ty)?;
        Ok((sort == TYPE && k.rigid_head(kind).is_some()).then_some((term, ty, kind)))
    }

    // A known input can select a branch before its remaining wires
    // close. Check the whole application at arbitrary values for those
    // wires. Return the link from each local to its original wire.
    fn open_term(mut self, k: &mut Kernel, id: Id) -> Result<Option<(Id, Inputs)>, String> {
        let Source::Search(pool) = self.source else {
            unreachable!()
        };
        self.source = Source::Open(pool, Inputs::default());
        let Some(term) = self.term(k, id, None, 0)? else {
            return Ok(None);
        };
        let Source::Open(_, mut inputs) = self.source else {
            unreachable!()
        };
        // Var(0) is innermost. The local domains are closed.
        inputs.domains.reverse();
        if inputs.wires.is_empty() || k.check_local(&inputs.domains, term, None, false).is_err() {
            k.check_budget()?;
            return Ok(None);
        }
        // Arithmetic templates number their guards in wire order.
        inputs.domains.reverse();
        Ok(Some((term, inputs)))
    }

    fn private(&self, slot: Id) -> bool {
        self.indices
            .binary_search_by_key(&slot, |&(id, _)| id)
            .is_ok_and(|j| matches!(self.indices[j].1, HeadIndex::Private))
    }

    fn term(
        &mut self,
        k: &mut Kernel,
        mut i: Id,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Option<Id>, String> {
        k.tick()?;
        while let Term::Link(next) = self.heap[i] {
            k.tick()?;
            i = next;
        }
        if depth > MAX_CHECK_DEPTH {
            return Ok(None);
        }
        // The same search number can be used at either scalar sort.
        let expected = expected.map(|ty| k.whnf(ty)).transpose()?;
        if let Some(&out) = self.memo.get(&(i, expected)) {
            return Ok(Some(out));
        }
        let out = match &self.heap[i] {
            Term::Forced(info) if expected == Some(TYPE) => {
                let Some(ty) = info.resolve(k, self.scope)? else {
                    return Ok(None);
                };
                ty
            }
            Term::Dictionary(dictionary) => {
                let Some(domain) = expected else {
                    return Ok(None);
                };
                let Some(id) = dictionary.at(k, domain, self.scope)? else {
                    return Ok(None);
                };
                id
            }
            Term::Call(name, args) => {
                // A private declaration can only enter through a checked
                // field that already carries its visibility restriction.
                if !visible(self.scope, name) && !self.private(i) {
                    return Ok(None);
                }
                let Ok(mut term) = k.lookup(name) else {
                    return Ok(None);
                };
                let mut ty = k.constant_type(term);
                for &arg in args {
                    let kind = k.whnf(ty)?;
                    let Node::Pi(_, domain, rest, _) = k.node(kind) else {
                        return Ok(None);
                    };
                    let Some(x) = self.term(k, arg, Some(domain), depth + 1)? else {
                        return Ok(None);
                    };
                    term = k.push(Node::App(term, x));
                    ty = if k.fixed_under(rest, 0) {
                        rest
                    } else {
                        k.subst(rest, x)?
                    };
                }
                if let (0, Source::Open(_, inputs)) = (depth, &mut self.source) {
                    let kind = k.whnf(ty)?;
                    inputs.scalar = matches!(kind, NAT | INT);
                    if k.rigid_head(kind).is_none() {
                        return Ok(None);
                    }
                }
                if expected == Some(INT) && k.whnf(ty)? == NAT {
                    k.push(Node::App(k.of_nat, term))
                } else {
                    term
                }
            }
            Term::Num(n) | Term::Integer(n) => {
                let value = if let Source::Search(pool) | Source::Open(pool, ..) = self.source {
                    if let Digits::Pooled(words) = pool.digits(*n) {
                        for _ in words {
                            k.tick()?;
                        }
                    }
                    k.pool.import(pool, *n)
                } else {
                    *n
                };
                k.push(match expected {
                    Some(INT) => Node::Integer(value),
                    Some(NAT)
                        if !k.pool.negative(value) && matches!(self.heap[i], Term::Num(_)) =>
                    {
                        Node::Num(value)
                    }
                    _ => return Ok(None),
                })
            }
            Term::Nil(index) | Term::Cons(index, ..) => {
                let (Some(ty), Some((nil, cons))) = (expected, k.list_ops()) else {
                    return Ok(None);
                };
                let Some(elem) = k.list_element(ty) else {
                    return Ok(None);
                };
                if let Some(sort) = index.slot() {
                    let Some(actual) = self.term(k, sort, Some(TYPE), depth + 1)? else {
                        return Ok(None);
                    };
                    if !k.equal(actual, elem)? {
                        return Ok(None);
                    }
                }
                if let Term::Cons(_, h, t) = self.heap[i] {
                    let Some(x) = self.term(k, h, Some(elem), depth + 1)? else {
                        return Ok(None);
                    };
                    let Some(xs) = self.term(k, t, Some(ty), depth + 1)? else {
                        return Ok(None);
                    };
                    let ctor = k.push(Node::App(cons, elem));
                    let prefix = k.push(Node::App(ctor, x));
                    k.push(Node::App(prefix, xs))
                } else {
                    k.push(Node::App(nil, elem))
                }
            }
            Term::Free => {
                let supplied = match &mut self.source {
                    Source::Claim(b) => b.get(k, i, expected)?,
                    Source::Search(_) => None,
                    Source::Open(_, inputs) => {
                        let Some(dom) = expected.filter(|&d| k.fixed_under(d, 0)) else {
                            return Ok(None);
                        };
                        inputs.domains.push(dom);
                        inputs.wires.push(i);
                        Some(k.push(Node::Var(inputs.wires.len() - 1)))
                    }
                    Source::Pattern(_) => Some(self.neutral(k, i)),
                };
                let Some(term) = supplied else {
                    self.open = true;
                    return Ok(None);
                };
                term
            }
            _ => return Ok(None),
        };
        self.memo.insert((i, expected), out);
        Ok(Some(out))
    }
}

impl crate::frontend::Query {
    // These words already live in the verifier's source pool. No
    // private field access or discovery information is available.
    pub(in crate::frontend) fn source_operand(
        &self,
        k: &mut Kernel,
        slot: Id,
        bindings: &mut crate::frontend::computed::Bindings<'_>,
    ) -> Result<Option<(Id, bool)>, String> {
        let mut reader = Reader {
            source: Source::Claim(bindings),
            heap: self.pattern(),
            indices: &[],
            scope: &self.scope,
            open: false,
            memo: HashMap::new(),
        };
        Ok(match reader.checked(k, slot)? {
            Some((term, _, kind @ (NAT | INT))) => Some((term, kind == INT)),
            _ => None,
        })
    }
}

impl Program {
    // Named proof inputs need a checked sort, even when the operand
    // is neutral. Some(false) suspends an open elimination. None leaves
    // literals, variables and arithmetic with the ordinary guard.
    pub fn check_domain(
        &self,
        k: &mut Kernel,
        pool: &Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        guard: Id,
        left: &mut usize,
    ) -> Result<Option<bool>, String> {
        let Term::Call(name, args) = &heap[guard] else {
            return Ok(None);
        };
        if !matches!(name.as_str(), builtin::NATURAL | "$integer") {
            return Ok(None);
        }
        // A field equation may have added links to the original input.
        let Term::Link(mut arg) = heap[args[0]] else {
            return Ok(None);
        };
        if !matches!(heap[arg], Term::Call(..) | Term::Link(_)) {
            return Ok(None);
        }
        k.isolated(left, |k| {
            while let Term::Link(next) = heap[arg] {
                k.tick()?;
                arg = next;
            }
            let Term::Call(f, xs) = &heap[arg] else {
                return Ok(None);
            };
            let mut reader = Reader::new(pool, heap, indices, &self.scope);
            if let Some((_, _, kind)) = reader.checked(k, arg)? {
                if kind == NAT || (kind == INT && name == "$integer") {
                    return Ok(Some(true));
                }
            }
            Ok(
                matches!(self.view(f, xs.len()), Some(super::View::Subject { .. }))
                    .then_some(false),
            )
        })
    }

    // A closed neutral scalar can inhabit a field of a named proof.
    // Only a numeral can discharge an arithmetic demand.
    pub fn read_scalar(
        &self,
        k: &mut Kernel,
        pool: &mut Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        id: Id,
        left: &mut usize,
    ) -> Result<Option<Term>, String> {
        k.isolated(left, |k| {
            let mut reader = Reader::new(pool, heap, indices, &self.scope);
            let Some((term, _, NAT | INT)) = reader.checked(k, id)? else {
                return Ok(None);
            };
            let value = k.whnf(term)?;
            let (Node::Num(n) | Node::Integer(n)) = k.node(value) else {
                return Ok(Some(Term::Link(id)));
            };
            super::import_number(k, pool, n).map(|n| Some(Term::Num(n)))
        })
    }

    // A missing scalar projection may become an ordinary closed
    // conversion after other fields or premises instantiate its inputs.
    pub fn compare_conclusion(
        &self,
        k: &mut Kernel,
        pool: &Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        ([id, rule, off], skipped): ([Id; 3], &[bool]),
        left: &mut usize,
    ) -> Result<Option<bool>, String> {
        use crate::frontend::Argument;
        k.isolated(left, |k| {
            let mut reader = Reader::new(pool, heap, indices, &self.scope);
            let shape = match &heap[id] {
                Term::Call(name, args) => self
                    .decisions
                    .get(name)
                    .and_then(|d| d.compound.as_deref())
                    .map(|shape| (shape, args)),
                _ => None,
            };
            let goal = if let Some((shape, args)) = shape {
                let Some(goal) = reader.judgment(k, shape, args, 0, None)? else {
                    return Ok(None);
                };
                goal
            } else {
                let Some(goal) = reader.term(k, id, None, 0)? else {
                    return Ok(None);
                };
                goal
            };
            if k.check_closed(goal, TYPE, false).is_err() {
                k.check_budget()?;
                return Ok(None);
            }
            let c = &self.clauses[rule];
            // Introductions are not LF constants. Compare the original
            // goal for a pair, or just the selected dual for an injection.
            let introduction = if let Some((left, name, fields)) = c.injection() {
                let (a, b) = k.sum_parts(goal)?;
                Some((if left { a } else { b }, name, fields))
            } else {
                (c.constructor.as_deref() == Some("$pair")).then_some((
                    goal,
                    c.name.as_str(),
                    c.head.as_slice(),
                ))
            };
            if let Some((expected, name, fields)) = introduction {
                let Some(shape) = self.decisions.get(name).and_then(|d| d.compound.as_deref())
                else {
                    return Ok(None);
                };
                let supplied;
                let retained = if skipped.contains(&true) {
                    let Some(values) = super::decision::operands(k, goal)? else {
                        return Ok(None);
                    };
                    if values.len() != skipped.len() {
                        return Ok(None);
                    }
                    supplied = values;
                    Some((skipped, supplied.as_slice()))
                } else {
                    None
                };
                let Some(ty) = reader.judgment(k, shape, fields, off, retained)? else {
                    return Ok(None);
                };
                if k.check_closed(ty, TYPE, false).is_err() {
                    k.check_budget()?;
                    return Ok(None);
                }
                return k.equal(expected, ty).map(Some);
            }
            let mut ty = self
                .projections
                .get(c.identity())
                .map(|p| p.ty)
                .unwrap_or(k.constant_type(k.lookup(&c.label)?));
            for arg in &c.spine {
                k.tick()?;
                let Node::Pi(_, domain, body, _) = k.node(ty) else {
                    return Ok(None);
                };
                if k.fixed_under(body, 0) {
                    ty = body;
                    continue;
                }
                let value = match *arg {
                    Argument::Explicit(slot) | Argument::Implicit(slot) => {
                        let Some(value) = reader.term(k, off + slot, Some(domain), 0)? else {
                            return Ok(None);
                        };
                        if k.check_closed(value, domain, false).is_err() {
                            k.check_budget()?;
                            return Ok(None);
                        }
                        value
                    }
                    // An anonymous premise has no bound occurrences.
                    Argument::Decide | Argument::Premise(_) => k.symbol("_".into()),
                };
                ty = k.subst(body, value)?;
            }
            if !k.fixed_under(ty, 0) {
                return Ok(None);
            }
            k.equal(goal, ty).map(Some)
        })
    }

    // The same coverage test as for a statically known eliminator
    // applies to an eliminator revealed by the current assignments.
    pub fn selected_subject(
        &self,
        k: &mut Kernel,
        pool: &Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        id: Id,
        left: &mut usize,
    ) -> Result<Option<(Id, Id)>, String> {
        k.isolated(left, |k| {
            let reader = Reader::new(pool, heap, indices, &self.scope);
            let Some((term, Inputs { wires, .. })) = reader.open_term(k, id)? else {
                return Ok(None);
            };
            let value = k.whnf(term)?;
            Ok(k.data_subject(value)?.map(|(elim, i)| (wires[i], elim)))
        })
    }

    fn partial(
        &self,
        k: &mut Kernel,
        reader: Reader,
        id: Id,
        number: bool,
    ) -> Result<Reduction, String> {
        let Some((term, inputs)) = reader.open_term(k, id)? else {
            return Ok(Reduction::Pending);
        };
        // A scalar operand needs the original sort guards even when
        // the selected arm returns one of its inputs unchanged.
        let shape = if number {
            None
        } else {
            self.closed_value(k, term, 0)?
        };
        let Some(mut shape) = shape else {
            if !inputs.scalar {
                return Ok(Reduction::Pending);
            }
            // A selected arm may expose arithmetic instead of a data
            // constructor. Reuse the same typed ANF as a static view.
            return Ok(
                match super::Calculation::project(k, term, inputs.domains)? {
                    Some(calc) => Reduction::Arithmetic(calc, inputs.wires),
                    None => Reduction::Pending,
                },
            );
        };
        for node in &mut shape.nodes {
            k.tick()?;
            match node {
                Term::Link(i) => *i = inputs.wires[*i],
                // Preserve the original equation for a later retry
                // if a child cannot yet be lowered.
                Term::Pending => return Ok(Reduction::Pending),
                _ => (),
            }
        }
        Ok(match shape.nodes.last() {
            Some(Term::Link(i)) => Reduction::Argument(*i),
            _ => Reduction::Structure(shape),
        })
    }

    // The owner of this trial imports output words before rewind. No
    // reference to the temporary LF term can escape the conversion.
    pub(super) fn closed(
        &self,
        k: &mut Kernel,
        p: &Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        (id, other): (Id, Option<Id>),
    ) -> Result<Reduction, String> {
        let mut reader = Reader::new(p, heap, indices, &self.scope);
        let Some(other) = other else {
            return self.partial(k, reader, id, true);
        };
        if matches!(heap[id], Term::Forced(_)) {
            let Some(ty) = reader.term(k, id, Some(TYPE), 0)? else {
                return Ok(Reduction::Pending);
            };
            // A checked clause can mention the same type privately.
            // Compare its identity without looking up that spelling.
            if reader.private(other) {
                let same = matches!(&heap[other], Term::Call(name, args)
                    if args.is_empty() && !visible(&self.scope, name) && k.declaration_is(ty, name));
                return Ok(if same {
                    Reduction::Compared(true)
                } else {
                    Reduction::Pending
                });
            }
            let Some(rhs) = reader.term(k, other, Some(TYPE), 0)? else {
                return Ok(Reduction::Pending);
            };
            if k.check_closed(rhs, TYPE, false).is_err() {
                k.check_budget()?;
                return Ok(Reduction::Pending);
            }
            return k.equal(ty, rhs).map(Reduction::Compared);
        }
        let Some((term, ty, kind)) = reader.checked(k, id)? else {
            return if reader.open {
                self.partial(k, reader, id, false)
            } else {
                Ok(Reduction::Pending)
            };
        };
        // A closed comparison needs no branch allocations. If only
        // one side is closed, its rigid fields may still bind the other.
        if let Some(rhs) = reader.term(k, other, Some(kind), 0)? {
            if k.check_closed(rhs, ty, true).is_ok() {
                return k.equal(term, rhs).map(Reduction::Compared);
            }
            k.check_budget()?;
        }
        // Only a missing binding warrants decomposing the first side.
        // A failed type or visibility check cannot establish a clash.
        if !reader.open {
            return Ok(Reduction::Pending);
        }
        Ok(match self.closed_value(k, term, 0)? {
            Some(shape) => Reduction::Structure(shape),
            None => Reduction::Pending,
        })
    }

    fn closed_value(
        &self,
        k: &mut Kernel,
        term: Id,
        depth: usize,
    ) -> Result<Option<Structure>, String> {
        let mut b = Builder {
            registered: Some(self),
            ..Builder::default()
        };
        let root = b.lower(k, &self.scope, term, depth)?;
        if matches!(b.nodes[root], Term::Pending) {
            return Ok(None);
        }
        let mut private = Vec::new();
        for (i, node) in b.nodes.iter().enumerate() {
            if let Term::Call(f, _) = node {
                if !visible(&self.scope, f) {
                    private.push(i);
                }
            }
        }
        Ok(Some(Structure {
            private,
            cost: b.cost + b.nodes.len(),
            nodes: b.nodes,
        }))
    }
}

#[test]
fn comparison_borrows_only_search_steps() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    let mut parser = crate::lf_parse::Parser::new(
        "%data color : type where
          red : color
          blue : color\n\
        swap : color -> color = x => case x of
          red => blue
          blue => red\n\
        paint : nat -> color -> color",
    )?;
    parser.run(&mut k, false)?;
    let prog = parser.into_program().0;
    let mut pool = k.pool().clone();
    let heap = [
        Term::Call("blue".into(), vec![]),
        Term::Call("red".into(), vec![]),
        Term::Call("swap".into(), vec![0]),
        Term::Pending,
        Term::Num(pool.limb_mask(12)),
        // The first field imports a wide number before the second blocks.
        Term::Call("paint".into(), vec![4, 3]),
    ];
    let marks = (k.pool().mark(), pool.mark());
    let mut document = 1;
    k.isolated(&mut document, |k| {
        let start = k.push(Node::Num(crate::number::zero()));
        for (other, expected) in [(0, Some(false)), (1, Some(true)), (5, None)] {
            let mut left = 10_000;
            let result = prog.expose(k, &mut pool, &heap, &[], [2, other], &mut left)?;
            let outcome = match result {
                Reduction::Compared(v) => Some(v),
                Reduction::Pending => None,
                Reduction::Structure(_) | Reduction::Argument(_) | Reduction::Arithmetic(..) => {
                    panic!("not a pattern")
                }
            };
            assert_eq!(outcome, expected);
            let cost = 10_000 - left;
            assert!(cost > 0);
            let mut short = cost - 1;
            assert!(prog
                .expose(k, &mut pool, &heap, &[], [2, other], &mut short)
                .is_err());
            assert_eq!(short, 0);
            assert_eq!((k.pool().mark(), pool.mark()), marks);
        }
        assert_eq!(k.push(Node::Num(crate::number::zero())), start + 1);
        Ok::<_, String>(())
    })?;
    assert_eq!(document, 1);
    Ok(())
}

#[test]
fn partial_reduction_charges_and_rewinds() -> Result<(), String> {
    let mut k = Kernel::new(10_000);
    let mut parser = crate::lf_parse::Parser::new(
        "%data color : type where
          red : color
          blue : color\n\
        paint : color -> color -> color = x y => case x of
          red => red
          blue => y\n\
        calc : color -> nat -> nat = x y => case x of
          red => y
          blue => mul y y",
    )?;
    parser.run(&mut k, false)?;
    let prog = parser.into_program().0;
    let mut pool = k.pool().clone();
    let heap = [
        Term::Call("blue".into(), vec![]),
        Term::Free,
        Term::Call("paint".into(), vec![0, 1]),
    ];
    let mark = k.push(Node::Num(crate::number::zero()));
    let mut left = 10_000;
    assert!(matches!(
        prog.expose(&mut k, &mut pool, &heap, &[], [2, 0], &mut left)?,
        Reduction::Argument(1)
    ));
    let mut short = 10_000 - left - 1;
    assert!(prog
        .expose(&mut k, &mut pool, &heap, &[], [2, 0], &mut short)
        .is_err());
    assert_eq!(short, 0);
    let mut numeric = heap;
    numeric[2] = Term::Call("calc".into(), vec![0, 1]);
    let mut left = 10_000;
    assert!(matches!(
        prog.expose_at(&mut k, &mut pool, &numeric, &[], (2, None), &mut left)?,
        Reduction::Arithmetic(_, wires) if wires == [1]
    ));
    let mut short = 10_000 - left - 1;
    assert!(prog
        .expose_at(&mut k, &mut pool, &numeric, &[], (2, None), &mut short)
        .is_err());
    assert_eq!(short, 0);
    assert_eq!(k.push(Node::Num(crate::number::zero())), mark + 1);
    Ok(())
}

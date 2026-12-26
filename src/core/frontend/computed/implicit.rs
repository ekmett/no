use super::{Bindings, HashMap, Id, Kernel, Node, Term};
use crate::lf::{Binder, INT, MAX_CHECK_DEPTH, NAT};
use std::collections::BTreeMap;

// A compact answer can hide implicit fields which the LF argument
// domains determine. Gather equations across the original applications
// in one match. Only the inserted arguments can be read back. The
// ordinary operand reader still checks every argument and the result.
#[derive(Default)]
pub(super) struct Implicits {
    holes: BTreeMap<Id, Id>,
    domains: HashMap<Id, Id>,
    defaults: Vec<Id>,
    pending: BTreeMap<Id, (Id, Id)>,
}

impl Implicits {
    fn infer(k: &mut Kernel, b: &Bindings<'_>) -> Result<Self, String> {
        crate::elab::matching(k, |m| {
            let mut hints = Self::default();
            for &step in b.query.computed.formulas.values() {
                m.kernel().tick()?;
                // Definitions precede uses. A signed trailer input can
                // also force an intermediate whose value isn't known yet.
                let (out, name, args) = b.query.definition(step)?;
                let mut signed = b.query.integer_field(out);
                for &arg in args {
                    let (slot, cast) = b.query.operand(arg);
                    signed |= cast
                        || hints.domains.get(&slot) == Some(&INT)
                        || b.numbers.get(&slot).is_some_and(|v| v.signed)
                        || b.neutral.get(&slot).is_some_and(|&(_, signed)| signed);
                    if matches!(b.query.pattern()[slot], Term::Call(..)) {
                        hints.visit(m, b, slot, None, 0)?;
                    }
                }
                if crate::anf::signed_result(name, args.len(), signed) {
                    hints.domains.insert(out, INT);
                }
            }
            // A named natural can widen. Let exact equations (including
            // later indices) choose its domain before using the declared
            // natural sort as a fallback.
            for domain in std::mem::take(&mut hints.defaults) {
                m.kernel().tick()?;
                let domain = m.normal(domain, 0)?;
                if !m.kernel().fixed_under(domain, 0) {
                    m.constrain(NAT, domain, 0)?;
                }
            }
            for value in hints.holes.values_mut() {
                *value = m.finish(*value)?;
            }
            for (_, domain) in hints.pending.values_mut() {
                *domain = m.normal(*domain, 0)?;
            }
            hints.domains = HashMap::new();
            Ok(hints)
        })
    }

    fn visit(
        &mut self,
        m: &mut crate::elab::Matcher<'_>,
        b: &Bindings<'_>,
        slot: Id,
        expected: Option<Id>,
        depth: usize,
    ) -> Result<Option<Id>, String> {
        m.kernel().tick()?;
        if depth > MAX_CHECK_DEPTH {
            return Err("computed operand too deep".into());
        }
        let q = b.query;
        let mut value = None;
        let actual = match &q.pattern()[slot] {
            Term::Free => {
                if let Some(field) = b.terms.get(&slot) {
                    value = Some(field.value);
                    field.domain
                } else if q.inputs().binary_search(&slot).is_ok() {
                    // A nonnegative trailer entry by itself has no sort.
                    // Ordinary uses of a shared input must agree on one.
                    if b.numbers[&slot].signed {
                        INT
                    } else if let Some(domain) = expected {
                        *self.domains.entry(slot).or_insert(domain)
                    } else {
                        return Ok(None);
                    }
                } else if self.domains.get(&slot) == Some(&INT) {
                    // ANF temporaries retain the operation's sort, even
                    // when its integer result happens to be nonnegative.
                    INT
                } else {
                    return Ok(None);
                }
            }
            Term::Num(n) => {
                return Ok(match expected.map(|ty| m.normal(ty, 0)).transpose()? {
                    Some(NAT) => Some(m.kernel().push(Node::Num(*n))),
                    Some(INT) => Some(m.kernel().push(Node::Integer(*n))),
                    _ => None,
                });
            }
            Term::Integer(n) => {
                value = Some(m.kernel().push(Node::Integer(*n)));
                INT
            }
            Term::Call(name, args) if q.in_scope(name) => {
                let head = m.kernel().lookup(name)?;
                let mut ty = m.kernel().constant_type(head);
                value = Some(head);
                for (pos, &arg) in args.iter().enumerate() {
                    m.kernel().tick()?;
                    let shape = m.normal(ty, 0)?;
                    let Node::Pi(_, domain, rest, binder) = m.kernel().node(shape) else {
                        return Err("wrong computed operand arity".into());
                    };
                    // Query::expand appends fresh slots after the ANF
                    // source. An exhibited argument already has a binding.
                    let x = if q.inserted_implicit(arg) && !b.terms.contains_key(&arg) {
                        if binder != Binder::Implicit {
                            return Err("expected an implicit parameter".into());
                        }
                        let hole = self
                            .holes
                            .entry(arg)
                            .or_insert_with(|| m.fresh(head, pos + 1, 0));
                        Some(*hole)
                    } else {
                        self.visit(m, b, arg, Some(domain), depth + 1)?
                    };
                    // A prior arithmetic wire may only acquire its value
                    // later in replay. A rigid marker prevents the index
                    // equation from assigning that value itself.
                    let dependent = !m.kernel().fixed_under(rest, 0);
                    let x = if dependent
                        && x.is_none()
                        && matches!(q.pattern()[arg], Term::Free)
                        && arg < q.nodes.len()
                    {
                        let marker = m.kernel().symbol("_".into());
                        self.pending.insert(marker, (arg, domain));
                        Some(marker)
                    } else {
                        x
                    };
                    value = value.zip(x).map(|(f, x)| m.kernel().push(Node::App(f, x)));
                    ty = if dependent {
                        let x = x.unwrap_or_else(|| m.fresh(head, pos + 1, 0));
                        m.kernel().subst(rest, x)?
                    } else {
                        rest
                    };
                }
                ty
            }
            Term::Cons(_, h, t) => {
                let family = m.kernel().list_family().ok_or("expected a list")?;
                let element = m.fresh(family, 1, 0);
                let list = m.kernel().push(Node::App(family, element));
                self.visit(m, b, *h, Some(element), depth + 1)?;
                self.visit(m, b, *t, Some(list), depth + 1)?;
                list
            }
            _ => return Ok(None),
        };
        if let Some(domain) = expected {
            if !(m.kernel().fixed_under(actual, 0) && m.kernel().fixed_under(domain, 0)) {
                // Matching only proposes substitutions. Conversion and
                // any natural widening are checked on the rebuilt spine.
                if matches!(q.pattern()[slot], Term::Call(..)) && m.normal(actual, 0)? == NAT {
                    self.defaults.push(domain);
                } else {
                    m.constrain(actual, domain, 0)?;
                }
            }
        }
        Ok(value)
    }
}

impl Bindings<'_> {
    // Only demanded by compact answers. Each marker is a reference to
    // an earlier source slot, strictly below the inserted parameters.
    pub(super) fn implicit(&mut self, k: &mut Kernel, id: Id) -> Result<Option<Id>, String> {
        if self.inferred.is_none() {
            self.inferred = Some(Box::new(Implicits::infer(k, self)?));
        }
        let Some(hints) = &self.inferred else {
            return Ok(None);
        };
        let Some(&term) = hints.holes.get(&id) else {
            return Ok(None);
        };
        if k.fixed_under(term, 0) {
            return Ok(Some(term));
        }
        let mut refs = Vec::new();
        if crate::elab::any_symbol(k, term, &mut |symbol| {
            if let Some(&(slot, domain)) = hints.pending.get(&symbol) {
                refs.push((symbol, slot, domain));
                false
            } else {
                true
            }
        })? {
            return Ok(None);
        }
        let mut values = Vec::new();
        for (symbol, slot, domain) in refs {
            let domain = k.whnf(domain)?;
            let Some(value) = self.get(k, slot, Some(domain))? else {
                return Ok(None);
            };
            values.push((symbol, value));
        }
        crate::elab::instantiate_domain(k, term, &values).map(Some)
    }
}

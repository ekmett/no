//! Refine a selected nullary constructor against all domains of the
//! original wire. Only the branch owns the bindings and the retry.
use super::{Reader, Source, Structure};
use crate::frontend::{
    DomainCheck, HashMap, HeadIndex, Id, Kernel, ListIndex, Node, Program, Query, Site, Term, View,
};
use crate::lf::{INT, NAT, TYPE};
use crate::number::Pool;
use std::collections::HashSet;

pub enum SubjectIndices {
    Checked(bool),
    Pending,
    Bind(Vec<(Id, Structure, Option<HeadIndex>)>),
}

fn application_domains(
    k: &mut Kernel,
    reader: &mut Reader<'_, '_>,
    (head, args): (Id, &[Id]),
    sites: &[(usize, usize)],
    mut refine: Option<&mut Vec<Option<Id>>>,
    domains: &mut Vec<Id>,
) -> Result<bool, String> {
    let Some(&(last, _)) = sites.last() else {
        return Ok(true);
    };
    if last >= args.len() {
        return Ok(false);
    }
    let mut ty = k.constant_type(head);
    let mut slots = sites.iter().peekable();
    for (i, &arg) in args[..=last].iter().enumerate() {
        let kind = k.whnf(ty)?;
        let Node::Pi(_, domain, body, _) = k.node(kind) else {
            return Ok(false);
        };
        while let Some(&(_, layers)) = slots.next_if(|(slot, _)| *slot == i) {
            let mut ty = domain;
            for _ in 0..layers {
                let list = k.whnf(ty)?;
                let Some(elem) = k.list_element(list) else {
                    return Ok(false);
                };
                ty = elem;
            }
            domains.push(ty);
        }
        if i == last {
            break;
        }
        if k.fixed_under(body, 0) {
            ty = body;
            continue;
        }
        reader.open = false;
        let fixed = k.fixed_under(domain, 0);
        let value = match reader.term(k, arg, Some(domain), 0)? {
            Some(t) if fixed || matches!(reader.source, Source::Pattern(_)) => t,
            _ if matches!(reader.source, Source::Pattern(_)) => {
                // An earlier value such as [X] at an unknown element
                // type can still leave the next domain fully exposed.
                reader.neutral(k, arg)
            }
            // Even a closed argument can require a coercion once
            // an earlier type argument is known. Do not compare
            // that syntax until rechecking at its actual domain.
            _ if reader.open || !fixed => {
                let Some(coordinates) = refine.as_deref_mut() else {
                    return Ok(false);
                };
                let placeholder = k.push(Node::Var(coordinates.len()));
                coordinates.push(reader.open.then_some(arg));
                placeholder
            }
            _ => return Ok(false),
        };
        ty = k.subst(body, value)?;
    }
    Ok(true)
}

fn site_domains(
    k: &mut Kernel,
    reader: &mut Reader<'_, '_>,
    sites: &[Site],
) -> Result<Option<Vec<Id>>, String> {
    let symbolic = matches!(reader.source, Source::Pattern(_));
    let mut locations = Vec::new();
    let mut domains = Vec::new();
    for group in sites.chunk_by(|a, b| a.parent == b.parent) {
        let mut call = &reader.heap[group[0].parent];
        if let Term::Nil(ListIndex::Written { call: i, .. })
        | Term::Cons(ListIndex::Written { call: i, .. }, ..) = call
        {
            call = &reader.heap[*i];
        }
        let Term::Call(name, args) = call else {
            return Ok(None);
        };
        let Ok(head) = k.lookup(name) else {
            return Ok(None);
        };
        locations.clear();
        for site in group {
            k.tick()?;
            locations.push((site.position, if symbolic { 0 } else { site.layers }));
        }
        if !application_domains(k, reader, (head, args), &locations, None, &mut domains)? {
            return Ok(None);
        }
    }
    Ok(Some(domains))
}

impl Query {
    // Use the same aligned spines before search. A fresh neutral per
    // source slot keeps shared parameters equal without identifying two
    // distinct parameters that happen to agree in one branch.
    pub(in crate::frontend) fn pattern_domains(
        &self,
        k: &mut Kernel,
        sites: &[Site],
    ) -> Result<Option<Vec<Id>>, String> {
        let mut reader = Reader {
            source: Source::Pattern(HashMap::new()),
            heap: self.pattern(),
            indices: &[],
            scope: &self.scope,
            open: false,
            memo: HashMap::new(),
        };
        site_domains(k, &mut reader, sites)
    }

    pub(in crate::frontend) fn shared_domains(
        &self,
        k: &mut Kernel,
        sites: &[Site],
    ) -> Result<bool, String> {
        let Some(domains) = self.pattern_domains(k, sites)? else {
            return Ok(false);
        };
        // Each occurrence gives one equation for the variable's type.
        // If a bracket layer is visible at only one site, the type on
        // the other side must carry a matching list constructor.
        let mut first = HashMap::new();
        let mut equations = Vec::new();
        for (site, ty) in sites.iter().zip(domains) {
            let (mut a, n) = *first.entry(site.variable).or_insert((ty, site.layers));
            let mut b = ty;
            if n != site.layers {
                let Some(list) = k.list_family() else {
                    return Ok(false);
                };
                let add = if n > site.layers { &mut b } else { &mut a };
                for _ in 0..n.abs_diff(site.layers) {
                    k.tick()?;
                    *add = k.push(Node::App(list, *add));
                }
            }
            if a != b {
                equations.push((a, b));
            }
        }
        let mut forced = HashMap::new();
        let mut fixed = Vec::new();
        let mut selected = Vec::new();
        let mut symbols = std::collections::BTreeSet::new();
        while let Some((a, b)) = equations.pop() {
            if k.equal(a, b)? {
                continue;
            }
            let (mut a, mut b) = (k.whnf(a)?, k.whnf(b)?);
            // Only the same rigid family allows component equations.
            // In particular, never invert an unresolved computation.
            if let Some(head) = k
                .rigid_head(a)
                .filter(|&f| f != k.of_nat && Some(f) == k.rigid_head(b))
            {
                while let (Node::App(f, x), Node::App(g, y)) = (k.node(a), k.node(b)) {
                    k.tick()?;
                    equations.push((x, y));
                    (a, b) = (f, g);
                }
                if a != head || b != head {
                    return Ok(false);
                }
                continue;
            }
            for (marker, value) in [(a, b), (b, a)] {
                if matches!(k.node(marker), Node::Symbol(_)) && k.fixed_under(value, 0) {
                    forced.insert(marker, value);
                }
            }
            // A syntactic dependency can be erased. Retain only symbols
            // whose fresh renaming changes the term by LF conversion.
            let slot = fixed.len() + selected.len();
            for ty in [a, b] {
                let mut support = Vec::new();
                if !k.fixed_under(ty, 0) {
                    symbols.clear();
                    crate::elab::any_symbol(k, ty, &mut |symbol| {
                        symbols.insert(symbol);
                        false
                    })?;
                    for &symbol in &symbols {
                        let fresh = k.symbol("_".into());
                        let other = crate::elab::instantiate_domain(k, ty, &[(symbol, fresh)])?;
                        if !k.equal(ty, other)? {
                            support.push(symbol);
                        }
                    }
                }
                if support.is_empty() {
                    fixed.push((slot, ty));
                } else {
                    selected.push((slot, ty, support));
                }
            }
        }
        // A closed requirement at one site can determine a residual
        // computation at another. Substitute only in this source trial.
        // Actual assignments must still satisfy both original types.
        if !forced.is_empty() {
            for (slot, ty, support) in &selected {
                if matches!(k.node(*ty), Node::Symbol(_)) {
                    continue;
                }
                let values = support
                    .iter()
                    .map(|s| forced.get(s).map(|&value| (*s, value)))
                    .collect::<Option<Vec<_>>>();
                if let Some(values) = values {
                    fixed.push((*slot, crate::elab::instantiate_domain(k, *ty, &values)?));
                }
            }
        }
        if selected.is_empty() || fixed.len() < 2 {
            return Ok(!selected.is_empty());
        }
        // When all fixed uses agree, no equality of open domains can
        // make them contradictory. Actual choices still need checking.
        let mut uniform = true;
        for &(_, ty) in &fixed[1..] {
            if !k.equal(fixed[0].1, ty)? {
                uniform = false;
                break;
            }
        }
        if uniform {
            return Ok(true);
        }

        // Equal open indices share their fixed requirements. Their
        // live symbols only narrow the set of comparisons.
        fn root(links: &mut HashMap<Id, Id>, mut id: Id) -> Id {
            while let Some(&next) = links.get(&id) {
                if let Some(&parent) = links.get(&next) {
                    links.insert(id, parent);
                }
                id = next;
            }
            id
        }
        let mut links = HashMap::new();
        let mut classes = HashMap::<_, Vec<(Id, Id)>>::new();
        'next: for (slot, ty, support) in selected {
            let bucket = classes.entry(support).or_default();
            for &(old, variable) in bucket.iter() {
                if k.equal(old, ty)? {
                    let a = root(&mut links, variable);
                    let b = root(&mut links, slot);
                    if a != b {
                        links.insert(a, b);
                    }
                    continue 'next;
                }
            }
            bucket.push((ty, slot));
        }
        let mut required = HashMap::new();
        for (slot, ty) in fixed {
            if let Some(old) = required.insert(root(&mut links, slot), ty) {
                if !k.equal(ty, old)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

impl Program {
    // Reconstruct each affected telescope once, after argument alignment.
    // Domain syntax is taken from checked declarations, including private
    // dependencies. No search wire needs to own a copy of it.
    pub fn selected_domain(
        &self,
        k: &mut Kernel,
        p: &Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        (query, check): (&Query, usize),
        left: &mut usize,
    ) -> Result<Option<bool>, String> {
        k.isolated(left, |k| {
            let mut reader = Reader::new(p, heap, indices, &self.scope);
            let requirement = &query.domains[check];
            let sites = match requirement {
                DomainCheck::Shared(sites) | DomainCheck::Operands(sites) => sites,
            };
            let Some(domains) = site_domains(k, &mut reader, sites)? else {
                return Ok(None);
            };
            let mut observed = HashMap::new();
            for (site, ty) in sites.iter().zip(domains) {
                if k.check_closed(ty, TYPE, false).is_err() {
                    k.check_budget()?;
                    return Ok(None);
                }
                let other = match requirement {
                    DomainCheck::Shared(_) => observed.insert(site.variable, ty),
                    DomainCheck::Operands(_) => {
                        let Some((_, actual, _)) = reader.checked(k, site.variable)? else {
                            return Ok(None);
                        };
                        Some(actual)
                    }
                };
                if let Some(old) = other {
                    if !k.equal(old, ty)? {
                        let a = k.whnf(old)?;
                        let b = k.whnf(ty)?;
                        return Ok(k.rigid_head(a).and(k.rigid_head(b)).map(|_| false));
                    }
                }
            }
            Ok(Some(true))
        })
    }

    // A free subject may occupy several typed positions. Collect them
    // before committing the candidate, including paths through lists.
    fn subject_domains(
        &self,
        k: &mut Kernel,
        reader: &mut Reader<'_, '_>,
        wire: Id,
        refine: bool,
        coordinates: &mut Vec<Option<Id>>,
        computed: &mut HashSet<Id>,
    ) -> Result<Option<Vec<Id>>, String> {
        let mut domains = Vec::new();
        let mut work = Vec::new();
        let mut visited = HashSet::new();
        let mut sites = Vec::new();
        for node in reader.heap {
            k.tick()?;
            if let Term::Define(out, _) | Term::Calculate(out, _) = node {
                computed.insert(*out);
                continue;
            }
            let Term::Call(name, args) = node else {
                continue;
            };
            sites.clear();
            for (pos, &arg) in args.iter().enumerate() {
                visited.clear();
                work.push((arg, 0));
                while let Some((id, layers)) = work.pop() {
                    k.tick()?;
                    if !visited.insert((id, layers)) {
                        continue;
                    }
                    if id == wire {
                        sites.push((pos, layers));
                        continue;
                    }
                    match &reader.heap[id] {
                        Term::Link(x) => work.push((*x, layers)),
                        Term::Call(name, xs) => {
                            if let Some(View::Argument(i)) = self.view(name, xs.len()) {
                                work.push((xs[*i], layers));
                            }
                        }
                        Term::Cons(_, x, xs) => work.extend([(*xs, layers), (*x, layers + 1)]),
                        _ => (),
                    }
                }
            }
            if sites.is_empty() {
                continue;
            }
            let Ok(head) = k.lookup(name) else { continue };
            if !application_domains(
                k,
                reader,
                (head, args),
                &sites,
                refine.then_some(&mut *coordinates),
                &mut domains,
            )? {
                return Ok(None);
            }
        }
        Ok((!domains.is_empty()).then_some(domains))
    }

    pub fn subject_indices(
        &self,
        k: &mut Kernel,
        p: &mut Pool,
        heap: &[Term],
        indices: &[(Id, HeadIndex)],
        (wire, rule, refine): (Id, usize, bool),
        left: &mut usize,
    ) -> Result<SubjectIndices, String> {
        k.isolated(left, |k| {
            let mut reader = Reader::new(p, heap, indices, &self.scope);
            let mut coordinates = Vec::new();
            let mut computed = HashSet::new();
            let Some(domains) = self.subject_domains(
                k,
                &mut reader,
                wire,
                refine,
                &mut coordinates,
                &mut computed,
            )?
            else {
                return Ok(SubjectIndices::Pending);
            };
            let Some(ctor) = self.clauses[rule].constructor.as_ref() else {
                return Ok(SubjectIndices::Pending);
            };
            let actual = k.constant_type(k.lookup(ctor)?);
            let mut todo = Vec::new();
            for domain in domains {
                if k.fixed_under(domain, 0) && k.check_closed(domain, TYPE, false).is_err() {
                    k.check_budget()?;
                    return Ok(SubjectIndices::Pending);
                }
                todo.push((domain, actual));
            }
            // As in input coverage, only a rigid disagreement can exclude
            // a constructor. Compare closed subterms by LF conversion.

            let mut known = HashMap::<_, usize>::new();
            let mut equations = Vec::<(Id, Vec<Id>)>::new();
            let mut blocked = false;
            while let Some((goal, value)) = todo.pop() {
                let mut goal = k.whnf(goal)?;
                if k.fixed_under(goal, 0) {
                    if !k.equal(goal, value)? {
                        return Ok(SubjectIndices::Checked(false));
                    }
                    continue;
                }
                if let Node::Var(i) = k.node(goal) {
                    let Some(wire) = coordinates[i] else {
                        blocked = true;
                        continue;
                    };
                    // Only a free input denotes one LF variable. ANF can share
                    // an expression at coordinates of different scalar sorts.
                    let key = (
                        wire,
                        (!matches!(heap[wire], Term::Free) || computed.contains(&wire))
                            .then_some(i),
                    );
                    if let Some(&at) = known.get(&key) {
                        let spellings = &mut equations[at].1;
                        if !k.equal(spellings[0], value)? {
                            return Ok(SubjectIndices::Checked(false));
                        }
                        spellings.push(value);
                    } else {
                        known.insert(key, equations.len());
                        equations.push((wire, vec![value]));
                    }
                    continue;
                }
                let mut value = k.whnf(value)?;
                let (Some(a), Some(b)) = (k.rigid_head(goal), k.rigid_head(value)) else {
                    blocked = true;
                    continue;
                };
                if a != b {
                    return Ok(SubjectIndices::Checked(false));
                }
                while let (Node::App(f, x), Node::App(g, y)) = (k.node(goal), k.node(value)) {
                    k.tick()?;
                    todo.push((x, y));
                    goal = f;
                    value = g;
                }
                if goal != value {
                    return Ok(SubjectIndices::Checked(false));
                }
            }
            if equations.is_empty() {
                return Ok(if blocked {
                    SubjectIndices::Pending
                } else {
                    SubjectIndices::Checked(true)
                });
            }
            let mut rows = Vec::new();
            for (slot, spellings) in equations {
                // Equal indices can expose different public names. Try the
                // spellings actually supplied by this declaration in order.
                let mut selected = None;
                for value in spellings {
                    let Some(shape) = self.closed_value(k, value, 1)? else {
                        continue;
                    };
                    if shape.private.is_empty()
                        && !shape.nodes.iter().any(|t| matches!(t, Term::Pending))
                    {
                        selected = Some((value, shape));
                        break;
                    }
                    selected.get_or_insert((value, shape));
                }
                let Some((value, mut shape)) = selected else {
                    return Ok(SubjectIndices::Pending);
                };
                for node in &mut shape.nodes {
                    match node {
                        Term::Num(n) | Term::Integer(n) => {
                            *n = super::super::import_number(k, p, *n)?
                        }
                        Term::Link(_) => return Ok(SubjectIndices::Pending),
                        _ => (),
                    }
                }
                // A constructor can determine the domain selector of
                // a shared arithmetic expression as well as its value.
                let sort = match k.whnf(value)? {
                    NAT => Some(HeadIndex::NatType),
                    INT => Some(HeadIndex::IntType),
                    _ => None,
                };
                rows.push((slot, shape, sort));
            }
            Ok(SubjectIndices::Bind(rows))
        })
    }
}

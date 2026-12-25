//! Incremental hidden-single queries, scoped to a single relational run.
//! A cell's answer is its domain restricted to the values this group can
//! observe. Editing a redundant bound leaves the change revision intact.
use super::{Domain, Domains, Id, Pool, Word};
use std::collections::HashMap;

struct Cell {
    input: Domain,
    allowed: u64,
    verified: usize,
    changed: usize,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Support {
    Stable,
    Missing,
    Forced(Id, usize),
}
struct Group {
    // Two supports for every unoccupied value suffice for Stable.
    // A missing or unique support depends on the entire sequence.
    reads: Vec<Id>,
    used: u64,
    verified: usize,
    answer: Support,
}

#[derive(Default)]
pub(super) struct Db {
    revision: usize,
    cells: HashMap<(Id, usize), Cell>,
    groups: HashMap<(Id, usize), Group>,
    pub hits: usize,
    pub checked: usize,
    pub backdated: usize,
}
fn flag(value: usize) -> u64 {
    1u64 << (value - 1)
}
impl Db {
    pub fn advance(&mut self) {
        self.revision += 1;
        if self.cells.len() + self.groups.len() > 32768 {
            self.cells.clear();
            self.groups.clear();
        }
    }
    fn cell(&mut self, id: Id, size: usize, domain: &Domain, p: &Pool) -> usize {
        let now = self.revision;
        let key = (id, size);
        if let Some(old) = self.cells.get_mut(&key) {
            if old.verified == now || old.input == *domain {
                old.verified = now;
                return old.changed;
            }
        }
        let mut allowed = 0;
        for v in 1..=size {
            if domain.allows(p, Word::small(v)) {
                allowed |= flag(v);
            }
        }
        let changed = match self.cells.get(&key) {
            Some(old) if old.allowed == allowed => {
                self.backdated += 1;
                old.changed
            }
            _ => now,
        };
        self.cells.insert(
            key,
            Cell {
                input: domain.clone(),
                allowed,
                verified: now,
                changed,
            },
        );
        changed
    }
    pub fn support(
        &mut self,
        goal: Id,
        free: &[Id],
        occupied: &[usize],
        size: usize,
        bounds: &Domains,
        p: &Pool,
    ) -> Support {
        let key = (goal, size);
        let mut used = 0;
        for &v in occupied {
            if (1..=size).contains(&v) {
                used |= flag(v);
            }
        }
        let mut validated = 0;
        if let Some(old) = self.groups.get(&key) {
            let (n, since, answer) = (old.reads.len(), old.verified, old.answer);
            if old.used == used
                && (answer == Support::Stable || free.len() == n)
                && free.starts_with(&old.reads)
                && free[..n].iter().all(|&id| {
                    validated += 1;
                    self.cell(id, size, &bounds[&id], p) <= since
                })
            {
                self.hits += 1;
                return answer;
            }
        }
        self.checked += 1;
        // 'pending' holds exactly the values with fewer than two
        // supports in the prefix. Appending cells can only remove bits.
        let mut pending = (u64::MAX >> (64 - size)) & !used;
        let mut once = 0;
        let mut count = 0;
        for &id in free {
            if pending == 0 {
                break;
            }
            if count >= validated {
                self.cell(id, size, &bounds[&id], p);
            }
            let mask = self.cells[&(id, size)].allowed;
            pending &= !(once & mask);
            once |= mask;
            count += 1;
        }
        let answer = if pending == 0 {
            Support::Stable
        } else {
            let value = 1 + pending.trailing_zeros() as usize;
            if once & flag(value) == 0 {
                Support::Missing
            } else {
                let id = free
                    .iter()
                    .copied()
                    .find(|&id| self.cells[&(id, size)].allowed & flag(value) != 0)
                    .unwrap();
                Support::Forced(id, value)
            }
        };
        self.groups.insert(
            key,
            Group {
                reads: free[..count].to_vec(),
                used,
                verified: self.revision,
                answer,
            },
        );
        answer
    }
}

#[test]
fn backdate_and_change_dependencies() {
    let mut db = Db::default();
    let p = Pool::new();
    let mut domains = Domains::new();
    for i in 0..3 {
        let d = domains.entry(i).or_default();
        d.lower(&p, Word::small(1));
        d.upper(&p, Word::small(2));
    }
    db.advance();
    assert_eq!(
        db.support(7, &[0, 1], &[], 2, &domains, &p),
        Support::Stable
    );
    domains.get_mut(&0).unwrap().exclude(&[Word::small(9)]);
    db.advance();
    assert_eq!(
        db.support(7, &[0, 1], &[], 2, &domains, &p),
        Support::Stable
    );
    assert_eq!((db.hits, db.backdated), (1, 1));
    domains.get_mut(&0).unwrap().exclude(&[Word::small(2)]);
    db.advance();
    assert_eq!(
        db.support(7, &[0, 1], &[], 2, &domains, &p),
        Support::Forced(1, 2)
    );
    db.advance();
    assert_eq!(
        db.support(7, &[0, 2], &[], 2, &domains, &p),
        Support::Forced(2, 2)
    );
    domains.get_mut(&1).unwrap().upper(&p, Word::small(1));
    db.advance();
    assert_eq!(
        db.support(7, &[0, 2], &[], 2, &domains, &p),
        Support::Forced(2, 2)
    );
    assert_eq!(db.hits, 2);
}

#[test]
fn stable_support_reads_only_a_sufficient_prefix() {
    let mut db = Db::default();
    let p = Pool::new();
    let mut domains: Domains = (0..66).map(|id| (id, Domain::default())).collect();
    let mut cells: Vec<_> = (0..64).collect();
    let mut query = |domains: &Domains, cells: &[Id], expected, max_reads| {
        db.advance();
        assert_eq!(db.support(7, cells, &[], 64, domains, &p), expected);
        let reads = db
            .cells
            .values()
            .filter(|c| c.verified == db.revision)
            .count();
        assert!(
            reads <= max_reads,
            "read {reads} cells, expected at most {max_reads}"
        );
    };
    query(&domains, &cells, Support::Stable, 2);
    // The two witnesses for 64 now include the third cell. A changed
    // membership beyond the witnesses cannot affect this answer.
    domains.get_mut(&0).unwrap().exclude(&[Word::small(64)]);
    query(&domains, &cells, Support::Stable, 3);
    cells[63] = 65;
    query(&domains, &cells, Support::Stable, 3);
    // Lose that third support and every remaining one. Validating only the
    // original pair would wrongly report stability.
    for id in 2..66 {
        domains.get_mut(&id).unwrap().exclude(&[Word::small(64)]);
    }
    query(&domains, &cells, Support::Forced(1, 64), 64);
    domains.get_mut(&1).unwrap().exclude(&[Word::small(64)]);
    query(&domains, &cells, Support::Missing, 64);
    domains.insert(0, Domain::default());
    domains.insert(1, Domain::default());
    query(&domains, &cells, Support::Stable, 2);
}

#[test]
fn ordered_support_refreshes_shared_dependencies() {
    use super::{Constraints, Permutation};
    let mut db = Db::default();
    let p = Pool::new();
    let group = |goal, free| Permutation {
        goal,
        free,
        size: 3,
        used: vec![],
    };
    let mut c = Constraints {
        bounds: (0..5).map(|id| (id, Domain::default())).collect(),
        groups: vec![group(7, vec![0, 1, 2]), group(8, vec![1, 3, 4])],
        ..Constraints::default()
    };
    let mut check = |c: &Constraints, expected| {
        assert_eq!(c.support(&p, None), expected);
        assert_eq!(c.support(&p, Some(&mut db)), expected);
    };
    check(&c, Support::Stable);
    // Both groups must now consult their third cell to support 3.
    c.bounds.get_mut(&1).unwrap().exclude(&[Word::small(3)]);
    check(&c, Support::Stable);
    for id in [2, 4] {
        c.bounds.get_mut(&id).unwrap().exclude(&[Word::small(3)]);
    }
    // The second group was skipped at the first forced move. Put it
    // first without changing any bounds and observe its new dependency.
    check(&c, Support::Forced(0, 3));
    c.groups.reverse();
    check(&c, Support::Forced(3, 3));
}

#[test]
fn incremental_support_agrees_with_counting() {
    let mut db = Db::default();
    let p = Pool::new();
    // All domain subsets for three cells. Reuse one goal through edits,
    // aliases, and changing membership. The first unoccupied value with
    // fewer than two supports wins, including a forced value before a gap.
    for bits in 0..512 {
        let mut bounds = Domains::new();
        for id in 0..3 {
            let domain = bounds.entry(id).or_default();
            for value in 1..=3 {
                if bits & (1 << (3 * id + value - 1)) == 0 {
                    domain.exclude(&[Word::small(value)]);
                }
            }
        }
        db.advance();
        for (free, used) in [
            (&[0, 1, 2][..], &[][..]),
            (&[0, 1, 0], &[]),
            (&[2, 1, 0], &[]),
            (&[2, 1], &[1]),
            (&[2, 1], &[2]),
        ] {
            let mut expected = Support::Stable;
            for v in 1..=3 {
                if used.contains(&v) {
                    continue;
                }
                let mut choices = free
                    .iter()
                    .filter(|&&id| bounds[&id].allows(&p, Word::small(v)));
                expected = match (choices.next(), choices.next()) {
                    (None, _) => Support::Missing,
                    (Some(&i), None) => Support::Forced(i, v),
                    _ => continue,
                };
                break;
            }
            assert_eq!(db.support(7, free, used, 3, &bounds, &p), expected);
        }
    }
}

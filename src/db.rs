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
    free: Vec<Id>,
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
        let mut changed = 0;
        for &id in free {
            changed = changed.max(self.cell(id, size, &bounds[&id], p));
        }
        if let Some(old) = self.groups.get_mut(&key) {
            if old.free == free && old.used == used && old.verified >= changed {
                old.verified = self.revision;
                self.hits += 1;
                return old.answer;
            }
        }
        self.checked += 1;
        let mut once = 0;
        let mut twice = 0;
        for &id in free {
            let mask = self.cells[&(id, size)].allowed;
            twice |= once & mask;
            once |= mask;
        }
        let universe = u64::MAX >> (64 - size);
        let interesting = universe & !(used | twice);
        let answer = if interesting == 0 {
            Support::Stable
        } else {
            let value = 1 + interesting.trailing_zeros() as usize;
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
                free: free.to_vec(),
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

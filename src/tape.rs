// Each ID refers to an entire column. All values share a per-model integer
// pool. None represents an undefined cell. Every address is one-based.
use crate::number::{one, zero, Pool, Word};

type Lane = Option<Word>;
type Column = Vec<Lane>;

struct Tokens<'a> {
    words: Vec<&'a str>,
    cursor: usize,
}
impl<'a> Tokens<'a> {
    fn word(&mut self) -> &'a str {
        let w = self.words[self.cursor];
        self.cursor += 1;
        w
    }
    fn count(&mut self) -> usize {
        self.word().parse::<usize>().unwrap()
    }
    fn refs(&mut self, n: usize) -> Vec<usize> {
        let mut ids = Vec::new();
        for _ in 0..n {
            ids.push(self.count());
        }
        ids
    }
}

struct Model {
    len: usize,
    cols: Vec<Vec<Word>>,
}
impl Model {
    fn get(&self, i: usize, x: usize) -> Lane {
        if i == 0 || i > self.cols.len() || x == 0 || x > self.len {
            None
        } else {
            Some(self.cols[i - 1][x - 1])
        }
    }
}

enum Op {
    Constant(Word),
    X,
    Len,
    // row, base (0 means X), multiplier, offset
    Read(usize, usize, Word, Word),
    Sum(Vec<usize>),
    Product(Vec<usize>),
    Eq(usize, usize),
    Natural(usize),
    Distinct(Vec<usize>),
    Permutation(Vec<usize>, Vec<usize>),
}
fn decode(t: &mut Tokens, p: &mut Pool) -> Op {
    match t.word() {
        "k" => Op::Constant(p.integer(t.word())),
        "x" => Op::X,
        "len" => Op::Len,
        "read" => Op::Read(
            t.count(),
            t.count(),
            p.integer(t.word()),
            p.integer(t.word()),
        ),
        "sum" => {
            let n = t.count();
            Op::Sum(t.refs(n))
        }
        "product" => {
            let n = t.count();
            Op::Product(t.refs(n))
        }
        "eq" => Op::Eq(t.count(), t.count()),
        "natural" => Op::Natural(t.count()),
        "distinct" => {
            let n = t.count();
            Op::Distinct(t.refs(n))
        }
        "perm" => {
            let n = t.count();
            let a = t.refs(n);
            let m = t.count();
            Op::Permutation(a, t.refs(m))
        }
        _ => panic!("invalid tape opcode"),
    }
}
fn truth(holds: bool) -> Lane {
    Some(if holds { zero() } else { one() })
}
fn values(refs: &[usize], tape: &[Column], i: usize) -> Option<Vec<Word>> {
    let mut out = Vec::new();
    for &r in refs {
        out.push(tape[r][i]?);
    }
    Some(out)
}
// Compare multiplicities of canonical handles. Never order signed integers
// by their handle bits. Repeated elements consume separate matches.
fn multiset(a: &[Word], mut b: Vec<Word>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    for &v in a {
        let mut j = 0;
        while j < b.len() && !v.same(b[j]) {
            j += 1;
        }
        if j == b.len() {
            return false;
        }
        b.swap_remove(j);
    }
    true
}

fn lane(op: &Op, m: &Model, tape: &[Column], i: usize, p: &mut Pool) -> Lane {
    match op {
        Op::Constant(k) => Some(*k),
        Op::X => Some(Word::small(i + 1)),
        Op::Len => Some(Word::small(m.len)),
        Op::Read(r, base, scale, bias) => {
            let mut x = if *base == 0 {
                Word::small(i + 1)
            } else {
                m.get(*base, i + 1)?
            };
            p.mul(&mut x, *scale);
            p.add(&mut x, *bias);
            m.get(*r, x.index_value()?)
        }
        Op::Sum(ids) => {
            let mut acc = zero();
            for &id in ids {
                p.add(&mut acc, tape[id][i]?);
            }
            Some(acc)
        }
        Op::Product(ids) => {
            let mut acc = one();
            let mut defined = true;
            for &id in ids {
                match tape[id][i] {
                    None => defined = false,
                    Some(w) => {
                        if w.same(zero()) {
                            return Some(zero());
                        }
                        if defined {
                            p.mul(&mut acc, w);
                        }
                    }
                }
            }
            if defined {
                Some(acc)
            } else {
                None
            }
        }
        Op::Eq(a, b) => {
            let mut d = tape[*a][i]?;
            p.sub(&mut d, tape[*b][i]?);
            let other = d;
            p.mul(&mut d, other);
            Some(d)
        }
        Op::Natural(a) => truth(!p.negative(tape[*a][i]?)),
        Op::Distinct(ids) => {
            let xs = values(ids, tape, i)?;
            for j in 0..xs.len() {
                for k in 0..j {
                    if xs[k].same(xs[j]) {
                        return truth(false);
                    }
                }
            }
            truth(true)
        }
        Op::Permutation(l, r) => {
            let a = values(l, tape, i)?;
            let b = values(r, tape, i)?;
            truth(multiset(&a, b))
        }
    }
}

pub fn evaluate(record: &str) -> String {
    let mut t = Tokens {
        words: record.split_whitespace().collect(),
        cursor: 0,
    };
    assert!(t.word() == "NO-COLUMNS-1");
    let len = t.count();
    let width = t.count();
    let nodes = t.count();
    let root = t.count();
    let opens = t.count();
    assert!(len > 0 && width > 0 && root < nodes);
    let mut p = Pool::new();
    let mut m = Model {
        len,
        cols: Vec::new(),
    };
    for _ in 0..width {
        let mut col = Vec::new();
        for _ in 0..len {
            col.push(p.integer(t.word()));
        }
        m.cols.push(col);
    }
    let mut tape = Vec::new();
    for _ in 0..nodes {
        let op = decode(&mut t, &mut p);
        let mut column = Vec::new();
        for i in 0..len {
            column.push(lane(&op, &m, &tape, i, &mut p));
        }
        tape.push(column);
    }
    let mut out = String::from("NO-COLUMNS-1");
    for &v in &tape[root] {
        append(&mut out, &p, v);
    }
    for _ in 0..opens {
        append(&mut out, &p, m.get(t.count(), t.count()));
    }
    assert!(t.cursor == t.words.len());
    out
}

fn append(out: &mut String, p: &Pool, x: Lane) {
    out.push(' ');
    match x {
        None => out.push('?'),
        Some(v) => out.push_str(&p.show(v)),
    }
}

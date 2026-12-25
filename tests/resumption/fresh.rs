//! Direct source evaluation from the beginning at each accepted horizon.
//! No emitted instructions, saved cursor or previous scan offsets enter
//! the oracle. It uses small natural numbers and fixed clients.
use super::{
    callbacks::Reference, Answer, Client, Limits, ObservedHistory, Op, Pool, Probe, Reason, Reply,
    Session, Word,
};
use no_runtime::Expr::{Bin, Num, Var};
use no_runtime::Op::{Add, Load, Push};
use no_runtime::{Block, Expr, LimitDecrease, Pause};

enum Stop {
    Load(Word),
    Budget,
    Caller,
    Stopped,
    Underflow,
}

struct Fresh<'a, C> {
    client: &'a C,
    pool: Pool,
    limits: Limits,
    stack: Vec<Word>,
    history: Vec<Word>,
    cursor: usize,
    remaining: usize,
    log: Vec<Probe>,
    path: Vec<Block<'a>>,
}

fn occurrences(tree: &Expr<'_>) -> usize {
    match tree {
        Bin(x, y) => 1 + occurrences(x) + occurrences(y),
        Num(_) | Var(_) => 1,
    }
}

impl<'a, C: Client> Fresh<'a, C> {
    fn fetch(&mut self, address: Word) -> Result<(), Word> {
        for pulse in 0..self.limits.reads {
            let supplied = self.client.supplied(pulse, &self.history, address);
            self.log.push(Probe::Read(
                pulse,
                ObservedHistory::Literal(self.history.as_slice().into()),
                address,
                supplied,
            ));
            if supplied {
                let value = self.client.read(&mut self.pool, address);
                self.log.push(Probe::Fetch(address, value));
                self.stack.push(value);
                self.history.push(address);
                return Ok(());
            }
        }
        Err(address)
    }

    // Unwinding a blocked left child retains the right child and the
    // addition. A blocked right child retains only the addition.
    fn expr(&mut self, tree: &'a Expr<'a>) -> Result<(), Word> {
        match tree {
            Var(i) => return self.fetch(*i),
            Num(x) => self.stack.push(*x),
            Bin(x, y) => {
                if let Err(i) = self.expr(x) {
                    self.path.push(Block::Expression(y));
                    self.path.push(Block::Add);
                    return Err(i);
                }
                if let Err(i) = self.expr(y) {
                    self.path.push(Block::Add);
                    return Err(i);
                }
                self.add();
            }
        }
        Ok(())
    }

    fn add(&mut self) {
        let y = self.stack.pop().unwrap().index_value().unwrap();
        let x = self.stack.pop().unwrap().index_value().unwrap();
        self.stack.push(Word::small(x + y));
    }

    fn run(&mut self, tree: &'a Expr<'a>, mut code: &'a [Op]) -> Stop {
        if let Err(i) = self.expr(tree) {
            self.path.push(Block::Slice(code));
            return Stop::Load(i);
        }
        loop {
            for (pos, op) in code.iter().enumerate() {
                match *op {
                    Push(x) => self.stack.push(x),
                    Load(i) => {
                        if self.fetch(i).is_err() {
                            self.path.push(Block::Slice(&code[pos + 1..]));
                            return Stop::Load(i);
                        }
                    }
                    Add if self.stack.len() < 2 => {
                        self.stack.clear();
                        return Stop::Underflow;
                    }
                    Add => self.add(),
                }
            }
            if self.remaining == 0 {
                return Stop::Budget;
            }
            let mut command = None;
            for pulse in 0..self.limits.replies {
                command = self.client.reply(pulse, self.cursor);
                let answer = match command {
                    None => Answer::Await,
                    Some(Reply::Stop) => Answer::Stop,
                    Some(Reply::Segment(body, next)) => Answer::Segment(body.to_vec(), next),
                };
                self.log.push(Probe::Call(pulse, self.cursor, answer));
                if command.is_some() {
                    break;
                }
            }
            match command {
                None => return Stop::Caller,
                Some(Reply::Stop) => return Stop::Stopped,
                Some(Reply::Segment(body, next)) => {
                    self.remaining -= 1;
                    code = body;
                    self.cursor = next;
                }
            }
        }
    }

    fn compare(&self, expected: Stop, actual: &Pause<'_>) {
        assert!(actual.history == self.history && actual.stack == self.stack);
        match (expected, actual.reason) {
            (Stop::Budget, Reason::Budget { cursor }) => assert_eq!(cursor, self.cursor),
            (Stop::Stopped, Reason::Stopped) | (Stop::Underflow, Reason::Underflow) => (),
            (
                Stop::Caller,
                Reason::Caller {
                    cursor,
                    remaining,
                    next_pulse,
                },
            ) => {
                assert_eq!(
                    (cursor, remaining, next_pulse),
                    (self.cursor, self.remaining, self.limits.replies)
                );
            }
            (
                Stop::Load(i),
                Reason::Load {
                    cursor,
                    remaining,
                    next_pulse,
                    address,
                    suffix,
                },
            ) => {
                assert!(address == i);
                assert_eq!(
                    (cursor, remaining, next_pulse),
                    (self.cursor, self.remaining, self.limits.reads)
                );
                let count: usize = self
                    .path
                    .iter()
                    .map(|block| match block {
                        Block::Expression(x) => occurrences(x),
                        Block::Add => 1,
                        Block::Slice(tail) => tail.len(),
                    })
                    .sum();
                assert_eq!(suffix.len(), count);
                match (&self.path[..], suffix.as_slice()) {
                    ([Block::Slice(x)], Some(y)) => assert!(std::ptr::eq(*x, y)),
                    ([Block::Slice(_)], None) | (_, Some(_)) => panic!("wrong slice boundary"),
                    (_, None) => (),
                }
                // Unwinding the source produced inner frames first. Compare
                // borrowed identities in parent order before visiting blocks.
                let Some((Block::Slice(tail), frames)) = self.path.split_last() else {
                    panic!("missing continuation");
                };
                let mut parents = frames.iter().rev().peekable();
                let actual = suffix.visit_parents(|right| {
                    assert!(matches!(parents.next(), Some(Block::Add)));
                    if let Some(Block::Expression(y)) = parents.peek() {
                        assert!(std::ptr::eq(*y, right.unwrap()));
                        parents.next();
                    } else {
                        assert!(right.is_none());
                    }
                });
                assert!(parents.next().is_none() && std::ptr::eq(*tail, actual.unwrap()));
                let mut wanted = self.path.iter();
                suffix.visit_blocks(|actual| match (wanted.next(), actual) {
                    (Some(Block::Expression(x)), Block::Expression(y)) => {
                        assert!(std::ptr::eq(*x, y))
                    }
                    (Some(Block::Slice(x)), Block::Slice(y)) => assert!(std::ptr::eq(*x, y)),
                    (Some(Block::Add), Block::Add) => (),
                    _ => panic!("unexpected retained block"),
                });
                assert!(wanted.next().is_none());
            }
            _ => panic!("wrong boundary at {:?}", self.limits),
        }
    }
}

fn compare<C: Client>(
    client: &Reference<C>,
    tree: &Expr<'_>,
    tail: &[Op],
    start: (usize, &[Word], &[Word]),
    requests: &[Limits],
) {
    let (cursor, stack, history) = start;
    let mut pool = Pool::new();
    let program = tree.prepare(&pool, tail, usize::MAX).unwrap();
    let mut session = Session::from_prepared(
        &mut pool,
        client,
        program,
        cursor,
        stack.to_vec(),
        history.to_vec(),
    );
    let mut limits = Limits::default();
    let mut prefix = Vec::new();
    for &next in requests {
        let mut events = Vec::new();
        // Inspect a rejected update before another call can change state.
        let held = if next.replies < limits.replies
            || next.reads < limits.reads
            || next.commands < limits.commands
        {
            assert_eq!(
                session
                    .advance_observed(next, |_| panic!("event on rejection"))
                    .err(),
                Some(LimitDecrease {
                    previous: limits,
                    requested: next
                })
            );
            assert_eq!(session.limits(), limits);
            session.paused().unwrap()
        } else {
            limits = next;
            session
                .advance_observed(limits, |e| events.push(Probe::literal(e)))
                .unwrap()
        };
        assert!(
            events == client.take(),
            "observer diverged from provider at {limits:?}"
        );
        prefix.extend(events);
        let mut fresh = Fresh {
            client: &client.provider,
            pool: Pool::new(),
            limits,
            cursor,
            stack: stack.to_vec(),
            history: history.to_vec(),
            remaining: limits.commands,
            log: Vec::new(),
            path: Vec::new(),
        };
        let stop = fresh.run(tree, tail);
        fresh.compare(stop, &held);
        assert!(
            fresh.log == prefix,
            "callback prefix diverged at {limits:?}"
        );
        assert_eq!(session.limits(), limits);
    }
}

struct Fixed {
    seed: usize,
    body: Vec<Op>,
}

impl Client for Fixed {
    fn supplied(&self, pulse: usize, h: &[Word], address: Word) -> bool {
        let key = h
            .iter()
            .fold(self.seed + address.index_value().unwrap(), |v, i| {
                (3 * v + i.index_value().unwrap() + 1) % 5
            });
        pulse == key % 4
    }

    fn read(&self, _: &mut Pool, address: Word) -> Word {
        Word::small(self.seed + address.index_value().unwrap())
    }

    fn reply(&self, pulse: usize, cursor: usize) -> Option<Reply<'_>> {
        let key = self.seed + cursor;
        if pulse < key % 4 {
            None
        } else if key % 5 == 0 {
            Some(Reply::Stop)
        } else {
            Some(Reply::Segment(&self.body, (cursor + self.seed) % 4))
        }
    }
}

fn limits(n: usize) -> Limits {
    Limits {
        replies: n % 4,
        reads: n / 4 % 4,
        commands: n / 16,
    }
}

fn exercise(exhaustive: bool) {
    let w = Word::small;
    let x = Var(w(3));
    let y = Var(w(1));
    let n = Num(w(7));
    let pair = Bin(&x, &y);
    let twice = Bin(&pair, &pair);
    let roots = [
        x,
        n,
        Bin(&x, &x),
        Bin(&twice, &pair),
        Bin(&n, &twice),
        Bin(&twice, &n),
    ];
    let segments = [
        vec![],
        vec![Load(w(3)), Add],
        vec![Add, Add],
        vec![Push(w(5)), Load(w(1)), Add],
    ];
    for seed in 0..24 {
        let client = Reference::fixed(Fixed {
            seed,
            body: segments[seed / 4 % 4].clone(),
        });
        let stack = [w(11)];
        let history = [w(8), w(3)];
        let start = (seed / 2 % 4, &stack[..seed % 2], &history[..seed % 3]);
        for first in 0..64 {
            let first = limits(first);
            let run = |second| {
                compare(
                    &client,
                    &roots[seed % roots.len()],
                    &segments[seed % 4],
                    start,
                    &[
                        first,
                        first,
                        second,
                        Limits {
                            replies: 4,
                            reads: 4,
                            commands: 4,
                        },
                    ],
                )
            };
            if exhaustive {
                for second in 0..64 {
                    run(limits(second));
                }
            } else {
                run(Limits {
                    replies: first.reads,
                    reads: first.commands,
                    commands: first.replies,
                });
            }
        }
    }
}

#[test]
fn mutable_sessions_match_fresh_source_runs() {
    exercise(false);
}

#[test]
#[ignore = "all ordered pairs of three absolute horizons in 0..4"]
fn all_horizon_pairs() {
    exercise(true);
}

//! Incremental execution of the stack programs from No's Caller example.
//!
//! A session owns the stack and successful read history. It borrows
//! instructions and the client that issues new segments. All words in a
//! session must belong to the same pool and stay valid until the session
//! and any observations referring to them are no longer used.
//!
//! A load can wait and later resume in the same program.
//!
//! ```
//! use no_runtime::{Client, Expr, Limits, Pool, Reason, Reply, Session, Word};
//!
//! struct Memory;
//! impl Client for Memory {
//!     fn reply(&self, _: usize, _: usize) -> Option<Reply<'_>> {
//!         Some(Reply::Stop)
//!     }
//!     fn supplied(&self, pulse: usize, _: &[Word], _: Word) -> bool {
//!         pulse == 1
//!     }
//!     fn read(&self, _: &mut Pool, address: Word) -> Word {
//!         address
//!     }
//! }
//!
//! let mut pool = Pool::new();
//! let mut code = Vec::new();
//! let x = Expr::Num(Word::small(5));
//! let y = Expr::Var(Word::small(7));
//! let tree = Expr::Bin(&x, &y);
//! let program = tree.compile_into(&pool, &mut code).unwrap();
//! let mut run = Session::new(&mut pool, &Memory, &code[program], 0, vec![], vec![]);
//! let limits = Limits { replies: 1, reads: 1, commands: 1 };
//! let waiting = run.advance_to(limits).unwrap();
//! assert!(matches!(waiting.reason, Reason::Load { next_pulse: 1, .. }));
//! let done = run.advance_to(Limits { reads: 2, ..limits }).unwrap();
//! assert!(matches!(done.reason, Reason::Stopped));
//! assert_eq!(done.pool.show(done.stack[0]), "12");
//! ```
mod expr;
pub use expr::{Block, CompileError, Expr, Instructions, Prepared};
pub use no_numbers::{Pool, Word};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Push(Word),
    Load(Word),
    Add,
}

/// A segment replaces the current code and selects the next caller.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reply<'a> {
    Stop,
    Segment(&'a [Op], usize),
}

/// A pulse provider. For agreement with No, responses must be stable
/// functions of the stated keys, including across repeated visits.
pub trait Client {
    /// Silence is `None`. The first non-silent pulse wins.
    fn reply(&self, pulse: usize, cursor: usize) -> Option<Reply<'_>>;
    /// History lists successful loads in chronological order.
    fn supplied(&self, pulse: usize, history: &[Word], address: Word) -> bool;
    /// Called once after a positive availability test. Do not invalidate
    /// earlier words in the pool. The value depends only on the address.
    fn read(&self, pool: &mut Pool, address: Word) -> Word;
}

/// Absolute horizons. The pulse intervals exclude their upper bounds.
/// The command limit counts issued segments, including blocked ones.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Limits {
    pub replies: usize,
    pub reads: usize,
    pub commands: usize,
}

/// At least one horizon would move backwards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitDecrease {
    pub previous: Limits,
    pub requested: Limits,
}

impl std::fmt::Display for LimitDecrease {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "session limits decreased from {:?} to {:?}",
            self.previous, self.requested
        )
    }
}

impl std::error::Error for LimitDecrease {}

/// Each event corresponds to one completed provider call. History and
/// segment slices can be inspected without copying them into a log.
#[derive(Clone, Copy)]
pub enum Event<'a> {
    Call {
        pulse: usize,
        cursor: usize,
        reply: Option<Reply<'a>>,
    },
    Test {
        pulse: usize,
        history: &'a [Word],
        address: Word,
        supplied: bool,
    },
    Fetch {
        address: Word,
        value: Word,
    },
}

/// Why execution yielded. A fresh caller has yet to poll. A waiting
/// caller keeps its request in the remaining budget. A blocked load
/// retains the unexecuted instructions after that load.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reason<'a> {
    Budget {
        cursor: usize,
    },
    Caller {
        cursor: usize,
        remaining: usize,
        next_pulse: usize,
    },
    Load {
        cursor: usize,
        remaining: usize,
        next_pulse: usize,
        address: Word,
        /// Clone to iterate without advancing the session. Once contiguous,
        /// [`Instructions::as_slice`] returns the original borrowed tail.
        suffix: &'a Instructions<'a>,
    },
    Stopped,
    Underflow,
}

/// A view of a session at a boundary. The stack top is the last word.
pub struct Pause<'a> {
    pub reason: Reason<'a>,
    pub stack: &'a [Word],
    pub history: &'a [Word],
    pub pool: &'a Pool,
}

impl Pause<'_> {
    /// Only an outstanding request can have a nonzero offset.
    pub fn next_pulse(&self) -> usize {
        match self.reason {
            Reason::Caller { next_pulse, .. } | Reason::Load { next_pulse, .. } => next_pulse,
            _ => 0,
        }
    }
}

enum Phase {
    Live,
    Blocked(Word),
    Stopped,
    Fault,
}

/// A live program and its caller. Keep the session to resume after a
/// pause. Instructions and reply segments remain borrowed from their owners.
pub struct Session<'a, C: Client + ?Sized> {
    pool: &'a mut Pool,
    client: &'a C,
    phase: Phase,
    code: Instructions<'a>,
    cursor: usize,
    left: usize,
    scanned: usize,
    limits: Limits,
    stack: Vec<Word>,
    history: Vec<Word>,
}

impl<'a, C: Client + ?Sized> Session<'a, C> {
    /// The initial program is independent of the caller budget.
    pub fn new(
        pool: &'a mut Pool,
        client: &'a C,
        program: &'a [Op],
        cursor: usize,
        stack: Vec<Word>,
        history: Vec<Word>,
    ) -> Self {
        Self::start(
            pool,
            client,
            Instructions::slice(program),
            cursor,
            stack,
            history,
        )
    }

    /// Run a bounded expression lazily, then continue with its borrowed
    /// suffix. Use the same pool as in [`Expr::prepare`].
    pub fn from_prepared(
        pool: &'a mut Pool,
        client: &'a C,
        program: Prepared<'a>,
        cursor: usize,
        stack: Vec<Word>,
        history: Vec<Word>,
    ) -> Self {
        Self::start(pool, client, program.instructions(), cursor, stack, history)
    }

    fn start(
        pool: &'a mut Pool,
        client: &'a C,
        code: Instructions<'a>,
        cursor: usize,
        stack: Vec<Word>,
        history: Vec<Word>,
    ) -> Self {
        Self {
            pool,
            client,
            phase: Phase::Live,
            code,
            cursor,
            left: 0,
            scanned: 0,
            limits: Limits::default(),
            stack,
            history,
        }
    }

    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// End the session and recover the stack and address tape without copying.
    pub fn into_parts(self) -> (Vec<Word>, Vec<Word>) {
        (self.stack, self.history)
    }

    /// Run up to the next boundary without keeping a callback log.
    pub fn advance_to(&mut self, to: Limits) -> Result<Pause<'_>, LimitDecrease> {
        self.advance_observed(to, |_| {})
    }

    /// Report each provider call in execution order. Reject decreasing
    /// limits before changing any state or invoking the client or observer.
    pub fn advance_observed(
        &mut self,
        to: Limits,
        mut observe: impl FnMut(Event<'_>),
    ) -> Result<Pause<'_>, LimitDecrease> {
        let old = self.limits;
        if old.replies > to.replies || old.reads > to.reads || old.commands > to.commands {
            return Err(LimitDecrease {
                previous: old,
                requested: to,
            });
        }
        // Unspent commands never exceed the previous command horizon.
        self.left += to.commands - old.commands;
        self.limits = to;
        let reason = loop {
            let next = match self.phase {
                Phase::Live => self.code.next(),
                Phase::Blocked(address) => Some(Op::Load(address)),
                Phase::Stopped => break Reason::Stopped,
                Phase::Fault => break Reason::Underflow,
            };
            let Some(op) = next else {
                if self.left == 0 {
                    break Reason::Budget {
                        cursor: self.cursor,
                    };
                }
                let mut unseen = std::mem::take(&mut self.scanned)..to.replies;
                let cursor = self.cursor;
                match unseen.find_map(|pulse| {
                    let reply = self.client.reply(pulse, cursor);
                    observe(Event::Call {
                        pulse,
                        cursor,
                        reply,
                    });
                    reply
                }) {
                    None => {
                        self.scanned = to.replies;
                        break Reason::Caller {
                            cursor,
                            remaining: self.left,
                            next_pulse: self.scanned,
                        };
                    }
                    Some(Reply::Stop) => self.phase = Phase::Stopped,
                    Some(Reply::Segment(body, next)) => {
                        self.left -= 1;
                        self.cursor = next;
                        self.code = Instructions::slice(body);
                    }
                }
                continue;
            };
            match op {
                Op::Push(x) => self.stack.push(x),
                Op::Load(address) => {
                    let mut unseen = std::mem::take(&mut self.scanned)..to.reads;
                    if !unseen.any(|pulse| {
                        let supplied = self.client.supplied(pulse, &self.history, address);
                        observe(Event::Test {
                            pulse,
                            history: &self.history,
                            address,
                            supplied,
                        });
                        supplied
                    }) {
                        self.scanned = to.reads;
                        self.phase = Phase::Blocked(address);
                        break Reason::Load {
                            cursor: self.cursor,
                            remaining: self.left,
                            next_pulse: self.scanned,
                            address,
                            suffix: &self.code,
                        };
                    }
                    let value = self.client.read(self.pool, address);
                    observe(Event::Fetch { address, value });
                    self.stack.push(value);
                    self.history.push(address);
                }
                Op::Add => {
                    let Some(y) = self.stack.pop() else {
                        self.phase = Phase::Fault;
                        continue;
                    };
                    let Some(x) = self.stack.last_mut() else {
                        self.phase = Phase::Fault;
                        continue;
                    };
                    self.pool.add(x, y);
                }
            }
            self.phase = Phase::Live;
        };
        Ok(Pause {
            reason,
            stack: &self.stack,
            history: &self.history,
            pool: self.pool,
        })
    }
}

#[cfg(test)]
mod tests;

//! Incremental execution of the stack programs from No's `caller.no` example.
//!
//! A session owns the stack and successful read history. It borrows
//! instructions and the client that issues new segments. All words in a
//! session must belong to the same pool and stay valid until the session
//! and any observations referring to them are no longer used.
//!
//! The language in `caller.no` uses natural numbers. Agreement requires
//! nonnegative stack entries, addresses in the initial history,
//! literals, load addresses and fetched values. [`Expr::compile_into`]
//! checks the expression. [`Expr::prepare`] also checks its suffix.
//! Sessions accept the initial stack and history, raw instructions
//! passed to [`Session::new`] and [`Client`] responses without sign checks.
//!
//! Run `cargo run --release --locked -p no_runtime --example resume`
//! to compare the same interruption on a prepared expression and a
//! materialized instruction tape.
#![cfg_attr(doc, doc = concat!("```rust\n", include_str!("../examples/resume.rs"), "\n```"))]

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
/// Segment operands and read results must be natural numbers for that
/// comparison, with all words valid in the session's pool.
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

#[derive(Clone, Copy)]
enum Boundary {
    Budget,
    Caller,
    Load(Word),
    Stopped,
    Underflow,
}

/// A live program and its caller. Keep the session to resume after a
/// pause. Instructions and reply segments remain borrowed from their owners.
pub struct Session<'a, C: Client + ?Sized> {
    pool: &'a mut Pool,
    client: &'a C,
    boundary: Option<Boundary>,
    code: Instructions<'a>,
    cursor: usize,
    left: usize,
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
            boundary: None,
            code,
            cursor,
            left: 0,
            limits: Limits::default(),
            stack,
            history,
        }
    }

    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// Inspect the most recent pause without running any instructions or
    /// calling the provider. Before the first advance there is no pause.
    /// A rejected advance preserves this view.
    pub fn paused(&self) -> Option<Pause<'_>> {
        self.boundary.map(|b| self.view(b))
    }

    fn view(&self, boundary: Boundary) -> Pause<'_> {
        let reason = match boundary {
            Boundary::Stopped => Reason::Stopped,
            Boundary::Underflow => Reason::Underflow,
            Boundary::Budget => Reason::Budget {
                cursor: self.cursor,
            },
            Boundary::Caller => Reason::Caller {
                cursor: self.cursor,
                remaining: self.left,
                next_pulse: self.limits.replies,
            },
            Boundary::Load(address) => Reason::Load {
                cursor: self.cursor,
                remaining: self.left,
                next_pulse: self.limits.reads,
                address,
                suffix: &self.code,
            },
        };
        Pause {
            reason,
            stack: &self.stack,
            history: &self.history,
            pool: self.pool,
        }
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
        observe: impl FnMut(Event<'_>),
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
        let boundary = self.drive(old, observe);
        self.boundary = Some(boundary);
        Ok(self.view(boundary))
    }

    fn drive(&mut self, old: Limits, mut observe: impl FnMut(Event<'_>)) -> Boundary {
        // A waiting request exhausted precisely its old horizon. A caller
        // paused for lack of command budget has never been polled.
        let (mut next, mut first) = match self.boundary {
            None => (self.code.next(), 0),
            Some(Boundary::Budget) => (None, 0),
            Some(Boundary::Caller) => (None, old.replies),
            Some(Boundary::Load(i)) => (Some(Op::Load(i)), old.reads),
            Some(terminal) => return terminal,
        };
        loop {
            match next {
                None if self.left == 0 => return Boundary::Budget,
                None => {
                    let cursor = self.cursor;
                    match (first..self.limits.replies).find_map(|pulse| {
                        let reply = self.client.reply(pulse, cursor);
                        observe(Event::Call {
                            pulse,
                            cursor,
                            reply,
                        });
                        reply
                    }) {
                        None => return Boundary::Caller,
                        Some(Reply::Stop) => return Boundary::Stopped,
                        Some(Reply::Segment(body, successor)) => {
                            self.left -= 1;
                            self.cursor = successor;
                            self.code = Instructions::slice(body);
                        }
                    }
                }
                Some(Op::Push(x)) => self.stack.push(x),
                Some(Op::Load(address)) => {
                    if !(first..self.limits.reads).any(|pulse| {
                        let supplied = self.client.supplied(pulse, &self.history, address);
                        observe(Event::Test {
                            pulse,
                            history: &self.history,
                            address,
                            supplied,
                        });
                        supplied
                    }) {
                        return Boundary::Load(address);
                    }
                    let value = self.client.read(self.pool, address);
                    observe(Event::Fetch { address, value });
                    self.stack.push(value);
                    self.history.push(address);
                }
                Some(Op::Add) => {
                    let Some(y) = self.stack.pop() else {
                        return Boundary::Underflow;
                    };
                    let Some(x) = self.stack.last_mut() else {
                        return Boundary::Underflow;
                    };
                    self.pool.add(x, y);
                }
            }
            // Every subsequent request is fresh, even at the same address.
            first = 0;
            next = self.code.next();
        }
    }
}

#[cfg(test)]
mod tests;

//! Test-only observation of the lifetimes of the tape vectors. Each
//! guard has the scope of its vector or of the iterator that owns it.
use std::{cell::RefCell, ops::Add};

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(super) struct Bytes {
    pub used: usize,
    pub reserved: usize,
}

impl<T> From<&Vec<T>> for Bytes {
    fn from(v: &Vec<T>) -> Self {
        Self {
            used: size_of_val(v.as_slice()),
            reserved: size_of::<T>() * v.capacity(),
        }
    }
}

impl std::ops::Add for Bytes {
    type Output = Self;
    fn add(self, x: Self) -> Self {
        Self {
            used: self.used + x.used,
            reserved: self.reserved + x.reserved,
        }
    }
}

#[derive(Default)]
pub(super) struct Log {
    pub proposal: Bytes,
    pub samples: Vec<Bytes>,
    stack: Vec<Bytes>,
}

thread_local! {
    static LOG: RefCell<Option<Log>> = const { RefCell::new(None) };
}

// Nesting isolates the independent reference sweeps from the producer.
pub(super) fn measure<T>(run: impl FnOnce() -> T) -> (T, Log) {
    let prior = LOG.replace(Some(Log::default()));
    // The producer must have released its forward iterator before
    // running extension, where the independent probes execute.
    if let Some(outer) = &prior {
        assert!(outer.stack.is_empty());
    }
    let output = run();
    let log = LOG.replace(prior).unwrap();
    assert!(log.stack.is_empty());
    (output, log)
}

pub(super) fn stage(bytes: Bytes) {
    LOG.with_borrow_mut(|trace| {
        if let Some(log) = trace {
            assert!(log.stack.is_empty() && log.samples.is_empty());
            assert!(log.proposal.used <= bytes.used && bytes.used <= bytes.reserved);
            assert!(log.proposal.reserved <= bytes.reserved);
            log.proposal = bytes;
        }
    });
}

fn change(bytes: Bytes, enter: bool) {
    LOG.with_borrow_mut(|trace| {
        if let Some(log) = trace {
            if enter {
                log.stack.push(bytes);
            } else {
                assert_eq!(log.stack.pop(), Some(bytes));
            }
            log.samples
                .push(log.stack.iter().copied().fold(Bytes::default(), Bytes::add));
        }
    });
}

pub(crate) fn hold<T>(v: &Vec<T>) -> impl Drop {
    struct Held(Bytes);
    impl Drop for Held {
        fn drop(&mut self) {
            change(self.0, false);
        }
    }
    let bytes = Bytes::from(v);
    change(bytes, true);
    Held(bytes)
}

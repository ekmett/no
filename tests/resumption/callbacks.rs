// Pass the whole tape to each read test. The only mutation is the
// append after a fetch, so every observed slice remains a prefix of
// the exact vector moved into the recording.
use super::Op::Load;
use super::{
    check, replay, Answer, Client, Limits, Machine, ObservedHistory, Pool, Probe, Recording,
    Repeat, Reply, Window, Word, REVISIT,
};

pub(super) struct Tracked<'a, C> {
    provider: &'a C,
    addresses: Vec<Word>,
    probes: Vec<Probe>,
    windows: Vec<Window>,
}

impl<'a, C: Client> Tracked<'a, C> {
    pub(super) fn new(provider: &'a C, addresses: Vec<Word>) -> Self {
        Self {
            provider,
            addresses,
            probes: Vec::new(),
            windows: Vec::new(),
        }
    }

    pub(super) fn history(&self) -> &[Word] {
        &self.addresses
    }

    pub(super) fn reply(&mut self, pulse: usize, cursor: usize) -> Option<Reply<'a>> {
        let reply = self.provider.reply(pulse, cursor);
        let answer = match &reply {
            None => Answer::Await,
            Some(Reply::Stop) => Answer::Stop,
            Some(Reply::Segment(body, next)) => Answer::Segment(body.to_vec(), *next),
        };
        self.probes.push(Probe::Call(pulse, cursor, answer));
        reply
    }

    pub(super) fn supplied(&mut self, pulse: usize, address: Word) -> bool {
        let supplied = self.provider.supplied(pulse, &self.addresses, address);
        self.probes.push(Probe::Read(
            pulse,
            ObservedHistory::Prefix(self.addresses.len()),
            address,
            supplied,
        ));
        supplied
    }

    pub(super) fn read(&mut self, pool: &mut Pool, address: Word) -> Word {
        let value = self.provider.read(pool, address);
        self.probes.push(Probe::Fetch(address, value));
        self.addresses.push(address);
        value
    }

    pub(super) fn pause(&mut self, old: Limits, end: Limits, scanned: usize, point: String) {
        self.windows.push(Window {
            old,
            end,
            probes: std::mem::take(&mut self.probes),
            scanned,
            point,
        });
    }
    pub(super) fn finish(self) -> Recording {
        assert!(self.probes.is_empty());
        Recording {
            addresses: self.addresses,
            windows: self.windows,
        }
    }
}
// A differential observer sits on the other side of the adapter. It
// retains the actual slice at each callback and never consults the tape.
// Interior mutability is permitted by Client, even on a repeated key.
#[derive(Clone, Copy)]
enum Behavior {
    Fixed,
    ChangeReply,
    ChangeValue,
}

struct Reference {
    provider: Repeat,
    behavior: Behavior,
    repeated: std::cell::Cell<bool>,
    events: std::cell::RefCell<Vec<Probe>>,
}

impl Client for Reference {
    fn reply(&self, t: usize, p: usize) -> Option<Reply<'_>> {
        let answer = if matches!(self.behavior, Behavior::ChangeReply)
            && t == 1
            && self.repeated.replace(true)
        {
            Some(Reply::Stop)
        } else {
            self.provider.reply(t, p)
        };
        self.events.borrow_mut().push(Probe::Call(
            t,
            p,
            match &answer {
                None => Answer::Await,
                Some(Reply::Stop) => Answer::Stop,
                Some(Reply::Segment(body, q)) => Answer::Segment(body.to_vec(), *q),
            },
        ));
        answer
    }
    fn supplied(&self, t: usize, h: &[Word], i: Word) -> bool {
        let ready = self.provider.supplied(t, h, i);
        self.events
            .borrow_mut()
            .push(Probe::Read(t, ObservedHistory::Literal(h.into()), i, ready));
        ready
    }
    fn read(&self, pool: &mut Pool, i: Word) -> Word {
        let x = if matches!(self.behavior, Behavior::ChangeValue) && self.repeated.replace(true) {
            Word::small(4)
        } else {
            self.provider.read(pool, i)
        };
        self.events.borrow_mut().push(Probe::Fetch(i, x));
        x
    }
}

fn compared(
    pool: &mut Pool,
    behavior: Behavior,
    history: Vec<Word>,
    clocks: &[(usize, usize, usize)],
) -> Recording {
    let client = Reference {
        provider: Repeat {
            body: [Load(Word::small(3))],
        },
        behavior,
        repeated: Default::default(),
        events: Default::default(),
    };
    let mut length = history.len();
    let run = Machine::new(pool, &client, &[], 3, vec![], history).windows(clocks);
    let mut original = client.events.into_inner().into_iter();
    let mut previous = None;
    for event in run.windows.iter().flat_map(|w| &w.probes) {
        let observed = original.next().expect("extra recorded callback");
        match (event, &observed) {
            (
                Probe::Read(t, ObservedHistory::Prefix(n), i, ready),
                Probe::Read(u, ObservedHistory::Literal(actual), j, supplied),
            ) => {
                assert!((t, i, ready) == (u, j, supplied));
                assert_eq!(*n, length);
                assert!(actual.as_ref() == &run.addresses[..length]);
                let key = (length, *t);
                assert!(previous.is_none_or(|old| old < key));
                previous = Some(key);
            }
            (Probe::Read(..), _) => panic!("expected a prefix and an independently captured slice"),
            (Probe::Fetch(i, _), _) => {
                assert!(event == &observed);
                assert!(run.addresses[length] == *i);
                length += 1;
            }
            (Probe::Call(..), _) => assert!(event == &observed),
        }
    }
    assert!(original.next().is_none());
    assert_eq!(run.addresses.len(), length);
    run
}

#[test]
fn histories_share_one_tape_across_windows() {
    let mut pool = Pool::new();
    let seed = vec![Word::small(9), Word::small(11)];
    let laps = 512;
    let run = compared(
        &mut pool,
        Behavior::Fixed,
        seed.clone(),
        &[(1, 1, 1), (2, 1, 1), (2, 1, laps)],
    );
    assert_eq!(run.addresses.len(), seed.len() + laps);
    assert!(run.addresses.starts_with(&seed));
}

#[test]
fn inconsistent_callbacks_remain_visible_to_replay() {
    let mut pool = Pool::new();
    let verify = |pool: &mut Pool, mode| {
        let run = compared(pool, mode, vec![], &[(2, 2, 1), (2, 2, 2)]);
        check(&format!(
            "{REVISIT}
            wire = again.
            send = feed.
            initial = ready empty start.
            tape = halt.
            {}",
            replay(pool, 3, &run, false)
        ))
    };
    verify(&mut pool, Behavior::Fixed).unwrap();
    for changed in [Behavior::ChangeReply, Behavior::ChangeValue] {
        assert!(verify(&mut pool, changed)
            .unwrap_err()
            .contains("type mismatch"));
    }
}

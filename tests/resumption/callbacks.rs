use super::Op::Load;
use super::{
    check, record, replay, Answer, Client, Example, ObservedHistory, Pool, Probe, Recording,
    Repeat, Reply, Session, Word, REVISIT,
};
use no_runtime::{LimitDecrease, Limits, Reason};

// An independent observer sits on the provider side of the session. It
// retains the actual slice at each callback and never consults the tape.
// Interior mutability is permitted by Client, even on a repeated key.
#[derive(Clone, Copy)]
enum Behavior {
    Fixed,
    ChangeReply,
    ChangeValue,
}

pub(super) struct Reference<C> {
    pub(super) provider: C,
    behavior: Behavior,
    repeated: std::cell::Cell<bool>,
    events: std::cell::RefCell<Vec<Probe>>,
}

impl<C> Reference<C> {
    pub(super) fn fixed(provider: C) -> Self {
        Self {
            provider,
            behavior: Behavior::Fixed,
            repeated: Default::default(),
            events: Default::default(),
        }
    }

    pub(super) fn take(&self) -> Vec<Probe> {
        self.events.take()
    }
}

impl<C: Client> Client for Reference<C> {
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
    let run = record(Session::new(pool, &client, &[], 3, vec![], history), clocks);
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
            "{REVISIT}\n\
            wire = again\n\
            send = feed\n\
            initial = ready empty start\n\
            tape = halt\n\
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

#[test]
fn decreasing_any_horizon_is_atomic() {
    let mut pool = Pool::new();
    let w = Word::small;
    let client = Reference::fixed(Example::new(w(20)));
    let mut session = Session::new(&mut pool, &client, &[], 2, vec![w(99)], vec![w(13)]);
    let previous = Limits {
        replies: 2,
        reads: 1,
        commands: 2,
    };
    let paused = session.advance_to(previous).unwrap();
    let blocked = |reason: Reason<'_>| {
        matches!(reason,Reason::Load{
      cursor:1,remaining:1,next_pulse:1,address,suffix
    } if address == w(1) && suffix.as_slice().is_some_and(|s|s.is_empty()))
    };
    assert!(blocked(paused.reason));
    let calls = client.events.borrow().len();
    let retained = |session: &Session<'_, Reference<Example>>| {
        assert_eq!(session.limits(), previous);
        let unchanged = session.paused().unwrap();
        assert!(blocked(unchanged.reason));
        assert!(unchanged.stack == [w(99)] && unchanged.history == [w(13)]);
        assert_eq!(client.events.borrow().len(), calls);
    };
    for requested in [
        Limits {
            replies: 1,
            reads: 2,
            commands: 3,
        },
        Limits {
            replies: 3,
            reads: 0,
            commands: 3,
        },
        Limits {
            replies: 3,
            reads: 2,
            commands: 1,
        },
    ] {
        let failure = LimitDecrease {
            previous,
            requested,
        };
        assert_eq!(session.advance_to(requested).err(), Some(failure));
        retained(&session);
        assert_eq!(
            session
                .advance_observed(requested, |_| panic!("observed invalid advance"))
                .err(),
            Some(failure)
        );
        retained(&session);
    }
    let resumed = session
        .advance_to(Limits {
            reads: 2,
            ..previous
        })
        .unwrap();
    assert!(matches!(resumed.reason, Reason::Budget { cursor: 0 }));
    assert!(resumed.stack == [w(99), w(21), w(5), w(25)]);
    assert!(resumed.history == [w(13), w(1), w(5)]);
}

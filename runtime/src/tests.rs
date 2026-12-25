use super::{Client, Event, Limits, Op, Pool, Reason, Reply, Session, Word};

struct Delayed {
    body: [Op; 3],
}

impl Client for Delayed {
    fn reply(&self, pulse: usize, cursor: usize) -> Option<Reply<'_>> {
        match (pulse, cursor) {
            (0, 1) => None,
            (_, 1) => Some(Reply::Segment(&self.body, 0)),
            _ => Some(Reply::Stop),
        }
    }

    fn supplied(&self, pulse: usize, _: &[Word], _: Word) -> bool {
        pulse == 1
    }

    fn read(&self, _: &mut Pool, address: Word) -> Word {
        address
    }
}

fn limits(replies: usize, reads: usize, commands: usize) -> Limits {
    Limits {
        replies,
        reads,
        commands,
    }
}

fn same_slice(left: &[Op], right: &[Op]) -> bool {
    left.len() == right.len() && std::ptr::eq(left.as_ptr(), right.as_ptr())
}

#[test]
fn observing_preserves_the_typed_session() {
    let w = Word::small;
    let client = Delayed {
        body: [Op::Push(w(5)), Op::Load(w(7)), Op::Add],
    };
    let mut pool = Pool::new();
    let mut other = Pool::new();
    let code = [Op::Push(w(6))];
    let mut bare = Session::new(&mut pool, &client, &code, 1, vec![], vec![w(9)]);
    let mut watched = Session::new(&mut other, &client, &code, 1, vec![], vec![w(9)]);
    assert!(bare.paused().is_none());
    let mut events = 0;
    for (horizon, count) in [
        (Limits::default(), 0),
        (limits(1, 1, 0), 0),
        (limits(1, 1, 2), 1),
        (limits(1, 1, 2), 1),
        (limits(2, 1, 2), 3),
        (limits(3, 1, 3), 3),
        (limits(3, 2, 3), 6),
        (limits(4, 3, 4), 6),
    ] {
        let a = bare.advance_to(horizon).unwrap();
        let b = watched
            .advance_observed(horizon, |event| {
                events += 1;
                match event {
                    Event::Call {
                        reply: Some(Reply::Segment(body, _)),
                        ..
                    } => assert!(same_slice(body, &client.body[..])),
                    Event::Test {
                        history, address, ..
                    } => {
                        assert!(history == [w(9)]);
                        assert!(address == w(7));
                    }
                    Event::Fetch { address, value } => assert!(address == value),
                    _ => {}
                }
            })
            .unwrap();
        assert_eq!(events, count);
        assert!(a.reason == b.reason && a.stack == b.stack && a.history == b.history);
        let a = bare.paused().unwrap();
        assert!(a.reason == b.reason && a.stack == b.stack && a.history == b.history);
        match a.reason {
            Reason::Budget { cursor } => {
                assert_eq!(horizon.commands, 0);
                assert_eq!(a.next_pulse(), 0);
                assert!(a.stack == [w(6)]);
                assert_eq!(cursor, 1);
            }
            Reason::Caller {
                cursor,
                remaining,
                next_pulse,
            } => {
                assert_eq!(cursor, 1);
                assert_eq!(remaining, 2);
                assert_eq!(next_pulse, 1);
            }
            Reason::Load {
                cursor,
                remaining,
                next_pulse,
                address,
                suffix,
            } => {
                assert_eq!(cursor, 0);
                assert_eq!(remaining, horizon.commands - 1);
                assert_eq!(next_pulse, 1);
                assert!(address == w(7));
                assert!(same_slice(suffix.as_slice().unwrap(), &client.body[2..]));
                assert!(a.stack == [w(6), w(5)]);
            }
            Reason::Stopped => {
                assert!(a.stack == [w(6), w(12)]);
                assert!(a.history == [w(9), w(7)]);
            }
            Reason::Underflow => panic!("complete addition faulted"),
        }
    }
    assert!(bare.into_parts() == watched.into_parts());
}

#[test]
fn fault_keeps_history_and_never_polls() {
    let w = Word::small;
    let program = [Op::Add, Op::Load(w(3))];
    let client = Delayed { body: [Op::Add; 3] };
    let mut pool = Pool::new();
    let mut s = Session::new(&mut pool, &client, &program, 1, vec![w(1)], vec![w(7)]);
    assert!(matches!(
        s.advance_to(Limits::default()).unwrap().reason,
        Reason::Underflow
    ));
    let p = s
        .advance_observed(limits(3, 3, 3), |_| panic!("poll after fault"))
        .unwrap();
    assert!(matches!(p.reason, Reason::Underflow));
    assert!(p.stack.is_empty());
    assert!(p.history == [w(7)]);
}

#[test]
fn compile_failure_preserves_the_previous_program() {
    use super::{CompileError, Expr};

    let mut pool = Pool::new();
    let negative = pool.integer("-1");
    let valid = Expr::Var(Word::small(9));
    let mut code = vec![Op::Add];
    for (bad, error) in [
        (Expr::Num(negative), CompileError::NegativeLiteral),
        (Expr::Var(negative), CompileError::NegativeAddress),
    ] {
        let result = Expr::Bin(&valid, &bad).compile_into(&pool, &mut code);
        assert_eq!(result.err(), Some(error));
        assert!(code == [Op::Add]);
    }
    assert_eq!(valid.compile_into(&pool, &mut code).unwrap(), 1..2);
}

#[test]
fn validation_counts_occurrences_and_rejects_unreachable_negatives() {
    use super::{CompileError, Expr};
    let mut pool = Pool::new();
    let x = Expr::Var(Word::small(0));
    let pair = Expr::Bin(&x, &x);
    let left = Expr::Bin(&pair, &x);
    let right = Expr::Bin(&x, &pair);
    assert_eq!(left.prepare(&pool, &[], 5).unwrap().expression_peak(), 2);
    assert_eq!(right.prepare(&pool, &[], 5).unwrap().expression_peak(), 3);
    let both = Expr::Bin(&pair, &pair);
    let tail = [Op::Add];
    let plan = both.prepare(&pool, &tail, 8).unwrap();
    assert_eq!(plan.instruction_count(), 8);
    assert_eq!(
        both.prepare(&pool, &tail, 7).err(),
        Some(CompileError::InstructionLimit)
    );
    let neg = pool.integer("-1");
    assert_eq!(
        Expr::Bin(&x, &Expr::Var(neg)).prepare(&pool, &[], 3).err(),
        Some(CompileError::NegativeAddress)
    );
    assert_eq!(
        x.prepare(&pool, &[Op::Push(neg)], 2).err(),
        Some(CompileError::NegativeLiteral)
    );
}

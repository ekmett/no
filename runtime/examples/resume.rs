use no_runtime::{
    Client,
    Expr::{Bin, Num, Var},
    LimitDecrease, Limits, Op, Pool, Reason, Reply, Session, Word,
};

// A read returns its address. Pulse n supplies the (n + 1)th read,
// so two uses of the same variable can see different availability.
struct Memory;

impl Client for Memory {
    fn supplied(&self, pulse: usize, history: &[Word], _: Word) -> bool {
        pulse == history.len()
    }

    fn read(&self, _: &mut Pool, address: Word) -> Word {
        address
    }

    fn reply(&self, _: usize, _: usize) -> Option<Reply<'_>> {
        Some(Reply::Stop)
    }
}

fn run(mode: &str, mut session: Session<'_, Memory>) -> Result<(), LimitDecrease> {
    let first = Limits {
        replies: 1,
        reads: 1,
        commands: 1,
    };
    let held = session.advance_to(first)?;
    let Reason::Load {
        address, suffix, ..
    } = held.reason
    else {
        panic!("expected the second read to wait")
    };
    println!(
        "{mode} waits at address {} with {} on the stack and {} instructions after the load",
        held.pool.show(address),
        held.pool.show(held.stack[0]),
        suffix.len()
    );
    assert!(held.history == [address]);
    assert!(held.stack == [Word::small(9)]);
    assert_eq!(suffix.len(), 5);
    assert_eq!(held.next_pulse(), 1);

    // Limits are absolute. Advancing only the read horizon supplies pulse 1.
    let done = session.advance_to(Limits { reads: 2, ..first })?;
    assert!(matches!(done.reason, Reason::Stopped));
    assert!(done.history == [Word::small(7); 2]);
    assert!(done.stack == [Word::small(21)]);
    println!(
        "{mode} returns {} after {} reads",
        done.pool.show(done.stack[0]),
        done.history.len()
    );
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut pool = Pool::new();
    let x = Var(Word::small(7));
    let two = Num(Word::small(2));
    let term = Bin(&x, &two);
    let tree = Bin(&term, &term);
    let tail = [Op::Push(Word::small(3)), Op::Add];

    // Compute (x + 2) + (x + 2), then add 3 from the caller's tail.
    let plan = tree.prepare(&pool, &tail, 9)?;
    println!(
        "{} instructions, {} stack slots for the expression",
        plan.instruction_count(),
        plan.expression_peak()
    );
    run(
        "Prepared",
        Session::from_prepared(&mut pool, &Memory, plan, 0, vec![], vec![]),
    )?;

    let mut tape = Vec::new();
    tree.compile_into(&pool, &mut tape)?;
    tape.extend_from_slice(&tail);
    run(
        "Eager",
        Session::new(&mut pool, &Memory, &tape, 0, vec![], vec![]),
    )?;
    Ok(())
}

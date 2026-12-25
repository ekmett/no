//! Source expressions and the stack compiler for Caller.no.
use super::{Op, Pool, Word};
use std::ops::Range;

/// A borrowed Caller expression. Each occurrence of a variable reads
/// its address, including when two operands share a subtree.
#[derive(Clone, Copy)]
pub enum Expr<'a> {
    Num(Word),
    Var(Word),
    Bin(&'a Expr<'a>, &'a Expr<'a>),
}

/// The guest's literals and addresses are natural numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompileError {
    NegativeLiteral,
    NegativeAddress,
}

impl std::fmt::Display for CompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NegativeLiteral => f.write_str("negative natural literal"),
            Self::NegativeAddress => f.write_str("negative load address"),
        }
    }
}

impl std::error::Error for CompileError {}

enum Pending<'a> {
    Visit(&'a Expr<'a>),
    Add,
}

impl Expr<'_> {
    /// Append this expression in left-to-right evaluation order and return
    /// its instruction range. On error the original code is preserved.
    ///
    /// Supply the pool that owns the expression's words. The resulting
    /// instructions borrow no syntax. Append any caller continuation after
    /// them, then take the desired slice for a [`Session`](super::Session).
    ///
    /// Each occurrence emits one instruction. The work stack grows with
    /// expression depth, independently of the native call stack.
    pub fn compile_into(
        &self,
        pool: &Pool,
        code: &mut Vec<Op>,
    ) -> Result<Range<usize>, CompileError> {
        let start = code.len();
        let mut pending = vec![Pending::Visit(self)];
        while let Some(task) = pending.pop() {
            match task {
                Pending::Visit(Expr::Bin(left, right)) => {
                    // The left value must already be on the stack if
                    // evaluating the right operand suspends.
                    pending.push(Pending::Add);
                    pending.push(Pending::Visit(right));
                    pending.push(Pending::Visit(left));
                }
                Pending::Visit(Expr::Num(n)) => {
                    if pool.negative(*n) {
                        code.truncate(start);
                        return Err(CompileError::NegativeLiteral);
                    }
                    code.push(Op::Push(*n));
                }
                Pending::Visit(Expr::Var(i)) => {
                    if pool.negative(*i) {
                        code.truncate(start);
                        return Err(CompileError::NegativeAddress);
                    }
                    code.push(Op::Load(*i));
                }
                Pending::Add => code.push(Op::Add),
            }
        }
        Ok(start..code.len())
    }
}

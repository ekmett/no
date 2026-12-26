//! Source expressions and the stack compiler for `caller.no`.
use super::{Op, Pool, Word};
use std::{
    collections::{HashMap, HashSet},
    ops::Range,
};

/// A borrowed expression from `caller.no`. Each occurrence of a variable reads
/// its address, including when two operands share a subtree.
#[derive(Clone, Copy)]
pub enum Expr<'a> {
    Num(Word),
    Var(Word),
    Bin(&'a Expr<'a>, &'a Expr<'a>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompileError {
    NegativeLiteral,
    NegativeAddress,
    /// The fully expanded expression and its suffix exceed the requested
    /// limit, or their combined length does not fit in a usize.
    InstructionLimit,
    CyclicExpression,
}

impl std::fmt::Display for CompileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::NegativeLiteral => "negative natural literal",
            Self::NegativeAddress => "negative load address",
            Self::InstructionLimit => "instruction limit exceeded",
            Self::CyclicExpression => "cyclic expression",
        })
    }
}

impl std::error::Error for CompileError {}

fn check(pool: &Pool, op: Op) -> Result<(), CompileError> {
    match op {
        Op::Push(n) if pool.negative(n) => Err(CompileError::NegativeLiteral),
        Op::Load(i) if pool.negative(i) => Err(CompileError::NegativeAddress),
        _ => Ok(()),
    }
}

// A frame retains the parent until both children have been visited.
// Its right child remains pending while the left operand runs.
#[derive(Clone)]
struct Walk<'a> {
    current: Option<&'a Expr<'a>>,
    parents: Vec<(&'a Expr<'a>, Option<&'a Expr<'a>>)>,
}

impl<'a> Walk<'a> {
    fn new(root: &'a Expr<'a>) -> Self {
        Self {
            current: Some(root),
            parents: Vec::new(),
        }
    }

    fn done(&self) -> bool {
        self.current.is_none() && self.parents.is_empty()
    }

    // Return a node exactly when its instruction is ready to emit.
    fn step(&mut self) -> Option<&'a Expr<'a>> {
        if let Some(node) = self.current.take() {
            if let Expr::Bin(left, right) = node {
                self.parents.push((node, Some(right)));
                self.current = Some(left);
                return None;
            }
            return Some(node);
        }
        if let Some(right) = self.parents.last_mut()?.1.take() {
            self.current = Some(right);
            return None;
        }
        self.parents.pop().map(|(node, _)| node)
    }
}

impl Iterator for Walk<'_> {
    type Item = Op;

    fn next(&mut self) -> Option<Op> {
        while !self.done() {
            if let Some(node) = self.step() {
                return Some(node.instruction());
            }
        }
        None
    }
}

#[derive(Clone, Copy)]
struct Cost {
    count: usize,
    peak: usize,
}

/// A bounded initial program. Preparation borrows the syntax and
/// suffix and retains no validation table or expanded instructions.
#[derive(Clone, Copy)]
pub struct Prepared<'a> {
    root: &'a Expr<'a>,
    tail: &'a [Op],
    cost: Cost,
}

impl<'a> Prepared<'a> {
    /// Exact instruction count including the supplied suffix.
    pub fn instruction_count(&self) -> usize {
        self.cost.count + self.tail.len()
    }

    /// Maximum extra stack words needed by the expression itself,
    /// before the caller's suffix starts.
    pub fn expression_peak(&self) -> usize {
        self.cost.peak
    }

    /// Each pass emits every occurrence in source evaluation order.
    pub fn instructions(&self) -> Instructions<'a> {
        Instructions {
            prefix: Some(Walk::new(self.root)),
            tail: self.tail,
            remaining: self.instruction_count(),
        }
    }
}

impl Expr<'_> {
    // Keys remain local to a single immutable syntax traversal.
    fn id(&self) -> usize {
        std::ptr::from_ref(self).addr()
    }

    fn instruction(&self) -> Op {
        match self {
            Self::Num(n) => Op::Push(*n),
            Self::Var(i) => Op::Load(*i),
            Self::Bin(..) => Op::Add,
        }
    }

    /// Append a finite expression in left-to-right evaluation order and
    /// return its instruction range. On error the original code is preserved.
    ///
    /// Supply the pool that owns the expression's words. The resulting
    /// instructions borrow no syntax. Append any caller continuation after
    /// them, then take the desired slice for a [`Session`](super::Session).
    ///
    /// Each occurrence emits one instruction. The work stack and active
    /// ancestor set grow with expression depth. The expanded output must
    /// fit in memory. Use [`Self::prepare`] to bound shared inputs.
    pub fn compile_into(
        &self,
        pool: &Pool,
        code: &mut Vec<Op>,
    ) -> Result<Range<usize>, CompileError> {
        let start = code.len();
        if let Err(err) = self.emit(pool, code) {
            code.truncate(start);
            return Err(err);
        }
        Ok(start..code.len())
    }

    // Retain only the active path. A second edge to a finished
    // expression must emit its code again.
    fn emit(&self, pool: &Pool, code: &mut Vec<Op>) -> Result<(), CompileError> {
        let mut active = HashSet::new();
        let mut walk = Walk::new(self);
        while !walk.done() {
            if let Some(parent @ Expr::Bin(..)) = walk.current {
                if !active.insert(parent.id()) {
                    return Err(CompileError::CyclicExpression);
                }
            }
            let Some(node) = walk.step() else {
                continue;
            };
            let op = node.instruction();
            if let Op::Add = op {
                active.remove(&node.id());
            }
            check(pool, op)?;
            code.push(op);
        }
        Ok(())
    }

    /// Check natural operands and the expanded size without materializing
    /// code. The limit includes the borrowed suffix. Later client segments
    /// remain governed by the session's command horizon. Cycles and
    /// lengths that overflow `usize` fail before any execution.
    ///
    /// The temporary table holds one summary per distinct node. Running
    /// the result still evaluates each occurrence in the original order.
    ///
    /// ```
    /// use no_runtime::{CompileError, Expr, Op, Pool, Word};
    /// let pool = Pool::new();
    /// let x = Expr::Var(Word::small(2));
    /// let pair = Expr::Bin(&x, &x);
    /// let tree = Expr::Bin(&pair, &pair);
    /// let tail = [Op::Push(Word::small(1)), Op::Add];
    /// let plan = tree.prepare(&pool, &tail, 9).unwrap();
    /// assert_eq!(plan.instruction_count(), 9);
    /// assert_eq!(plan.expression_peak(), 3);
    /// assert_eq!(tree.prepare(&pool, &tail, 8).err(), Some(CompileError::InstructionLimit));
    /// ```
    pub fn prepare<'a>(
        &'a self,
        pool: &Pool,
        tail: &'a [Op],
        max_ops: usize,
    ) -> Result<Prepared<'a>, CompileError> {
        let budget = max_ops
            .checked_sub(tail.len())
            .ok_or(CompileError::InstructionLimit)?;
        for &op in tail {
            check(pool, op)?;
        }

        // None marks an unfinished ancestor. An already checked operand
        // contributes its entire cost each time the parent uses it.
        let mut costs: HashMap<usize, Option<Cost>> = HashMap::new();
        let mut walk = Walk::new(self);
        while !walk.done() {
            if let Some(node) = walk.current {
                let key = node.id();
                match costs.get(&key) {
                    Some(None) => return Err(CompileError::CyclicExpression),
                    Some(Some(_)) => {
                        walk.current = None;
                        continue;
                    }
                    None => {
                        if costs.len() == budget {
                            return Err(CompileError::InstructionLimit);
                        }
                        costs.insert(key, None);
                    }
                }
            }
            let Some(node) = walk.step() else { continue };
            let cost = match node {
                Expr::Bin(x, y) => {
                    let l = costs[&x.id()].unwrap();
                    let r = costs[&y.id()].unwrap();
                    let count = l
                        .count
                        .checked_add(r.count)
                        .and_then(|n| n.checked_add(1))
                        .filter(|&n| n <= budget)
                        .ok_or(CompileError::InstructionLimit)?;
                    // The left result remains on the stack throughout y.
                    Cost {
                        count,
                        peak: l.peak.max(1 + r.peak),
                    }
                }
                _ => {
                    check(pool, node.instruction())?;
                    Cost { count: 1, peak: 1 }
                }
            };
            costs.insert(node.id(), Some(cost));
        }
        Ok(Prepared {
            root: self,
            tail,
            cost: costs[&self.id()].unwrap(),
        })
    }
}

/// One logical block of the remaining program, in execution order.
#[derive(Clone, Copy)]
pub enum Block<'a> {
    Expression(&'a Expr<'a>),
    Add,
    Slice(&'a [Op]),
}

/// The exact unexecuted instructions. Cloning a cursor copies only the
/// pending expression path. Comparing cursors can visit every remaining op.
#[derive(Clone)]
pub struct Instructions<'a> {
    prefix: Option<Walk<'a>>,
    tail: &'a [Op],
    remaining: usize,
}

impl<'a> Instructions<'a> {
    pub(super) fn slice(tail: &'a [Op]) -> Self {
        Self {
            prefix: None,
            tail,
            remaining: tail.len(),
        }
    }

    /// Inspect the remaining computation without expanding any subtree.
    /// The final block is the original borrowed slice, possibly empty.
    pub fn visit_blocks(&self, mut visit: impl FnMut(Block<'a>)) {
        if let Some(walk) = &self.prefix {
            if let Some(expr) = walk.current {
                visit(Block::Expression(expr));
            }
            for (_, right) in walk.parents.iter().rev() {
                if let Some(expr) = *right {
                    visit(Block::Expression(expr));
                }
                visit(Block::Add);
            }
        }
        visit(Block::Slice(self.tail));
    }

    /// Visit outstanding additions from the outermost parent inward.
    /// Each parent reports its right operand if that subtree still needs
    /// to run. The returned slice follows all these additions.
    ///
    /// Before the first instruction of a prepared expression, return
    /// `None` without visiting. At a held load the address is already
    /// outside this continuation, even if the next operand repeats it.
    pub fn visit_parents(&self, mut visit: impl FnMut(Option<&'a Expr<'a>>)) -> Option<&'a [Op]> {
        if let Some(walk) = &self.prefix {
            if walk.current.is_some() {
                return None;
            }
            for (_, right) in &walk.parents {
                visit(*right);
            }
        }
        Some(self.tail)
    }

    /// Return the original borrowed remainder when all expression
    /// instructions have been emitted, including in a caller segment.
    pub fn as_slice(&self) -> Option<&'a [Op]> {
        if self.prefix.is_none() {
            Some(self.tail)
        } else {
            None
        }
    }
}

impl Iterator for Instructions<'_> {
    type Item = Op;
    fn next(&mut self) -> Option<Op> {
        if let Some(prefix) = &mut self.prefix {
            let op = prefix.next()?;
            self.remaining -= 1;
            if prefix.done() {
                self.prefix = None;
            }
            return Some(op);
        }
        let (&op, rest) = self.tail.split_first()?;
        self.tail = rest;
        self.remaining -= 1;
        Some(op)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl ExactSizeIterator for Instructions<'_> {}

impl PartialEq for Instructions<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self.as_slice(), other.as_slice()) {
            (Some(xs), Some(ys)) => xs == ys,
            _ if std::ptr::eq(std::ptr::from_ref(self), std::ptr::from_ref(other)) => true,
            _ if self.remaining != other.remaining => false,
            _ => {
                let mut right = other.clone();
                for op in self.clone() {
                    if right.next() != Some(op) {
                        return false;
                    }
                }
                true
            }
        }
    }
}

impl Eq for Instructions<'_> {}

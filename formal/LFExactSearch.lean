import FreshFrontier
import LFExactMatrix
import LFExactPivot
import LFRelative

/- Search the public operand rows. A pending alternative stores only
   a suffix of the choices and the board before this decision. -/
namespace No.LFRelative.ExactCover
set_option autoImplicit false

structure Board where
  cols : List Nat
  rows : List Row
  picked : List Row

def Board.take (b : Board) (n : Nat) (r : Row) : Board :=
  let (cols,rows) := remove n r b.cols b.rows
  ⟨cols,rows,r::b.picked⟩

-- Rows with the same ordered columns remove exactly the same
-- conflicts. The first occurrence retains its original port and
-- alternative ordinal. Count support before this reduction.
def candidates (n k : Nat) (rows : List Row) : List (List Nat × Row) :=
  rows.filterMap fun r =>
    let keys := r.cols n
    if keys.contains k then some (keys,r) else none

def options (n k : Nat) (rows : List Row) :=
  (FreshFrontier.collectWith ∅ (candidates n k rows)).2.map Prod.snd

inductive Task where
  | split (board : Board)
  | choose (board : Board) (rows : List Row)

inductive Step where
  | done (cover : List Row)
  | next (tasks : List Task)

-- With an extra terminal check, even equal columns can describe
-- different proposals. Charge for each replay, including failures.
structure Replay where
  cost : Nat
  accept : List Row → Bool

def Replay.charge (r : Replay) : Task → Nat
  | .split b => if b.cols.isEmpty then r.cost else 0
  | .choose .. => 0

def advance (n : Nat) (task : Task) (replay : Option Replay := none) : Step :=
  match task with
  | .split b =>
    if b.cols.isEmpty then
      if replay.all (fun r => r.accept b.picked) then .done b.picked else .next []
    else
      let k := pivot n b.cols b.rows
      let rs := if replay.isSome then (candidates n k b.rows).map Prod.snd else options n k b.rows
      .next [.choose b rs]
  | .choose _ [] => .next []
  | .choose b (r::rs) =>
    let next := Task.split (b.take n r)
    if rs.isEmpty then .next [next] else .next [next,.choose b rs]

-- Pay for the column scan and full traversals of the listed row
-- incidences. Include measuring, tallying, selecting and filtering.
def mass (rs : List Row) := rs.foldl (fun s r => s+1+r.reads.length) 0

def price : Task → Nat
  | .split b => 1+2*b.cols.length+7*mass b.rows
  | .choose _ [] => 1
  | .choose b (r::_) => 3+2*r.reads.length+2*b.cols.length+2*mass b.rows

-- The outer option records resource exhaustion. A completed negative
-- answer is possible only after all pending alternatives are gone.
abbrev Report := Option (Option (List Row) × Nat)

def walk (n steps fuel : Nat) (tasks : List Task) (replay : Option Replay := none) : Report :=
  match steps,fuel,tasks with
  | _,fuel,[] => some (none,fuel)
  | 0,_,_::_ => none
  | steps+1,fuel,t::ts =>
    let cost := price t + (replay.map (·.charge t)).getD 0
    if cost ≤ fuel then
      match advance n t replay with
      | .done xs => some (some xs,fuel-cost)
      | .next next => walk n steps (fuel-cost) (next ++ ts) replay
    else none

abbrev Ports := List (List (List Nat))

def inside (n : Nat) (ps : Ports) :=
  ps.all fun p => p.all fun rs => rs.all fun i => decide (i < n)

-- Include the input scan, row construction, conflict prefilter and
-- one final sort by port. Pay before allocating columns or rows.
def setup (n : Nat) (ps : Ports) :=
  let k := ps.length
  let work := ps.foldl (fun s p => p.foldl (fun sum r => sum+1+r.length) s) 0
  1 + 2*n + k*(6+k.log2) + 7*work

def initial (n : Nat) (ps : Ports) : Board :=
  let cols := List.range (n+ps.length)
  ⟨cols,clean n cols (matrix ps),[]⟩

def tryBranch (n : Nat) (ps : Ports) (fuel : Nat) : Report :=
  walk n fuel fuel [.split (initial n ps)]

abbrev BranchSearch := Nat → Ports → Nat → Report

-- Share the branch order and work allowance across search strategies.
def searchWith (branch : BranchSearch) (n : Nat) : Select.Layout → Nat → Nat → Result
  | [],_,_ => .absent
  | ps::bs,i,fuel =>
    let cost := setup n ps
    if cost ≤ fuel && inside n ps then
      let budget := fuel-cost
      match branch n ps budget with
      | none => .exhausted
      | some (some xs,_) => .found ⟨i,recover xs⟩
      | some (none,left) => searchWith branch n bs (i+1) left
    else .exhausted

def search := searchWith tryBranch

def solve (n : Nat) (layout : Select.Layout) (fuel : Nat := allowance) : Result :=
  search n layout 0 fuel

#print axioms solve
end No.LFRelative.ExactCover

import RetryReplay
import Lean.Data.Json

open No No.ConflictRanks
private structure Trial where
  credit : Nat
  left : Nat
  status : String
  axes : List (List Int)
  deriving Lean.FromJson

private structure Example where
  size : Nat
  limit : Nat
  delayed : Nat
  spans : List (Int × Int)
  h : Int
  pin : Int
  trials : List Trial
  deriving Lean.FromJson

private def agrees (sample : Example) : Bool := Id.run do
  let s : ZeroProbe.Snapshot := ⟨sample.size,sample.delayed,2^(32*sample.limit)-1,
    Std.HashMap.ofList [(5,1),(6,sample.h),(8,sample.pin)],
    #[.factor (.define ⟨.mul,0,0,1⟩ true),
      .factor (.define ⟨.sub,1,5,2⟩ true),
      .factor (.define ⟨.mul,2,3,4⟩ false),
      .factor (.define ⟨.add,0,6,4⟩ true),
      .factor (.define ⟨.mul,7,9,10⟩ true),
      .factor (.different 7 8)]⟩
  let rs := sample.spans.map fun (lo,hi) => RankedRuns.Span.mk lo hi
  let axes : Table := Std.HashMap.ofList [(7,[⟨0,2⟩]),(0,rs)]
  let fields : DirectedBounds.Divisor.Fields := fun i =>
    if i = 2 then some (some 0,⟨⟨0,1,-1⟩,0,0⟩) else none
  let some j := RankedRuns.rank rs (-1) | return false
  for t in sample.trials do
    let (result,left) := retry s axes fields [(7,0),(0,j)] [2] t.credit
    let (status,rows) := match result with
      | .unresolved => (if left = 0 then "exhausted" else "unknown", [])
      | .empty => ("empty",[])
      | .changed fresh => ("changed",([7,0] : List Nat).filterMap fun (i : Nat) =>
          fresh[i]?.map (fun runs => Int.ofNat i :: RankedRuns.values runs))
    if t.left != left || t.status != status || t.axes != rows then return false
  return true

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.trim.splitOn "\n" do
    let sample ← IO.ofExcept ((Lean.Json.parse line).bind Lean.fromJson?)
    unless agrees sample do throw (IO.userError s!"zero retry mismatch {line}")

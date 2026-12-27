import ChoicePropagation
import LFExactSearch

/- A producer for observations whose labels do not identify a unique
   ordinal. Only the proposed ordinals cross back to the public tests. -/
namespace No.ChoiceRelation
set_option autoImplicit false

namespace Cover
open LFRelative.ExactCover
open Std (TreeMap)

def width (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

def contributes (rank bit : Nat) (flip : Bool) := rank.testBit bit != flip

-- Count both occurrences even if they belong to one selected row.
theorem once {n a b : Nat} (ha : a < n) (hb : b < n) :
    (∀ i < width n, (contributes a i false).toNat + (contributes b i true).toNat = 1) ↔
      a = b := by
  have room : n ≤ 2 ^ width n := by
    unfold width
    split
    · simp; omega
    · have := Nat.lt_log2_self (n:=n-1)
      omega
  constructor
  · intro ok
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases low : i < width n
    · have := ok i low
      cases l : a.testBit i <;> cases r : b.testBit i <;> simp_all [contributes]
    · have big := Nat.le_trans room (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt low))
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha big),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb big)]
  · rintro rfl i _
    cases e : a.testBit i <;> simp [contributes,e]

-- Traverse each side at its original ordinals without allocating
-- an indexed copy of either label list.
@[specialize] def foldPositions {α : Type} (step : α → Nat → Nat → α) :
    List Nat → Nat → α → α
  | [],_,acc => acc
  | k::ks,j,acc => foldPositions step ks (j+1) (step acc k j)

abbrev Blocked := Std.HashSet (Nat × Nat)

-- Only still-live positions can support a later observation. Any
-- surviving occurrence of the label suffices, including a duplicate.
def liveKeys (e : Endpoint) (bad : Blocked) : Std.HashSet Nat :=
  foldPositions (fun keys k j =>
    if bad.contains (e.row,j) then keys else keys.insert k) e.labels 0 ∅

def exclude (e f : Endpoint) (bad : Blocked) : Blocked :=
  let keys := liveKeys f bad
  foldPositions (fun acc k j =>
    if keys.contains k then acc else acc.insert (e.row,j)) e.labels 0 bad

def blocked (ts : List Observation) : Blocked :=
  ts.foldl (fun acc t => exclude t.right t.left (exclude t.left t.right acc)) ∅

def filtered (n : Nat) (ps : Ports) (bad : Blocked) : Board :=
  let b := initial n ps
  {b with rows := if bad.isEmpty then b.rows
                  else b.rows.filter fun r => !bad.contains (r.port,r.choice)}

def supported (n : Nat) (ps : Ports) (ts : List Observation) := filtered n ps (blocked ts)

-- Reserve for indexing the labels and visiting each bit of each
-- endpoint occurrence. Count both ends even on a self observation.
-- Each occurrence pays for a mask lookup, possible key insertion,
-- support lookup and possible exclusion. Reserve two units per cell for filtering
-- the initial board. The solver separately charges for the full matrix.
structure Estimate where
  cost : Nat
  columns : Nat
  scan : Nat

def estimate (ns : List Nat) (ts : List Observation) : Estimate :=
  let sizes := ns.toArray
  ts.foldl (fun e t =>
    let occurrences := t.width sizes
    let bits := width occurrences
    ⟨e.cost + 1 + bits + occurrences * (8 + 3*bits),
     e.columns + bits,e.scan + 1 + occurrences⟩) ⟨3*ns.length + 5*ns.sum,0,0⟩

def preparation (ns : List Nat) (ts : List Observation) := (estimate ns ts).cost

abbrev Reads := Array (List Nat)

def emit (ranks : TreeMap Nat Nat) (offsets : Array Nat) (start bits : Nat)
    (e : Endpoint) (flip : Bool) (reads : Reads) : Reads := Id.run do
  let mut out := reads
  let mut pos := offsets[e.row]?.getD 0
  for label in e.labels do
    let rank := ranks.getD label 0
    for bit in [:bits] do
      if contributes rank bit flip then
        out := out.modify pos ((start + bit) :: ·)
    pos := pos + 1
  return out

def ranks (labels : List Nat) : TreeMap Nat Nat :=
  labels.foldl (fun (m : TreeMap Nat Nat) k => m.insertIfNew k m.size) ∅

-- Rank only keys present in this observation. Its bit column is
-- covered by the left endpoint on one and the right endpoint on zero.
-- Unequal bits leave a hole or a double use. Keep duplicate reads so
-- the same rule applies when the two endpoints select the same row.
def matrix (ns : List Nat) (ts : List Observation) : Nat × Ports := Id.run do
  let offsets := (starts 0 ns).toArray
  let mut reads : Reads := Array.replicate ns.sum []
  let mut cols := 0
  for t in ts do
    let ranks := ranks (t.left.labels ++ t.right.labels)
    let bits := width ranks.size
    reads := emit ranks offsets cols bits t.left false reads
    reads := emit ranks offsets cols bits t.right true reads
    cols := cols + bits
  let mut ports := #[]
  let mut start := 0
  for n in ns do
    ports := ports.push (reads.extract start (start+n)).toList
    start := start+n
  return (cols,ports.toList)

def review (ns : List Nat) (ts : List Observation) : Replay :=
  let k := ns.length
  ⟨k*(4+k.log2) + ts.length + budget ns ts, fun cover =>
    match Propagation.checked ns ts (recover cover) with
    | .found .. => true
    | _ => false⟩

-- Try one tuple in original row order. Each observation is considered
-- when its last endpoint is reached, independently of the label order.
-- The speculative restrictions never enter the board's support mask.
def forward (ns : List Nat) (ts : List Observation) (bad : Blocked) :
    Option (List Nat) := do
  let mut incoming : Array (List (Endpoint × Endpoint)) := Array.replicate ns.length []
  for t in ts do
    let (a,b) := if t.left.row ≤ t.right.row then (t.left,t.right) else (t.right,t.left)
    incoming := incoming.modify b.row ((a,b)::·)
  let mut js : Array Nat := #[]
  for n in ns do
    let mut live := List.replicate n true
    for (a,b) in incoming[js.size]?.getD [] do
      if a.row = b.row then
        live := live.zipWith (· && ·) (a.labels.zipWith (· == ·) b.labels)
      else
        let j ← js[a.row]?
        let k ← a.labels[j]?
        live := live.zipWith (fun ok label => ok && label == k) b.labels
    let j ← live.zipIdx.find? (fun (ok,j) => ok && !bad.contains (js.size,j))
    js := js.push j.2
  return js.toList

-- Reserve the sort, tuple scan and original label lookups on every
-- complete trial. A rejected proposal resumes the pending alternatives.
def resume (ns : List Nat) (ts : List Observation) (n : Nat) (ps : Ports)
    (bad : Blocked) (left : Nat) : Outcome ns ts :=
  let replay := review ns ts
  let branch := fun n ports fuel => walk n fuel fuel [.split (filtered n ports bad)] (some replay)
  match searchWith branch n [ps] 0 left with
  | .found p => Propagation.checked ns ts p.choices
  | .exhausted => .exhausted
  | .absent => .failed

def propose (ns : List Nat) (ts : List Observation) (fuel : Nat) : Outcome ns ts :=
  let work := preparation ns ts
  if work ≤ fuel then
    let (n,ps) := matrix ns ts
    resume ns ts n ps (blocked ts) (fuel-work)
  else .exhausted

-- Only used after graph construction declines. Its unused row, seed
-- and replay reserves cover choosing and checking one tuple. Each
-- unneeded bit column reserved one unit plus three per occurrence
-- (at least two). Spend that margin on one extra observation scan,
-- or skip it. Failure retains every unit for the original cover walk.
def fallback (ns : List Nat) (ts : List Observation) (fuel : Nat) : Outcome ns ts :=
  let e := estimate ns ts
  if e.cost ≤ fuel then
    let (n,ps) := matrix ns ts
    let bad := blocked ts
    let trial := if e.scan ≤ 7*(e.columns-n) then forward ns ts bad else none
    match trial.map (Propagation.checked ns ts) with
    | some (.found xs ok) => .found xs ok
    | _ => resume ns ts n ps bad (fuel-e.cost)
  else .exhausted

end Cover

-- Only certified propagation can refute a public instance. The producer
-- extension reports a missing proposal without claiming impossibility.
def search (ns : List Nat) (ts : List Observation) (fuel : Nat := 1000000) : Outcome ns ts :=
  solveWith ns ts fuel (Cover.fallback ns ts)

#print axioms Cover.once
#print axioms search
end No.ChoiceRelation

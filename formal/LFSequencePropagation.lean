import LFSequenceWindow

/- Propagate bounds only between actual natural synthesis slots.
   The graph contains public query ordinals, never chosen proofs. -/
namespace No.LFSequencePlan.Numerals
set_option autoImplicit false
open LFRelative (Entry)
open LFRelative.Sequence (Query)

def endpoint (ds : Array Entry) (start count i : Nat) : Bool :=
  decide (start ≤ i ∧ i < start+count) && ds[i]?.any (·.ty == .nat)

def edge (ds : Array Entry) (start count : Nat) (qs : Array Query) (j : Nat) :
    Option (Nat × Nat) := do
  let q ← qs[j]?
  guard (q.arity = 0)
  let .app (.app .lt (.atom (a+3))) (.atom (b+3)) := q.goal | failure
  guard (endpoint ds start count a && endpoint ds start count b)
  return (a,b)

-- A vertex enters the queue when its last incoming edge is removed.
-- Unprocessed vertices keep the sentinel rank. Their edges contribute
-- nothing, while independent acyclic components still get their turns.
def schedule (ds : Array Entry) (start count : Nat) (qs : Array Query) :
    Array Nat × List Nat := Id.run do
  let mut out : Array (List (Nat × Nat)) := Array.replicate ds.size []
  let mut degree := Array.replicate ds.size 0
  for j in [:qs.size] do
    let some (a,b) := edge ds start count qs j | continue
    out := out.modify a ((b,j) :: ·)
    degree := degree.modify b Nat.succ
  let mut queue := #[]
  for i in [start:start+count] do
    if degree[i]? == some 0 then queue := queue.push i
  let mut rank := Array.replicate ds.size count
  let mut rev := []
  for k in [:count] do
    let some a := queue[k]? | break
    rank := rank.setIfInBounds a k
    for (b,j) in out[a]?.getD [] do
      if degree[b]? == some 1 then queue := queue.push b
      degree := degree.modify b Nat.pred
      rev := j::rev
  return (rank,rev.reverse)

def ranked (ds : Array Entry) (start count : Nat) (qs : Array Query)
    (rank : Array Nat) (j : Nat) : Option (Nat × Nat) := do
  let (a,b) ← edge ds start count qs j
  let i ← rank[a]?
  let k ← rank[b]?
  guard (i < k ∧ k < count)
  return (a,b)

def liftLower (ds : Array Entry) (start count : Nat) (qs : Array Query)
    (rank : Array Nat) (ws : Windows) (j : Nat) : Windows :=
  match ranked ds start count qs rank j with
  | none => ws
  | some (a,b) =>
    let x := ws[a]?.getD {}
    let y := ws[b]?.getD {}
    ws.insert b {y with lower := max y.lower (x.lower+1)}

def liftUpper (ds : Array Entry) (start count : Nat) (qs : Array Query)
    (rank : Array Nat) (ws : Windows) (j : Nat) : Windows :=
  match ranked ds start count qs rank j with
  | none => ws
  | some (a,b) =>
    let x := ws[a]?.getD {}
    let y := ws[b]?.getD {}
    match y.upper with
    | none => ws
    | some h => ws.insert a {x with upper := some (min (h-1) (x.upper.getD (h-1)))}

def propagate (ds : Array Entry) (start count : Nat) (qs : List Query) : Windows :=
  let table := qs.toArray
  let (rank,ids) := schedule ds start count table
  let ws := ids.foldl (liftLower ds start count table rank) (windows qs)
  ids.reverse.foldl (liftUpper ds start count table rank) ws

#print axioms propagate
end No.LFSequencePlan.Numerals

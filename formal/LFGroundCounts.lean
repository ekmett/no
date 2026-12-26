import LFExactDispatch

/- Look for a cheap active tree before exact cover visits the inactive
   ports. Counts forget the identities of linear inputs. Only a checked
   assignment on the original ports can finish this pass. -/
namespace No.LFRelative.Ground.Counts
set_option autoImplicit false
open ExactCover (Ports)
open Std (HashMap HashSet)

-- Minimum number of active nodes for a given count of linear uses.
-- The quotas are the chosen children's counts in reverse order.
private structure Recipe where
  cost : Nat
  choice : Nat
  quotas : List Nat

private abbrev Costs := HashMap Nat Recipe
-- A step charges before evaluating its continuation. The continuation
-- cannot inspect the budget except to charge for further steps.
private structure Work (α : Type) where
  price : Nat
  after : Nat → Option (α × Nat)
  more : ∀ {fuel x left}, after fuel = some (x,left) →
    ∀ k, after (fuel+k) = some (x,left+k)

private def Work.run {α : Type} (m : Work α) (fuel : Nat) :=
  if m.price ≤ fuel then m.after (fuel-m.price) else none

private theorem Work.run_more {α : Type} (m : Work α) {fuel x left}
    (hit : m.run fuel = some (x,left)) (k : Nat) :
    m.run (fuel+k) = some (x,left+k) := by
  unfold run at *
  split at hit <;> try contradiction
  rw [if_pos (by omega),show fuel+k-m.price = fuel-m.price+k by omega]
  exact m.more hit k

private instance : Monad Work where
  pure x := ⟨0,fun fuel => some (x,fuel),by
    intro fuel y left hit k
    cases hit
    rfl⟩
  bind m f := ⟨m.price,fun fuel => (m.after fuel).bind fun (x,left) => (f x).run left,by
    intro fuel y left hit k
    obtain ⟨⟨x,rest⟩,ok,next⟩ := Option.bind_eq_some_iff.mp hit
    exact Option.bind_eq_some_iff.mpr ⟨_,m.more ok k,(f x).run_more next k⟩⟩

private def spend (n : Nat) : Work Unit := ⟨n,fun fuel => some ((),fuel),by
  intro fuel x left hit k
  cases hit
  rfl⟩

-- Keep earlier arms on ties. During a convolution prefer fewer
-- uses in the last child, independent of hash table iteration order.
private def keep (m : Costs) (k : Nat) (v : Recipe) : Costs :=
  match m[k]? with
  | some old =>
    if old.cost < v.cost || (old.cost == v.cost &&
        (old.choice != v.choice || old.quotas.headD 0 ≤ v.quotas.headD 0)) then m
    else m.insert k v
  | none => m.insert k v

-- Only combine counts actually attained. Reserve the pair visits
-- before entering either loop. No Cartesian list is built.
private def combine (limit : Nat) (a b : Costs) : Work Costs := do
  if a.isEmpty || b.isEmpty then return ∅
  spend (6 * a.size * b.size)
  let mut sums : Costs := ∅
  for (i,x) in a do
    for (j,y) in b do
      if i+j ≤ limit then
        sums := keep sums (i+j) ⟨x.cost+y.cost,x.choice,j::x.quotas⟩
  return sums

-- A live local head adds one trailing charge after its ordered child
-- addresses. Under erasure it has no charge, just like a global.
private def splitRow (sites : Nat) (row : List Nat) : List Nat × Option Nat :=
  match row.getLast? with
  | some i => if i ≥ sites then (row.dropLast,some i) else (row,none)
  | none => ([],none)

private def costs (table : Array Costs) (limit : Nat) (port : List (List Nat)) :
    Work Costs := do
  let mut best : Costs := ∅
  let mut j := 0
  for row in port.tail do
    j := j + 1
    if let [i] := row then
      if i ≥ table.size then
        best := keep best 1 ⟨1,j,[]⟩
        continue
    let (kids,head) := splitRow table.size row
    -- The singleton path above keeps its original cost. Reserve the
    -- additional prefix comparisons for charged applications only.
    if head.isSome then spend (4 * row.length)
    let mut acc : Costs := (∅ : Costs).insert (if head.isSome then 1 else 0) ⟨1,j,[]⟩
    for child in kids do
      acc ← combine limit acc (table[child]?.getD ∅)
      if acc.isEmpty then break
    spend (3 * acc.size)
    for (k,v) in acc do
      best := keep best k v
  return best

private def unused (sites : Nat) (seen : HashSet Nat) (port : List (List Nat)) (kids : List Nat) :
    Option (Nat × Nat) := do
  let mut j := 0
  for row in port.tail do
    j := j + 1
    let (other,some i) := splitRow sites row | continue
    if !seen.contains i && other == kids then return (j,i)
  failure

-- A fresh local can replace the chosen head only when it requests
-- the very same children in the same order. Otherwise fall back.
private def reconstruct (ports : Array (List (List Nat))) (table : Array Costs)
    (limit : Nat) (root : Option Recipe) : Option (List Nat) := do
  let mut needed := (Array.replicate ports.size none).setIfInBounds 0 (some limit)
  let mut seen : HashSet Nat := ∅
  let mut digits := #[0]
  for i in [:ports.size] do
    let some k := ← needed[i]? | do
      digits := digits.push 0
      continue
    let recipe ← if i == 0 then root else table[i]?.bind (·[k]?)
    let port ← ports[i]?
    let (kids,head) := splitRow ports.size (← port[recipe.choice]?)
    if head.isSome then
      let (j,localId) ← unused ports.size seen port kids
      digits := digits.push j
      seen := seen.insert localId
    else
      digits := digits.push recipe.choice
    for child in kids, quota in recipe.quotas.reverse do
      needed := needed.setIfInBounds child (some quota)
  return digits.toList

private structure Proposal where
  guess : Option (List Nat)
  checkFrom : Option Nat := none

-- In the open layout the first port requests the root. All remaining
-- ports name sites, followed in the address space by the linear inputs.
-- A missing root recipe only requests a check on this suffix. The
-- actual certificate must use the original ports, including OFF.
def localShortage (n : Nat) (ps : Ports) (start : Option Nat) : Bool :=
  start.any fun i =>
    ExactCover.obstructed n ps (HashSet.ofList (List.range' i (n-i)))

private def propose (n work : Nat) (ps : Ports) : Work Proposal := do
  -- Reserve the site arrays, both linear traversals and the scan of
  -- alternatives for unused locals. If there is no root recipe, the
  -- latter scan pays for Hall instead. One traversal of the ports
  -- plus construction and traversal of both ranges costs at most
  -- work + 4*n. Combinations are paid separately.
  spend (8*work + 4*n)
  let ports := ps.tail.toArray
  let limit := n - ports.size
  let mut table : Array Costs := Array.replicate ports.size ∅
  for k in [:ports.size] do
    let i := ports.size-1-k
    let best ← costs table limit (ports[i]?.getD [])
    table := table.setIfInBounds i best
  let root := table[0]?.bind (·[limit]?)
  if !table.isEmpty && root.isNone then return ⟨none,some ports.size⟩
  let result := reconstruct ports table limit root
  if result.isSome then spend (6*work + 4*n)
  return { guess := result }

-- Keep the structural limit independent of the caller's remaining
-- fuel. Running out of caller fuel leaves zero for exact cover. A
-- structural cutoff leaves the remainder outside that reservation.
private def inspect (n : Nat) (ps : Ports) (fuel : Nat) : Proposal × Nat :=
  let work := ExactCover.Dispatch.scan ps
  let quota := min (allowance/8) (64*work + 8*n)
  let budget := min quota fuel
  match (propose n work ps).run budget with
  | none => ({ guess := none },fuel-budget)
  | some (result,left) => (result,fuel-budget + min left budget)

def attempt (n : Nat) (ps : Ports) (fuel : Nat) : Option (List Nat) × Nat :=
  let (p,left) := inspect n ps fuel
  (p.guess,left)

def accepts (n : Nat) (ps : Ports) (js : List Nat) : Bool :=
  ExactCover.inside n ps && (ExactCover.Dispatch.assign n ps js).isSome

def solve (n : Nat) (layout : Select.Layout) (fuel : Nat) : ExactCover.Result :=
  match layout with
  | [ps] =>
    let (candidate,left) := inspect n ps fuel
    if localShortage n ps candidate.checkFrom then .absent
    else match candidate.guess with
    | some js =>
      if accepts n ps js then .found ⟨0,js⟩ else ExactCover.Dispatch.solve n layout left
    | none => ExactCover.Dispatch.solve n layout left
  | _ => ExactCover.Dispatch.solve n layout fuel

theorem remaining (n : Nat) (ps : Ports) (fuel : Nat) :
    (attempt n ps fuel).2 ≤ fuel := by
  unfold attempt inspect
  dsimp only
  split <;> dsimp only <;> omega

-- Only the caller running out entirely can interrupt a computation
-- before the structural cutoff. A completed proposal, or a handoff
-- with fuel left, receives the whole increase on a subsequent run.
theorem attempt_more {n fuel left : Nat} {ps : Ports} {js : Option (List Nat)}
    (old : attempt n ps fuel = (js,left)) (done : js.isSome ∨ 0 < left) (extra : Nat) :
    attempt n ps (fuel+extra) = (js,left+extra) := by
  unfold attempt inspect at *
  dsimp only at old ⊢
  generalize ExactCover.Dispatch.scan ps = w at *
  generalize min (allowance/8) (64*w + 8*n) = lim at *
  cases h : (propose n w ps).run (min lim fuel) with
  | none =>
    rw [h] at old
    cases old
    have pos : 0 < fuel - min lim fuel := done.resolve_left (by simp)
    rw [show min lim (fuel+extra) = min lim fuel by omega,h]
    dsimp only
    congr 1
    omega
  | some pair =>
    obtain ⟨result,rest⟩ := pair
    rw [h] at old
    cases old
    let more := min lim (fuel+extra) - min lim fuel
    rw [show min lim (fuel+extra) = min lim fuel + more by omega,
      (propose n w ps).run_more h more]
    dsimp only
    congr 1
    omega

-- Two live function applications with a shared local choice. The
-- second must switch heads without changing its selected child.
#guard Id.run do
  let ps : Ports := [[[0]],[[0],[1,4]],[[1],[2,4],[3,5],[2,5]],[[2],[]],[[3],[]]]
  let (some js,_) := attempt 6 ps allowance | return false
  return js == [0,1,3,1,0] && accepts 6 ps js && !accepts 6 ps [0,1,1,1,0]

-- A live head can spend the last resource. With one more
-- local, each address is still reachable but two compete at a single
-- site. The full-range bound misses this. Use the actual count-pass
-- cost to check both sides of the fuel boundary.
#guard Id.run do
  let ok : Ports := [[[0]],[[0],[1,2,4]],[[1],[]],[[2],[3]]]
  let .found _ := solve 5 [ok] allowance | return false
  let short : Ports := [[[0]],[[0],[1,2,4],[1,2,5]],[[1],[]],[[2],[3]]]
  let (none,left) := attempt 6 short allowance | return false
  let paid := allowance-left
  let .absent := solve 6 [short] paid | return false
  let .exhausted := solve 6 [short] (paid-1) | return false
  return !localShortage 5 ok (some 3) && !ExactCover.overfull 6 short &&
    localShortage 6 short (some 3)

#print axioms solve
#print axioms remaining
#print axioms attempt_more
end No.LFRelative.Ground.Counts

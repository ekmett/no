import LFRelativeHorn

/- Both the negative and constructive checks use the same sparse
   agenda. Its output is a proposal, checked independently by each
   caller. A discovery records the distance and original rule index. -/
namespace No.LFRelative.Horn
set_option autoImplicit false

structure Discovery where
  height : Nat
  reason : Nat
  deriving Repr, DecidableEq

abbrev Table := Array (Option Discovery)

-- Reserve the address space, one counter per clause and both
-- registration and delivery for every productive premise occurrence.
def discover {α β : Type} (out : α → Option Nat) (args : α → List β) (key : β → Nat)
    (limit n : Nat) (cs : List α) (fuel : Nat) : Option Table := do
  guard (n ≤ limit ∧ n ≤ fuel)
  let mut left := fuel - n
  let mut data : Table := Array.replicate n none
  let mut queue : Array Nat := #[]
  let mut pending : Array Nat := #[]
  let mut listeners : Array (List (Nat × Nat)) := Array.replicate n []
  for c in cs do
    guard (0 < left)
    left := left - 1
    -- Constraints have no output. Keep the index of each later rule
    -- without reading the constraint's prerequisites.
    let some target := out c | pending := pending.push 0; continue
    guard (target < n)
    let j := pending.size
    let mut count := 0
    for arg in args c do
      let i := key arg
      guard (i < n ∧ 2 ≤ left)
      left := left - 2
      listeners := listeners.modify i ((j,target) :: ·)
      count := count + 1
    pending := pending.push count
    if count == 0 && data[target]?.join.isNone then
      data := data.setIfInBounds target (some ⟨1,j⟩)
      queue := queue.push target
  -- Repeated prerequisites have separate listeners. An address joins
  -- the FIFO only once. Its final delivery fixes the next height.
  for k in [:n] do
    let some i := queue[k]? | break
    let found ← data[i]?.join
    for (j,target) in (← listeners[i]?) do
      let some (rest+1) := pending[j]? | failure
      pending := pending.setIfInBounds j rest
      if rest == 0 && data[target]?.join.isNone then
        data := data.setIfInBounds target (some ⟨found.height+1,j⟩)
        queue := queue.push target
  return data

def propose (n : Nat) (cs : List Clause) (fuel : Nat) : Option (Array Bool) := do
  return (← discover Clause.out Clause.needs id 4096 n cs fuel).map Option.isNone

#print axioms discover
#print axioms propose

-- The root is last. A duplicate premise is discharged once per
-- occurrence, and the independent cycle stays unseeded.
#guard propose 5 [⟨[1,1],some 2⟩,⟨[0],some 1⟩,⟨[4],some 3⟩,⟨[3],some 4⟩,
    ⟨[],some 0⟩] 20 == some #[false,false,false,true,true]
#guard propose 1 [⟨[0],some 0⟩] 3 == none
#guard propose 1 [⟨[1],some 0⟩] 4 == none
#guard propose 1 [⟨[],some 1⟩] 2 == none

-- A headless constraint neither consumes its premise list nor
-- renumbers the next discovery.
#guard discover Clause.out Clause.needs id 4096 1 [⟨[1],none⟩,⟨[],some 0⟩] 3 ==
  some #[some ⟨1,1⟩]

end No.LFRelative.Horn

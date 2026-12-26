import LFRelativeHorn

/- Propose a set of empty families. Validation against the original
   source remains independent of the rule index and the agenda. -/
namespace No.LFRelative.Horn
set_option autoImplicit false

-- Reserve the address space, one counter per productive clause and
-- both registration and delivery for each premise occurrence. An
-- address enters the queue only when its mark changes from true to false.
def propose (n : Nat) (cs : List Clause) (fuel : Nat) : Option (Array Bool) := do
  guard (n ≤ 4096 ∧ n ≤ fuel)
  let mut left := fuel - n
  let mut mark := Array.replicate n true
  let mut queue : Array Nat := #[]
  let mut pending : Array Nat := #[]
  let mut listeners : Array (List (Nat × Nat)) := Array.replicate n []
  for c in cs do
    guard (0 < left)
    left := left - 1
    -- Constraints with no head cannot produce an address. The
    -- independent validator still checks those constraints.
    let some target := c.out | continue
    guard (target < n)
    let mut count := 0
    for i in c.needs do
      guard (i < n ∧ 2 ≤ left)
      left := left - 2
      listeners := listeners.modify i ((pending.size,target) :: ·)
      count := count + 1
    pending := pending.push count
    if count == 0 && mark[target]?.getD false then
      mark := mark.setIfInBounds target false
      queue := queue.push target
  -- Repeated prerequisites have repeated listeners. One visit to
  -- their address pays down all those occurrences.
  for k in [:n] do
    let some i := queue[k]? | break
    for (j,target) in (← listeners[i]?) do
      let some (rest+1) := pending[j]? | failure
      pending := pending.setIfInBounds j rest
      if rest == 0 && mark[target]?.getD false then
        mark := mark.setIfInBounds target false
        queue := queue.push target
  return mark

#print axioms propose

-- The root is last. A duplicate premise is discharged once per
-- occurrence, and the independent cycle stays unseeded.
#guard propose 5 [⟨[1,1],some 2⟩,⟨[0],some 1⟩,⟨[4],some 3⟩,⟨[3],some 4⟩,
    ⟨[],some 0⟩] 20 == some #[false,false,false,true,true]
#guard propose 1 [⟨[0],some 0⟩] 3 == none
#guard propose 1 [⟨[1],some 0⟩] 4 == none
#guard propose 1 [⟨[],some 1⟩] 2 == none

end No.LFRelative.Horn

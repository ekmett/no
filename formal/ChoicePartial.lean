import ChoiceRows

/- The selected position on the left can require a particular key
   from the right row, or leave that row free. -/
namespace No.ChoiceRelation.Partial
set_option autoImplicit false
open ChoiceTape (Within)

structure Link where
  row : Nat
  labels : List (Option Nat)
  right : Endpoint

def Link.Agrees (l : Link) (js : List Nat) :=
  ∃ j a, js[l.row]? = some j ∧ l.labels[j]? = some a ∧
    ∀ k, a = some k → l.right.lookup js = some k

def Valid (ns : List Nat) (links : List Link) (js : List Nat) :=
  Within ns js ∧ ∀ l ∈ links, l.Agrees js

structure Reduction where
  sizes : List Nat
  tests : List Observation
  lift : List Nat → List Nat

def Link.Fits (l : Link) (ns : List Nat) :=
  ns[l.row]? = some l.labels.length ∧ l.right.Fits ns

-- Zero denotes no demand. Every actual key (including zero) is
-- shifted by one. A total link needs just one usual equality.
def mark : Option Nat → Nat
  | none => 0
  | some k => k+1

def Link.partial (l : Link) := l.labels.contains none

def Link.source (l : Link) : Endpoint := ⟨l.row,l.labels.map mark⟩

def Link.direct (l : Link) : Observation :=
  ⟨l.source,⟨l.right.row,l.right.labels.map Nat.succ⟩⟩

-- For each right position j there are two possible states: j means
-- unrestricted, width+j means the selected key is required. Compare
-- the position separately, preserving duplicate keys on the right.
def Link.keys (l : Link) (i : Nat) : Observation :=
  ⟨l.source,⟨i,List.replicate l.right.labels.length 0 ++ l.right.labels.map Nat.succ⟩⟩

def Link.positions (l : Link) (i : Nat) : Observation :=
  let ids := List.range l.right.labels.length
  ⟨⟨l.right.row,ids⟩,⟨i,ids ++ ids⟩⟩

def Link.pick (l : Link) (js : Array Nat) :=
  let i := js[l.row]?.getD 0
  let j := js[l.right.row]?.getD 0
  if l.labels[i]?.join.isSome then l.right.labels.length + j else j

def extras (links : List Link) :=
  (links.filter Link.partial).map fun l => 2 * l.right.labels.length

def tests : Nat → List Link → List Observation
  | _,[] => []
  | i,l::ls =>
    if l.partial then l.keys i :: l.positions i :: tests (i+1) ls
    else l.direct :: tests i ls

-- Direct links can reach the full gate limit with very few source
-- cells. Carry a reversed accumulator to keep stack use bounded.
private def emit (start : Nat) (links : List Link) :=
  go start links [] where
  go (i : Nat) : List Link → List Observation → List Observation
    | [],acc => acc.reverse
    | l::ls,acc =>
      if l.partial then go (i+1) ls (l.positions i :: l.keys i :: acc)
      else go i ls (l.direct :: acc)

@[csimp] private theorem emit_eq : @tests = @emit := by
  have run (i : Nat) (ls : List Link) (acc : List Observation) :
      emit.go i ls acc = acc.reverse ++ tests i ls := by
    induction ls generalizing i acc with
    | nil => simp [emit.go,tests]
    | cons l ls ih =>
      rw [emit.go,tests]
      split <;> simp [ih]
  funext i ls
  simpa [emit] using (run i ls []).symm

#print axioms emit_eq

def aux (links : List Link) (js : List Nat) :=
  let picks := js.toArray
  (links.filter Link.partial).map fun l => l.pick picks

def reduce (ns : List Nat) (links : List Link) : Reduction :=
  ⟨ns ++ extras links,tests ns.length links,fun js => js ++ aux links js⟩

-- Bound repeated source references before expanding any labels, then
-- charge each auxiliary width and both copies in the new observations.
def references (ns : List Nat) (links : List Link) :=
  let sizes := ns.toArray
  links.foldl (fun n l => n + sizes[l.row]?.getD 0 + sizes[l.right.row]?.getD 0) 0

def lower (ns : List Nat) (links : List Link) : Option Reduction := do
  guard (ns.length ≤ 4095 ∧ ns.sum ≤ 4095 ∧ links.length ≤ 16384)
  guard (ns.all fun n => decide (0 < n))
  let cost := references ns links
  guard (cost ≤ 3 * 16384)
  let sizes := ns.toArray
  guard (links.all fun l => sizes[l.row]? == some l.labels.length &&
    sizes[l.right.row]? == some l.right.labels.length)
  let added := extras links
  guard (ns.sum + added.sum ≤ 4095 ∧ links.length + added.length ≤ 16384 ∧
    cost + 2*added.sum ≤ 3 * 16384)
  return reduce ns links

#print axioms Valid
#print axioms lower
end No.ChoiceRelation.Partial

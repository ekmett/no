import Std

/-!
The mathematical specification of the bounded arithmetic records in
proof/src/record.rs and proof/src/comparison/natural/tiles.rs. The encoding, bounds, field
implementation and cryptographic verifier are separate obligations.
-/
namespace No

abbrev Values := Nat → Nat

inductive Gate where
  | add (x y z : Nat)
  | mul (x y z : Nat)
  | eq (x y : Nat)
  | ne (x y : Nat)
  | lt (x y : Nat)
  | le (x y : Nat)
  deriving DecidableEq

def Gate.reads : Gate → List Nat
  | .add x y z | .mul x y z => [x,y,z]
  | .eq x y | .ne x y | .lt x y | .le x y => [x,y]

def Gate.holds (v : Values) : Gate → Prop
  | .add x y z => v x + v y = v z
  | .mul x y z => v x * v y = v z
  | .eq x y => v x = v y
  | .ne x y => v x ≠ v y
  | .lt x y => v x < v y
  | .le x y => v x ≤ v y

def Accept (gs : List Gate) (v : Values) := ∀ g ∈ gs, g.holds v

theorem congr_gate {v w : Values} (g : Gate)
    (agree : ∀ i ∈ g.reads, v i = w i) : g.holds v ↔ g.holds w := by
  cases g <;> simp [Gate.holds,Gate.reads] at * <;> grind

-- The reuse set can be chosen by any heuristic. Membership does not
-- suffice unless all recorded observations, including the result, agree.
theorem incremental {gs : List Gate} {old new : Values}
    (previous : Accept gs old) (reuse : Gate → Prop)
    (matchReads : ∀ g ∈ gs, reuse g → ∀ i ∈ g.reads, old i = new i)
    (checked : ∀ g ∈ gs, ¬ reuse g → g.holds new) :
    Accept gs new := by
  intro g hg
  by_cases h : reuse g
  · exact (congr_gate g (matchReads g hg h)).mp (previous g hg)
  · exact checked g hg h

-- A producer and its consumer may execute in either order.
theorem independent {gs hs : List Gate} (v : Values) :
    Accept (gs ++ hs) v ↔ Accept gs v ∧ Accept hs v := by
  simp [Accept]
  grind

def Reads (gs : List Gate) (i : Nat) := ∃ g ∈ gs, i ∈ g.reads

-- owner chooses one occurrence per shared wire. Its value must be
-- accepted by every tile observing that wire. Unused wires are immaterial.
theorem glue {I : Type} (gs : List Gate) (tiles : I → List Gate)
    (localValues : I → Values) (owner : Nat → I)
    (cover : ∀ g ∈ gs, ∃ j, g ∈ tiles j)
    (valid : ∀ j, Accept (tiles j) (localValues j))
    (linked : ∀ i j, Reads (tiles j) i → localValues j i = localValues (owner i) i) :
    Accept gs (fun i => localValues (owner i) i) := by
  intro g hg
  obtain ⟨j,h⟩ := cover g hg
  apply (congr_gate (v := localValues j) g ?_).mp (valid j g h)
  intro i hi
  exact linked i j ⟨g,h,hi⟩

-- Declaring a test of order or disequality keeps the exact obligation.
-- No implication from modular equality back to natural equality is used.
variable {F : Type} [Lean.Grind.CommSemiring F]
def Gate.projected (v : Values) (reduce : Nat → F) : Gate → Prop
  | .add x y z => reduce (v x) + reduce (v y) = reduce (v z)
  | .mul x y z => reduce (v x) * reduce (v y) = reduce (v z)
  | .eq x y => reduce (v x) = reduce (v y)
  | .ne x y => v x ≠ v y
  | .lt x y => v x < v y
  | .le x y => v x ≤ v y

theorem project {gs : List Gate} {v : Values} (accepted : Accept gs v)
    (reduce : Nat → F)
    (add : ∀ a b, reduce (a+b) = reduce a + reduce b)
    (mul : ∀ a b, reduce (a*b) = reduce a * reduce b) :
    ∀ g ∈ gs, g.projected v reduce := by
  intro g h
  have ok := accepted g h
  cases g <;> simp [Gate.holds, Gate.projected] at *
  · rw [← add, ok]
  · rw [← mul, ok]
  all_goals grind

#print axioms incremental
#print axioms independent
#print axioms glue
#print axioms project
end No

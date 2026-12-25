import PlanBlocks
import PlanLayouts

/- A connected observation pins one of a bounded number of layouts.
   A complete collection of paths and cycles instead exchanges entire
   rows of names. Both have the same interface to the order tape. -/
namespace No.Pattern

inductive Placement where
  | pinned (ps : List OrderCode.Pins)
  | paths (slots names : Blocks.Paths)
  deriving DecidableEq

namespace Placement
open ChoiceTape (Within)

def empty : Placement → Bool
  | .pinned ps => ps.isEmpty
  | .paths .. => false

def Valid (profile : Nat → List Nat) (xs : List Nat) : Placement → Prop
  | .pinned ps => Layouts.Valid profile xs ps
  | .paths ss ls => Blocks.Valid profile xs ss ls

instance (profile xs p) : Decidable (Valid profile xs p) := by
  cases p <;> unfold Valid <;> infer_instance

abbrev Allowed (profile : Nat → List Nat) (xs : List Nat) (p : Placement) (ys : List Nat) :=
  xs.Perm ys ∧ xs.map profile = ys.map profile ∧
    match p with
    | .pinned ps => ∃ q ∈ ps, OrderCode.Placed q ys
    | .paths ss ls => ∃ us, ls.Perm us ∧ Blocks.Turns profile us (Blocks.lift ss ys)

def seed (profile : Nat → List Nat) (xs : List Nat) : Placement → List Nat
  | .pinned ps => (OrderCode.pin profile xs (ps.headD [])).getD xs
  | .paths ss ls => Blocks.seed profile xs ss ls

def bases (profile : Nat → List Nat) (xs : List Nat) : Placement → List Nat
  | .pinned ps => Layouts.bases profile xs ps
  | .paths ss ls => Blocks.bases profile xs ss ls

def select (profile : Nat → List Nat) (xs : List Nat) : Placement → List Nat → List Nat
  | .pinned ps => Layouts.select profile xs ps
  | .paths ss ls => Blocks.select profile xs ss ls

def rank (profile : Nat → List Nat) (xs : List Nat) : Placement → List Nat → Option (List Nat)
  | .pinned ps => Layouts.rank profile xs ps
  | .paths ss ls => Blocks.rank profile xs ss ls

variable {profile : Nat → List Nat} {xs ys cs : List Nat} {p : Placement}

theorem initial (ok : Valid profile xs p) : Allowed profile xs p (seed profile xs p) := by
  cases p with
  | paths ss ls => exact Blocks.initial ok
  | pinned ps =>
    change Layouts.Valid profile xs ps at ok
    obtain ⟨nd,active,_,each⟩ := ok
    have mem : ps.headD [] ∈ ps := by
      cases ps with
      | nil => contradiction
      | cons => exact List.mem_cons_self
    obtain ⟨spec,has,_⟩ := each _ mem
    obtain ⟨ys,hit⟩ := Option.isSome_iff_exists.mp has
    obtain ⟨perm,labels,done⟩ := OrderCode.pin_sound nd spec hit
    rw [seed,hit,Option.getD_some]
    exact ⟨perm,labels,_,mem,done⟩

theorem run (ok : Valid profile xs p) (paid : Within (bases profile xs p) cs) :
    Allowed profile xs p (select profile xs p cs) ∧
    rank profile xs p (select profile xs p cs) = some cs := by
  cases p with
  | pinned => exact Layouts.run ok paid
  | paths => exact Blocks.run ok paid

theorem complete (ok : Valid profile xs p) (allowed : Allowed profile xs p ys) :
    ∃ cs, Within (bases profile xs p) cs ∧ select profile xs p cs = ys := by
  cases p with
  | pinned => exact Layouts.complete ok allowed
  | paths => exact Blocks.complete ok allowed

theorem rankable (ok : Valid profile xs p) :
    (rank profile xs p ys).isSome ↔ Allowed profile xs p ys := by
  cases p with
  | pinned => exact Layouts.rankable ok
  | paths => exact Blocks.rankable ok

#print axioms initial
#print axioms run
#print axioms complete
#print axioms rankable

end Placement
end No.Pattern

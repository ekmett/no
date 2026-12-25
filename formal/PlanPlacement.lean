import PlanBlocks
import PlanLayouts

/- Partial observations choose compatible placements. Complete path
   and cycle covers exchange entire rows of names. Both expose the
   same interface to the order tape. -/
namespace No.Pattern

inductive Placement where
  | pinned (s : Layouts.Schedule)
  | paths (slots names : Blocks.Paths)
  deriving DecidableEq

namespace Placement
open ChoiceTape (Within)

def empty : Placement → Bool
  | .pinned s => s.source.any List.isEmpty
  | .paths .. => false

def Valid (profile : Nat → List Nat) (xs : List Nat) : Placement → Prop
  | .pinned ps => Layouts.Valid profile xs ps
  | .paths ss ls => Blocks.Valid profile xs ss ls

instance (profile xs p) : Decidable (Valid profile xs p) := by
  cases p <;> unfold Valid <;> infer_instance

abbrev Allowed (profile : Nat → List Nat) (xs : List Nat) (p : Placement) (ys : List Nat) :=
  xs.Perm ys ∧ xs.map profile = ys.map profile ∧
    match p with
    | .pinned s => ∀ r ∈ s.source, ∃ p ∈ r, OrderCode.Placed p.pins ys
    | .paths ss ls => ∃ us, ls.Perm us ∧ Blocks.Turns profile us (Blocks.lift ss ys)

def seed (profile : Nat → List Nat) (xs : List Nat) : Placement → List Nat
  | .pinned ps => Layouts.root profile xs ps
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
  | pinned => exact Layouts.initial ok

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

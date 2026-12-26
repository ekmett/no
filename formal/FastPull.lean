import Wiring
import Std.Data.HashMap.Lemmas

/- Materialize the updates to a wiring form once. Looking up a coefficient
   then avoids traversing a function closure for every prior wire read. -/
namespace No.Wiring
set_option autoImplicit false

variable {F : Type}

private abbrev Sparse (F : Type) := F × Std.HashMap Nat F

private def atWire (base : Nat → F) (i : Nat) : Option F → F
  | none => base i
  | some v => v

private def restore (base : Nat → F) (t : Sparse F) : Form F :=
  ⟨t.1,fun i => atWire base i t.2[i]?⟩

variable [Lean.Grind.Field F] {ι : Type}

-- Start from the incoming coefficient on its first read, then add each
-- further contribution in source order. Table size depends only on the
-- distinct addresses that actually occur.
private def update (base : Nat → F) (t : Sparse F) (s : Source) (k : F) : Sparse F :=
  match s with
  | .zero => t
  | .one => (t.1 + k,t.2)
  | .wire i => (t.1,t.2.alter i fun old => some (atWire base i old + k))

private theorem restore_update (base : Nat → F) (t : Sparse F) (s : Source) (k : F) :
    restore base (update base t s k) = step (restore base t) s k := by
  cases s with
  | zero | one => rfl
  | wire i =>
    simp only [restore,update,step,Form.mk.injEq,true_and]
    funext j
    by_cases h : i = j
    · subst j; simp [atWire,bump]
    simp [Std.HashMap.getElem?_alter,h,Ne.symm h,bump]

private def sparsePull (s : ι → Source) (weight : ι → F) (xs : List ι) (a : Form F) : Form F :=
  restore a.coeff (xs.foldl (fun t x => update a.coeff t (s x) (weight x)) (a.bias,∅))

@[csimp] private theorem pull_eq : @pull = @sparsePull := by
  funext F inst ι s weight xs a
  have agree (ys : List ι) (t : Sparse F) :
      pull s weight ys (restore a.coeff t) =
        restore a.coeff (ys.foldl (fun u x => update a.coeff u (s x) (weight x)) t) := by
    induction ys generalizing t with
    | nil => rfl
    | cons x ys ih =>
      rw [List.foldl_cons,← ih,restore_update]
      rfl
  have start : restore a.coeff (a.bias,∅) = a := by simp [restore,atWire]
  simpa only [start] using agree xs (a.bias,∅)

#print axioms pull_eq
end No.Wiring

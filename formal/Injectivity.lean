import Conversion

/- Cancellation for the core grammar of free type constructors and
   involutive refutation. Arbitrary function applications and equations
   on type families do not occur in this syntax. -/
namespace No.Core
open Ty

def occurs (i : Nat) : Ty → Prop
  | atom j => i = j
  | allTy t => occurs (i+1) t
  | neg t => occurs i t
  | arr a b _ | both a b => occurs i a ∨ occurs i b
  | _ => False

theorem Conv.all_iff {a b} : Conv (allTy a) (allTy b) ↔ Conv a b := by
  simp only [conversion_iff,nf,Ty.allTy.injEq]

theorem Conv.arr_iff {a b c d q r} :
    Conv (arr a b q) (arr c d r) ↔ Conv a c ∧ Conv b d ∧ q = r := by
  simp only [conversion_iff,nf,Ty.arr.injEq]

theorem Conv.both_iff {a b c d} :
    Conv (both a b) (both c d) ↔ Conv a c ∧ Conv b d := by
  simp only [conversion_iff,nf,Ty.both.injEq]

theorem substitution_iff (t : Ty) (σ τ : Nat → Ty) :
    Conv (replaceTy σ t) (replaceTy τ t) ↔
      ∀ i, occurs i t → Conv (σ i) (τ i) := by
  induction t generalizing σ τ with
  | atom => simp [replaceTy,occurs]
  | allTy t ih =>
    rw [replaceTy,replaceTy,Conv.all_iff,ih]
    constructor
    · intro h i used
      exact Conv.raise_iff.mp (h (i+1) used)
    · intro h i used
      cases i with
      | zero => exact .refl
      | succ j => exact Conv.raise_iff.mpr (h j used)
  | neg t ih => exact Conv.neg_iff.trans (ih σ τ)
  | arr _ _ _ i j | both _ _ i j =>
    simp only [replaceTy,Conv.arr_iff,Conv.both_iff,i,j,occurs,and_true]
    grind
  | _ => exact ⟨fun _ _ h => False.elim h, fun _ => .refl⟩

-- An erased parameter still counts when it occurs in the type.
-- Constant families lose their argument, even under nested quantifiers.
theorem family_iff (t a b : Ty) :
    Conv (inst t a) (inst t b) ↔ (occurs 0 t → Conv a b) := by
  rw [inst,inst,substitution_iff]
  constructor
  · exact fun h => h 0
  · intro h i used
    cases i with
    | zero => exact h used
    | succ => exact .refl

theorem congruence (t : Ty) {a b} (h : Conv a b) : Conv (inst t a) (inst t b) :=
  (family_iff t a b).mpr fun _ => h

theorem injective_iff (t : Ty) :
    (∀ a b, Conv (inst t a) (inst t b) → Conv a b) ↔ occurs 0 t := by
  constructor
  · intro cancel
    apply Classical.byContradiction
    intro absent
    have wrong := cancel nat void ((family_iff t nat void).mpr fun h => False.elim (absent h))
    exact (by decide : ¬ Conv nat void) wrong
  · intro used a b h
    exact (family_iff t a b).mp h used

-- A single separated pair is enough to test the property for these
-- expressions. This is not a finite test for arbitrary functions.
theorem probe_iff (t : Ty) :
    ¬ Conv (inst t nat) (inst t void) ↔
      ∀ a b, Conv (inst t a) (inst t b) → Conv a b := by
  rw [injective_iff, family_iff]
  have diff : ¬ Conv nat void := by decide
  exact ⟨fun h => Classical.byContradiction fun absent =>
    h (fun used => False.elim (absent used)),fun used eq => diff (eq used)⟩

#print axioms probe_iff
#print axioms Conv.neg_iff
#print axioms Conv.raise_iff
#print axioms substitution_iff
#print axioms congruence
#print axioms injective_iff
end No.Core

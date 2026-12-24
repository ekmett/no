import Std

/- Sort fragment of No. Inputs are classified *after* substitution and
   conversion. The object language's type and kind are not Lean universes. -/
namespace No.Kernel

inductive Grade where
  | zero | one | many
  deriving DecidableEq, Repr

inductive Class where
  | object | kind
  deriving DecidableEq, Repr

inductive Ty where
  | atom | void | sortTy | top
  | pi (q : Grade) (domain body : Ty)
  | pair (left right : Ty)
  | neg (t : Ty)
  deriving DecidableEq, Repr

open Ty Class

def classify : Ty → Option Class
  | atom | void => some object
  | sortTy => some kind
  | top => none
  | pi q a b => do
      let s ← classify a
      if s = object ∨ q = .zero then classify b else none
  | pair a b => do
      guard (classify a = some object ∧ classify b = some object)
      return object
  | neg a => do
      guard (classify a = some object)
      return object

inductive Rule where
  | cases | unpack | fst | snd | cut
  | dataCase | dataDep | induction | refine | transport | lift
  | app (q : Grade)
  deriving DecidableEq, Repr

inductive Phase where
  | erased | live
  deriving DecidableEq, Repr

-- 'a' and 'b' are projection components, cut operands' common type
-- (a), application domain and instantiated codomain, or requested result (b).
-- Other premises, including branch typing, are separate obligations.
def target (_phase : Phase) (rule : Rule) (a b : Ty) : Option Ty :=
  match rule with
  | .cases | .unpack | .dataCase | .dataDep | .induction | .refine | .transport | .lift =>
      if classify b = some object then some b else none
  | .fst => if classify (pair a b) = some object then some a else none
  | .snd => if classify (pair a b) = some object then some b else none
  | .cut => if classify a = some object then some void else none
  | .app q => if (classify (pi q a b)).isSome then some b else none

theorem pair_parts {a b : Ty} (h : classify (pair a b) = some object) :
    classify a = some object ∧ classify b = some object := by
  simpa [classify, guard, Option.bind_eq_some_iff] using h

/-- Only ordinary application of a kinded product can yield a large result. -/
theorem target_sort {p r a b t} (h : target p r a b = some t) :
    classify t = some object ∨
      ∃ q, r = .app q ∧ t = b ∧ classify (pi q a b) = some kind ∧ classify t = some kind := by
  cases r with
  | app q =>
      simp only [target] at h
      split at h
      · rename_i ok
        cases h
        have eq : classify (pi q a b) = classify b := by
          cases ha : classify a with
          | none => simp [classify, ha] at ok
          | some s =>
            by_cases allow : s = object ∨ q = .zero
            · simp [classify, ha, allow]
            · simp [classify, ha, allow] at ok
        rw [eq] at ok
        cases hb : classify b with
        | none => simp [hb] at ok
        | some s => cases s <;> simp [eq, hb]
      · contradiction
  | fst | snd =>
      left
      simp only [target] at h
      split at h
      · rename_i valid
        cases h
        first | exact (pair_parts valid).1 | exact (pair_parts valid).2
      · contradiction
  | cut =>
      left
      simp only [target] at h
      split at h
      · cases h
        rfl
      · contradiction
  | _ =>
      left
      simp only [target] at h
      split at h
      · cases h
        assumption
      · contradiction

theorem no_large_elimination {p r a b} (small : ∀ q, r ≠ .app q) :
    target p r a b ≠ some sortTy := by
  intro h
  rcases target_sort h with bad | ⟨q, eq, _⟩
  · contradiction
  · exact small q eq

example : classify (pi .zero sortTy (neg atom)) = some object := by decide
example : target .erased .unpack atom sortTy = none := by decide
example : target .live .induction atom (pi .one atom sortTy) = none := by decide
example : target .erased (.app .zero) sortTy sortTy = some sortTy := by decide
example : target .live .cases atom (pi .zero sortTy atom) =
    some (pi .zero sortTy atom) := by decide

#print axioms target_sort
#print axioms no_large_elimination
end No.Kernel

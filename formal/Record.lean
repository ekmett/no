import Air

/- Executable replay of a decoded NO-NAT-1 plan. Slot order is physical
   wire order. The record contains only variable slots. -/
namespace No.Record
open Bridge

abbrev Slots := List (Option Nat)

inductive Binds : Slots → List Nat → List Nat → Prop where
  | nil : Binds [] [] []
  | constant : Binds ws inputs xs → Binds (some k :: ws) inputs (k :: xs)
  | variableSlot : Binds ws inputs xs → Binds (none :: ws) (x :: inputs) (x :: xs)

def fill : Slots → List Nat → Option (List Nat)
  | [], [] => some []
  | [], _ :: _ => none
  | some k :: ws, inputs => (fill ws inputs).map (k :: ·)
  | none :: _, [] => none
  | none :: ws, x :: inputs => (fill ws inputs).map (x :: ·)

theorem fill_iff {ws inputs xs} : fill ws inputs = some xs ↔ Binds ws inputs xs := by
  constructor
  · induction ws generalizing inputs xs with
    | nil =>
      cases inputs <;> simp [fill]
      intro eq
      subst xs
      exact .nil
    | cons w ws ih =>
      cases w with
      | some k =>
        intro h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .constant (ih hv)
      | none =>
        cases inputs with
        | nil => simp [fill]
        | cons x inputs =>
          intro h
          obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .variableSlot (ih hv)
  · intro h
    induction h <;> simp_all [fill]

theorem Binds.width {ws inputs xs} (h : Binds ws inputs xs) : xs.length = ws.length := by
  induction h <;> simp_all

theorem Binds.unique {ws inputs xs ys}
    (hx : Binds ws inputs xs) (hy : Binds ws inputs ys) : xs = ys := by
  exact Option.some.inj (fill_iff.mpr hx |>.symm.trans (fill_iff.mpr hy))

-- Expand before partial application so the lookup closure captures
-- the array. Ordinary inlining can rebuild it on every gate operand.
@[macro_inline] def values (xs : List Nat) : Values :=
  let cells := xs.toArray
  fun i => cells[i]?.getD 0

theorem Binds.literal {slots inputs xs i n} (binding : Binds slots inputs xs)
    (fixed : slots[i]? = some (some n)) : values xs i = n := by
  have hit : xs[i]? = some n := by
    induction binding generalizing i with
    | nil => simp at fixed
    | constant _ ih =>
      cases i with
      | zero => simpa using fixed
      | succ i => exact ih fixed
    | variableSlot _ ih =>
      cases i with
      | zero => simp at fixed
      | succ i => exact ih fixed
  simp [values,hit]

def test (v : Values) : Gate → Bool
  | .add x y z => v x + v y == v z
  | .mul x y z => v x * v y == v z
  | .eq x y => v x == v y
  | .ne x y => v x != v y
  | .lt x y => decide (v x < v y)
  | .le x y => decide (v x ≤ v y)

theorem test_iff (v : Values) (g : Gate) : test v g = true ↔ g.holds v := by
  cases g <;> simp [test, Gate.holds]

structure Plan where
  width : Nat
  slots : Slots
  gates : List Gate
  deriving DecidableEq

def InRange (p : Plan) (xs : List Nat) :=
  (∀ x ∈ xs, x < 2^p.width) ∧
  ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < xs.length

def prepare (p : Plan) (inputs : List Nat) : Option (List Nat) := do
  let xs ← fill p.slots inputs
  -- Empty rows never need the width, even on unvalidated plans.
  guard (xs.isEmpty || (let limit := 2^p.width
                        xs.all fun x => decide (x < limit)))
  let count := xs.length
  guard (p.gates.all fun g => g.reads.all fun i => decide (i < count))
  return xs

def check (p : Plan) (inputs : List Nat) : Bool :=
  match prepare p inputs with
  | none => false
  | some xs => p.gates.all (test (values xs))

/-- Return the exact checked cells, in physical slot order. -/
def checkedValues (p : Plan) (words : List Nat) : Option (Array Nat) := do
  let xs ← prepare p words
  let cells := xs.toArray
  guard (p.gates.all (test fun i => cells[i]?.getD 0))
  return cells

theorem checkedValues_iff {p : Plan} {words : List Nat} {a : Array Nat} :
    checkedValues p words = some a ↔
      ∃ xs, prepare p words = some xs ∧ check p words = true ∧ xs.toArray = a := by
  cases h : prepare p words <;> simp [checkedValues,check,h,guard,values,Option.bind_eq_some_iff]

theorem prepare_iff {p : Plan} {inputs xs} :
    prepare p inputs = some xs ↔ Binds p.slots inputs xs ∧ InRange p xs := by
  unfold prepare InRange
  have vacant (xs : List Nat) (f : Nat → Bool) : (xs.isEmpty || xs.all f) = xs.all f := by
    cases xs <;> rfl
  simp only [vacant]
  simp [guard, Option.bind_eq_some_iff, fill_iff, List.all_eq_true]
  <;> grind

theorem check_iff {p : Plan} {inputs} :
    check p inputs = true ↔ ∃ xs, Binds p.slots inputs xs ∧ InRange p xs ∧
      Accept p.gates (values xs) := by
  unfold check
  cases h : prepare p inputs with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨xs, bound, ranges, _⟩
    have := prepare_iff.mpr (And.intro bound ranges)
    rw [h] at this
    contradiction
  | some xs =>
    obtain ⟨bound, ranges⟩ := prepare_iff.mp h
    rw [List.all_eq_true]
    constructor
    · intro yes
      exact ⟨xs, bound, ranges, fun g hg => (test_iff _ _).mp (yes g hg)⟩
    · rintro ⟨ys, other, _, ok⟩ g hg
      rw [bound.unique other]
      exact (test_iff _ _).mpr (ok g hg)

theorem range_ok {p : Plan} {xs} (h : InRange p xs) :
    RangeOK p.gates (values xs) p.width := by
  intro g hg i hi
  have valid := h.2 g hg i hi
  simp [values, valid]
  exact h.1 _ (List.getElem_mem valid)

/-- Rejected equations of a well-formed record inherit the full-domain
    arithmetic proof bound. Malformed inputs fail during preparation. -/
theorem rejected_count {p : Plan} {inputs xs qs}
    (prepared : prepare p inputs = some xs) (rejected : check p inputs = false)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ (K : Type) (field : Lean.Grind.Field K),
        @Air.Realized K field p.gates (values xs) q) :
    qs.length ≤ (bits p.width p.gates - 1) / 253 := by
  obtain ⟨bound, ranges⟩ := prepare_iff.mp prepared
  apply Air.false_trace_count (range_ok ranges) _ sep large passes
  intro ok
  have success := (check_iff (p := p) (inputs := inputs)).mpr ⟨xs, bound, ranges, ok⟩
  rw [rejected] at success
  contradiction

#print axioms checkedValues_iff
#print axioms fill_iff
#print axioms Binds.unique
#print axioms prepare_iff
#print axioms check_iff
#print axioms rejected_count
end No.Record

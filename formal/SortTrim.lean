import Std

namespace No.SortTrim

def Path (ids : List Nat) (dom cod : Nat → Nat) : Nat → List Nat → Nat → Prop
  | i, [], o => i = o
  | i, j :: js, o => j ∈ ids ∧ i = dom j ∧ Path ids dom cod (cod j) js o

def keep (f r : Std.HashSet Nat) (dom cod : Nat → Nat) (j : Nat) :=
  f.contains (dom j) && r.contains (cod j)

def retain (f r : Std.HashSet Nat) (x y i : Nat) :=
  i == x || i == y || (f.contains i && r.contains i)

structure Closed (ids : List Nat) (dom cod : Nat → Nat) (x y : Nat)
    (f r : Std.HashSet Nat) : Prop where
  start : x ∈ f
  finish : y ∈ r
  forward : ∀ j ∈ ids, dom j ∈ f → cod j ∈ f
  backward : ∀ j ∈ ids, cod j ∈ r → dom j ∈ r

variable {ids : List Nat} {dom cod : Nat → Nat} {x y : Nat} {f r : Std.HashSet Nat}

private theorem Closed.suffix (h : Closed ids dom cod x y f r) {i : Nat} {js : List Nat}
    (p : Path ids dom cod i js y) : i ∈ r := by
  induction js generalizing i with
  | nil => exact (show i = y from p) ▸ h.finish
  | cons j js ih =>
    obtain ⟨mem, rfl, rest⟩ := p
    exact h.backward j mem (ih rest)

/-- Forward and backward closure suffice to preserve each exact label sequence. -/
theorem Closed.path (h : Closed ids dom cod x y f r) (xs : List Nat) :
    Path (ids.filter (keep f r dom cod)) dom cod x xs y ↔ Path ids dom cod x xs y := by
  induction xs generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [Path, List.mem_filter, keep, Bool.and_eq_true, Std.HashSet.contains_iff_mem]
    constructor
    · rintro ⟨⟨mem, _⟩, eq, rest⟩
      exact ⟨mem, eq, (ih { h with start := h.forward j mem (eq ▸ h.start) }).mp rest⟩
    · rintro ⟨mem, eq, rest⟩
      have src : dom j ∈ f := eq ▸ h.start
      exact ⟨⟨mem, src, h.suffix rest⟩, eq, (ih { h with start := h.forward j mem src }).mpr rest⟩

theorem Closed.ends (h : Closed ids dom cod x y f r) {j : Nat}
    (mem : j ∈ ids.filter (keep f r dom cod)) :
    retain f r x y (dom j) ∧ retain f r x y (cod j) := by
  simp only [List.mem_filter, keep, Bool.and_eq_true, Std.HashSet.contains_iff_mem] at mem
  obtain ⟨edge, src, dst⟩ := mem
  simp only [retain, Bool.or_eq_true, Bool.and_eq_true, Std.HashSet.contains_iff_mem]
  exact ⟨.inr ⟨src, h.backward j edge dst⟩, .inr ⟨h.forward j edge src, dst⟩⟩

#print axioms Closed.path
#print axioms Closed.ends
end No.SortTrim

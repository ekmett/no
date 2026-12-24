import Record

/- Scalar clauses after inlining, sharing and wire assignment in src/air.rs.
   Each equality is over naturals with a separately bounded result wire. -/
namespace No.Lowering
open Record

inductive Atom where
  | nat (x : Nat)
  | eq (x y : Nat)
  | ne (x y : Nat)
  | lt (x y : Nat)
  | le (x y : Nat)
  | gt (x y : Nat)
  | ge (x y : Nat)
  | between (lo hi x : Nat)
  | add (x y z : Nat)
  | sub (x y z : Nat)
  | mul (x y z : Nat)
  | square (x z : Nat)

def Atom.holds (v : Values) : Atom → Prop
  | .nat _ => True
  | .eq x y => v x = v y
  | .ne x y => v x ≠ v y
  | .lt x y => v x < v y
  | .le x y => v x ≤ v y
  | .gt x y => v x > v y
  | .ge x y => v x ≥ v y
  | .between lo hi x => v lo ≤ v x ∧ v x ≤ v hi
  | .add x y z => v z = v x + v y
  | .sub x y z => v y ≤ v x ∧ v z = v x - v y
  | .mul x y z => v z = v x * v y
  | .square x z => v z = v x ^ 2

def emit : Atom → List Gate
  | .nat _ => []
  | .eq x y => [.eq x y]
  | .ne x y => [.ne x y]
  | .lt x y => [.lt x y]
  | .le x y => [.le x y]
  | .gt x y => [.lt y x]
  | .ge x y => [.le y x]
  | .between lo hi x => [.le lo x, .le x hi]
  | .add x y z => [.add x y z]
  | .sub x y z => [.add z y x]
  | .mul x y z => [.mul x y z]
  | .square x z => [.mul x x z]

theorem emit_iff (v : Values) (a : Atom) : Accept (emit a) v ↔ a.holds v := by
  cases a <;> simp [Accept, emit, Gate.holds, Atom.holds, Nat.pow_two] <;> grind

def Models (body : List Atom) (v : Values) := ∀ a ∈ body, a.holds v

theorem flat_iff (body : List Atom) (v : Values) :
    Accept (body.flatMap emit) v ↔ Models body v := by
  induction body with
  | nil => simp [Accept, Models]
  | cons a rest ih =>
    rw [List.flatMap_cons, independent, emit_iff, ih]
    simp [Models]

structure Program where
  width : Nat
  slots : Slots
  body : List Atom

def compile (p : Program) : Plan := ⟨p.width, p.slots, p.body.flatMap emit⟩

-- Separate the front-end's address allocation obligation from its
-- arithmetic meaning. Unused natural declarations emit no reads.
def Resolved (p : Program) :=
  ∀ a ∈ p.body, ∀ g ∈ emit a, ∀ i ∈ g.reads, i < p.slots.length

def Satisfies (p : Program) (inputs : List Nat) :=
  ∃ xs, Binds p.slots inputs xs ∧ (∀ x ∈ xs, x < 2^p.width) ∧ Models p.body (values xs)

theorem compile_iff {p : Program} (scope : Resolved p) (inputs : List Nat) :
    check (compile p) inputs = true ↔ Satisfies p inputs := by
  rw [check_iff]
  constructor
  · rintro ⟨xs, bound, rangeOK, ok⟩
    exact ⟨xs, bound, rangeOK.1, (flat_iff _ _).mp ok⟩
  · rintro ⟨xs, bound, fit, ok⟩
    refine ⟨xs, bound, ⟨fit, ?_⟩, (flat_iff _ _).mpr ok⟩
    intro g hg i hi
    obtain ⟨a, ha, hga⟩ := List.mem_flatMap.mp hg
    rw [bound.width]
    exact scope a ha g hga i hi

/-- The full-domain trace bound now concerns the original resolved
    arithmetic clauses rather than only the gate list. -/
theorem invalid_count {p : Program} {inputs xs qs}
    (scope : Resolved p) (wrong : ¬ Satisfies p inputs)
    (prepared : prepare (compile p) inputs = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ (K : Type) (field : Lean.Grind.Field K),
        @Air.Realized K field (compile p).gates (values xs) q) :
    qs.length ≤ (Bridge.bits p.width (compile p).gates - 1) / 253 := by
  have reject : check (compile p) inputs = false := by
    cases h : check (compile p) inputs with
    | false => rfl
    | true => exact False.elim (wrong ((compile_iff scope inputs).mp h))
  exact rejected_count prepared reject sep large passes

#print axioms emit_iff
#print axioms compile_iff
#print axioms invalid_count
end No.Lowering

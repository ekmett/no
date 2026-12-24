import Lowering

/- The resolved statement for examples/pythagoras.no. Constants, wire
   order and all sharing are fixed. The decoded correspondence is tested
   separately against --air for each supported width. -/
namespace No.Triangle
open Record Lowering

def program (w : Nat) : Program where
  width := w
  slots := [none, none, some 25, some 1, some 24, none, none, none, none]
  body := [.between 3 4 0, .between 3 4 1, .lt 0 1, .square 2 5,
           .square 0 6, .square 1 7, .add 6 7 8, .eq 8 5]

theorem resolved (w : Nat) : Resolved (program w) := by
  simp [Resolved, program, emit, Gate.reads]

def statement (a b : Nat) : Prop :=
  1 ≤ a ∧ a ≤ 24 ∧ 1 ≤ b ∧ b ≤ 24 ∧ a < b ∧ a^2 + b^2 = 25^2

private theorem meaning (w a b h x y s : Nat) :
    Models (program w).body (values [a,b,25,1,24,h,x,y,s]) ↔
      statement a b ∧ h = 625 ∧ x = a^2 ∧ y = b^2 ∧ s = 625 := by
  simp [Models, program, Atom.holds, values, statement]
  <;> grind

theorem witness_iff {w : Nat} (wide : 16 ≤ w) (a b h x y s : Nat) :
    Satisfies (program w) [a,b,h,x,y,s] ↔
      statement a b ∧ h = 625 ∧ x = a^2 ∧ y = b^2 ∧ s = 625 := by
  have binding : Binds (program w).slots [a,b,h,x,y,s] [a,b,25,1,24,h,x,y,s] :=
    fill_iff.mp rfl
  constructor
  · rintro ⟨xs, hx, _, ok⟩
    rw [hx.unique binding] at ok
    exact (meaning w a b h x y s).mp ok
  · intro good
    refine ⟨_, binding, ?_, (meaning w a b h x y s).mpr good⟩
    have lower := Nat.pow_le_pow_right (by decide : 0 < 2) wide
    unfold statement at good
    simp [program]
    <;> omega

theorem checked_iff {w : Nat} (wide : 16 ≤ w) (a b : Nat) :
    (∃ h x y s, check (compile (program w)) [a,b,h,x,y,s] = true) ↔ statement a b := by
  constructor
  · rintro ⟨h,x,y,s,ok⟩
    exact ((witness_iff wide a b h x y s).mp ((compile_iff (resolved w) _).mp ok)).1
  · intro ok
    exact ⟨625,a^2,b^2,625,(compile_iff (resolved w) _).mpr
      ((witness_iff wide a b _ _ _ _).mpr ⟨ok,rfl,rfl,rfl,rfl⟩)⟩

theorem only_two {a b : Nat} (ok : statement a b) :
    (a = 7 ∧ b = 24) ∨ (a = 15 ∧ b = 20) := by
  unfold statement at ok
  have possible : ∀ x y : Fin 25, 1 ≤ x.val → x.val < y.val →
      x.val^2 + y.val^2 = 625 → (x.val = 7 ∧ y.val = 24) ∨ (x.val = 15 ∧ y.val = 20) := by
    decide +kernel
  exact possible ⟨a,by omega⟩ ⟨b,by omega⟩ ok.1 ok.2.2.2.2.1 ok.2.2.2.2.2

-- At 256 bits the public residual bound allows at most two distinct
-- 254-bit prime divisors of the same nonzero residual.
theorem wrong_pair_count {a b h x y s : Nat} {xs qs}
    (wrong : ¬ ((a = 7 ∧ b = 24) ∨ (a = 15 ∧ b = 20)))
    (prepared : prepare (compile (program 256)) [a,b,h,x,y,s] = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ (K : Type) (field : Lean.Grind.Field K),
        @Air.Realized K field (compile (program 256)).gates (values xs) q) :
    qs.length ≤ 2 := by
  have bad : ¬ Satisfies (program 256) [a,b,h,x,y,s] :=
    fun sat => wrong (only_two ((witness_iff (by decide : 16 ≤ 256) _ _ _ _ _ _).mp sat).1)
  exact invalid_count (resolved 256) bad prepared sep large passes

#print axioms checked_iff
#print axioms only_two
#print axioms wrong_pair_count
end No.Triangle

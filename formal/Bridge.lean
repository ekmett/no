import Replay
import Projection

/- Connect the exact gate judgment, a linked modular column, and the
   public divisor bound. All comparisons other than equality stay exact. -/
namespace No.Bridge

def exponent (w : Nat) : Gate → Nat
  | .eq .. => w
  | .add .. => w + 1
  | .mul .. => 2 * w
  | _ => 0

def bits (w : Nat) : List Gate → Nat
  | [] => 0
  | g :: gs => max (exponent w g) (bits w gs)

theorem bits_least {w : Nat} {gs : List Gate} {b : Nat} :
    bits w gs ≤ b ↔ ∀ g ∈ gs, exponent w g ≤ b := by
  induction gs <;> simp_all [bits, Nat.max_le]

def RangeOK (gs : List Gate) (v : Values) (w : Nat) :=
  ∀ g ∈ gs, ∀ i ∈ g.reads, v i < 2 ^ w

def Linked (gs : List Gate) (v f : Values) (q : Nat) :=
  ∀ g ∈ gs, ∀ i ∈ g.reads, f i = v i % q

def Check (q : Nat) (v f : Values) : Gate → Prop
  | .add x y z => (f x + f y) % q = f z
  | .mul x y z => (f x * f y) % q = f z
  | .eq x y => f x = f y
  | .lt x y => v x < v y
  | .le x y => v x ≤ v y
  | .ne x y => v x ≠ v y

def Pass (gs : List Gate) (v f : Values) (q : Nat) :=
  Linked gs v f q ∧ ∀ g ∈ gs, Check q v f g

theorem complete {gs : List Gate} {v f : Values} {q : Nat}
    (h : Accept gs v) (link : Linked gs v f q) : Pass gs v f q := by
  refine ⟨link, ?_⟩
  intro g hg
  have ok := h g hg
  have l := link g hg
  cases g <;> simp [Gate.holds, Gate.reads, Check] at *
  · rw [l.1, l.2.1, l.2.2, ← Nat.add_mod, ok]
  · rw [l.1, l.2.1, l.2.2, ← Nat.mul_mod, ok]
  · rw [l.1, l.2, ok]
  all_goals assumption

def gap (x y : Nat) := (x - y) + (y - x)

theorem divides {x y q : Nat} (eq : x % q = y % q) : q ∣ gap x y := by
  have hx := Nat.mod_add_div x q
  have hy := Nat.mod_add_div y q
  rw [eq] at hx
  have dx : x - y = q * (x / q) - q * (y / q) := by omega
  have dy : y - x = q * (y / q) - q * (x / q) := by omega
  rw [gap, dx, dy]
  exact Nat.dvd_add (Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    (Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))

def residual (v : Values) : Gate → Nat
  | .add x y z => gap (v x + v y) (v z)
  | .mul x y z => gap (v x * v y) (v z)
  | .eq x y => gap (v x) (v y)
  | _ => 0

theorem bounded {g : Gate} {v : Values} {w : Nat}
    (h : ∀ i ∈ g.reads, v i < 2 ^ w) : residual v g < 2 ^ exponent w g := by
  cases g <;> simp [Gate.reads, residual, exponent, gap] at *
  · exact (Projection.residual_bound h.1 h.2.1 h.2.2).2.1
  · exact (Projection.residual_bound h.1 h.2.1 h.2.2).1
  · exact (Projection.residual_bound h.1 h.2 h.1).2.2

theorem failed_gate {g : Gate} {q : Nat} {v f : Values}
    (link : ∀ i ∈ g.reads, f i = v i % q)
    (checked : Check q v f g) (fail : ¬ g.holds v) :
    0 < residual v g ∧ q ∣ residual v g := by
  cases g <;> simp [Gate.holds, Gate.reads, Check, residual] at *
  · rw [link.1, link.2.1, link.2.2, ← Nat.add_mod] at checked
    exact ⟨by unfold gap; omega, divides checked⟩
  · rw [link.1, link.2.1, link.2.2, ← Nat.mul_mod] at checked
    exact ⟨by unfold gap; omega, divides checked⟩
  · rw [link.1, link.2] at checked
    exact ⟨by unfold gap; omega, divides checked⟩
  all_goals omega

-- Any public bound on the retained residuals suffices. The assignment
-- and the failing equation stay fixed across all characteristics.
theorem accepted_count_of_bound {gs : List Gate} {v : Values} {B : Nat} {qs : List Nat}
    (small : ∀ g ∈ gs, residual v g < 2^B) (falseRecord : ¬ Accept gs v)
    (sep : qs.Pairwise Nat.Coprime) (large : ∀ q ∈ qs, 2 ^ 253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ f, Pass gs v f q) :
    qs.length ≤ (B - 1) / 253 := by
  unfold Accept at falseRecord
  obtain ⟨g, hg, wrong⟩ := Classical.not_forall.mp falseRecord |>.imp
    (fun _ h => Classical.not_imp.mp h)
  have all : ∀ q ∈ qs, 0 < residual v g ∧ q ∣ residual v g := by
    intro q hq
    obtain ⟨f, link, checked⟩ := passes q hq
    exact failed_gate (link g hg) (checked g hg) wrong
  cases qs with
  | nil => simp
  | cons q qs =>
    exact Projection.no_nat_count (all q (by simp)).1 (small g hg) sep large
      (fun p hp => (all p hp).2)

/-- A single fixed assignment fails. Every linked column that passes
    the modular check must use one of the few possible characteristics.
    There is no multiplicative factor for the number of gates. -/
theorem accepted_count {gs : List Gate} {v : Values} {w : Nat} {qs : List Nat}
    (rangeOK : RangeOK gs v w) (falseRecord : ¬ Accept gs v)
    (sep : qs.Pairwise Nat.Coprime) (large : ∀ q ∈ qs, 2 ^ 253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ f, Pass gs v f q) :
    qs.length ≤ (bits w gs - 1) / 253 := by
  apply accepted_count_of_bound _ falseRecord sep large passes
  intro g hg
  have small := bounded (rangeOK g hg)
  have le : exponent w g ≤ bits w gs := bits_least.mp (Nat.le_refl _) g hg
  exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) le)

/-- Deterministic variant when sufficiently many linked projections of
    one assignment have been checked. Selection need not be random here. -/
theorem enough {gs : List Gate} {v : Values} {w : Nat} {qs : List Nat}
    (rangeOK : RangeOK gs v w)
    (sep : qs.Pairwise Nat.Coprime) (large : ∀ q ∈ qs, 2 ^ 253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ f, Pass gs v f q)
    (count : (bits w gs - 1) / 253 < qs.length) : Accept gs v := by
  apply Classical.byContradiction
  intro fail
  exact Nat.not_le.mpr count (accepted_count rangeOK fail sep large passes)

#print axioms accepted_count_of_bound
#print axioms enough
#print axioms bits_least
#print axioms complete
#print axioms bounded
#print axioms failed_gate
#print axioms accepted_count
end No.Bridge

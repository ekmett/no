import GoldTrial

/- Charging the linked trial when the early challenge has conditional
   point mass at most 1/p³. An encoding alone does not supply this law. -/
namespace No.GoldRate
open GoldSample LinkedTrial GoldTrial EarlyRows
open Extraction (lost)
abbrev Axis := PaddingMask.Column
def axes : List Axis := [.x,.y,.z]

def columns : List (Column Axis) :=
  (List.finRange 8).map Column.bit ++ axes.map Column.late ++
    axes.flatMap fun j => (List.finRange 8).map (Column.acc j)

-- Match the Rust batch order. Visit every initial value first, then
-- every transition. Within each block use X, Y, Z and low limbs first.
def rules : List (Rule Axis) :=
  (List.finRange 8).map Rule.bit ++ axes.map Rule.late ++
    axes.flatMap (fun j => (List.finRange 8).map (Rule.init j)) ++
    axes.flatMap (fun j => (List.finRange 8).map (Rule.step j))

private theorem each (a : Axis) : a ∈ axes := by cases a <;> simp [axes]

private theorem limb (k : Fin 8) : k ∈ List.finRange 8 :=
  List.mem_iff_getElem.mpr ⟨k.val,by simp,by simp⟩

theorem complete : (∀ c, c ∈ columns) ∧ (∀ r, r ∈ rules) := by
  constructor
  · intro c
    cases c <;> simp [columns,each,limb]
  · intro r
    cases r <;> simp [rules,each,limb]

theorem sizes (h : Nat) :
    columns.length = 35 ∧ rules.length = 59 ∧
    EarlyRun.weightsCount (Mode.masked h).localOnly columns rules = 177 ∧
    EarlyRun.weightsCount Mode.plain.localOnly columns rules = 188 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

abbrev N := Goldilocks.p^3
private abbrev D := N*2^134

-- Bound the two proof costs on a shared denominator. Round the
-- numerator upward and the denominator downward before evaluating.
private def upper (size den r k : Nat) :=
  2^253*r*den +
  max (2^253*2^253*EarlyRun.cost size k 188)
    (25*((lost r+1)*(2^253*den)) + (2*r*(2^253*den)+2^119*(2^253*den)))

private def lower := 2^253 * (outsideSize (2^15) 9*D)

variable {n k w m A cols ex : Nat}

private theorem monotone (le : k ≤ w) : lost k ≤ lost w := by unfold lost; omega

private theorem charge {size den r : Nat} (width : cols ≤ 25)
    (late : n ≤ r) (early : k ≤ w) (count : m ≤ 188) :
    cost A 0 n den (EarlyRun.cost size k m) cols ex ≤ upper size den r w := by
  have u : outsideSize n ex ≤ 2^253 := by unfold outsideSize; omega
  have frac := Nat.mul_le_mul_right den u
  have left : EarlyRun.cost size k m ≤ EarlyRun.cost size w 188 := by
    unfold EarlyRun.cost
    exact Nat.add_le_add
      (Nat.mul_le_mul count (Nat.mul_le_mul_right _ (Nat.add_le_add_right (monotone early) _)))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ early)) _)
  unfold cost upper
  simp only [Nat.mul_zero,Nat.zero_add]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le n 1) late)))
  refine Nat.max_le.mpr ⟨Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ u) left) (Nat.le_max_left ..),
    Nat.le_trans ?_ (Nat.le_max_right ..)⟩
  exact Nat.add_le_add
    (Nat.mul_le_mul width (Nat.mul_le_mul (Nat.add_le_add_right (monotone late) _) frac))
    (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ late) frac)
      (Nat.mul_le_mul_left _ frac))

private theorem general : 2^155 * upper N D (2^15) (2^30) ≤ (2^21+1) * lower := by decide
private theorem smaller : 2^167 * upper N D (2^15) (2^18) ≤ (2^33+1) * lower := by decide

private theorem estimate {f r successes total : Nat}
    (width : cols ≤ 25) (avoid : ex ≤ 9)
    (late : n ≤ 2^15) (early : k ≤ w) (count : m ≤ 188)
    (numeric : f * upper N D (2^15) w ≤ r * lower)
    (le : 2^253*(outsideSize n ex*D)*successes ≤ cost A 0 n D (EarlyRun.cost N k m) cols ex*total) :
    f*successes ≤ r*total := by
  have small := Nat.mul_le_mul avoid late
  have den : lower ≤ 2^253*(outsideSize n ex*D) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold outsideSize; omega))
  have h : lower*successes ≤ upper N D (2^15) w * total :=
    Nat.le_trans (Nat.mul_le_mul_right _ den)
      (Nat.le_trans le (Nat.mul_le_mul_right _ (charge width late early count)))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < lower)
  rw [Nat.mul_left_comm lower f, Nat.mul_left_comm lower r]
  apply Nat.le_trans (Nat.mul_le_mul_left f h)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ numeric

-- A shared upper bound covers both the 16-column and 25-column
-- checks, even with both extension cosets excluded.
theorem rates {successes total : Nat} (width : cols ≤ 25) (avoid : ex ≤ 9)
    (late : n ≤ 2^15) (early : k ≤ 2^30) (count : m ≤ 188)
    (le : 2^253*(outsideSize n ex*D)*successes ≤ cost A 0 n D (EarlyRun.cost N k m) cols ex*total) :
    2^155 * successes ≤ (2^21+1)*total ∧
      (k ≤ 2^18 → 2^167 * successes ≤ (2^33+1)*total) :=
  ⟨estimate width avoid late early count general le,
    fun tiny => estimate width avoid late tiny count smaller le⟩

variable {F Ω : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}
  {mode : Mode} {P : Record.Plan} {h : Nat} {first : First F}
  {tapes : List Ω} {out : Ω → Bool}

-- At zero projection cap the first-success candidate budget A
-- contributes zero, even though the accepted branch still uses both
-- sets of draws. Both rates below are for one linked experiment.
theorem cubic (ok : RetainedRecord.Valid P) (header : Encoding.Bytes)
    (limit : bytes P h ≤ 2^20) (room : mode.width (bytes P h) < 2^30)
    (small : rows P h ≤ 2^15) (count : m ≤ 188) (exactProjection : cap P = 0)
    (bad : ¬ GoldSound.Source e P h header (prior e mode P h first))
    (game : Run (experiment e mode P h first N m) (rows P h) out 0 A tapes) :
    let hits := Distance.count tapes (fun ω => out ω = true)
    2^155 * hits ≤ (2^21+1)*tapes.length ∧
      (EarlyGeometry.depth (mode.width (bytes P h)) ≤ 18 →
        2^167 * hits ≤ (2^33+1)*tapes.length) := by
  have le := GoldTrial.sound ok header limit room (by decide : 0 < N)
    (by unfold outsideSize; omega) bad game
  rw [exactProjection] at le
  have bound := (EarlyGeometry.fits _).mpr room
  have both := rates (cols:=16) (ex:=5) (by decide) (by decide) small
    (Nat.pow_le_pow_right (by decide) bound) count le
  exact ⟨both.1,fun tiny => both.2 (Nat.pow_le_pow_right (by decide) tiny)⟩

#print axioms complete
#print axioms sizes
#print axioms rates
#print axioms cubic
end No.GoldRate

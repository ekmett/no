import IntegerPool

/- Width tests borrow inline or pooled digits. Divide the supplied
   bit budget into whole limbs and one residual shift. Computing a
   machine-sized width for the entire magnitude is unnecessary. -/
namespace No.WordPool.Width
open AnswerKey

def fits (width : Nat) (xs : List UInt64) (bits : Nat) :=
  match xs.drop (bits/width) with
  | [] => true
  | low::high =>
    (low >>> (bits%width).toUInt64) == 0 && high.reverse.all (· == 0)

private theorem high_zero (xs : List UInt64) {b : Nat} (pos : 0 < b) :
    xs.reverse.all (· == 0) = true ↔ Limbs.value b (xs.map UInt64.toNat) = 0 := by
  induction xs with
  | nil => simp [Limbs.value]
  | cons x xs ih =>
    simp only [List.reverse_cons,List.all_append,List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true,ih,List.map_cons,Limbs.value,Nat.add_eq_zero,Nat.mul_eq_zero,
      Nat.ne_of_gt pos,false_or,beq_iff_eq]
    rw [and_comm,← UInt64.toNat_inj]
    rfl

private theorem discarded (w : Nat) (xs : List UInt64) (k : Nat)
    (valid : Limbs.Valid (2^w) (xs.map UInt64.toNat)) :
    Limbs.value (2^w) ((xs.drop k).map UInt64.toNat) =
      Limbs.value (2^w) (xs.map UInt64.toNat) / (2^w)^k := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp [Limbs.value]
    | cons x xs =>
      obtain ⟨lo,tail⟩ := (Limbs.cons _).mp valid
      rw [List.drop_succ_cons,ih xs tail,List.map_cons,Limbs.value,Nat.pow_succ',
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt lo,Nat.zero_add]

private theorem shifted (x : UInt64) {i : Nat} (width : i < 64) :
    (x >>> i.toUInt64) == 0 ↔ x.toNat < 2^i := by
  have fit : i.toUInt64.toNat = i := Nat.mod_eq_of_lt (by omega)
  rw [beq_iff_eq,← UInt64.toNat_inj,UInt64.toNat_shiftRight,fit,
    Nat.mod_eq_of_lt width,Nat.shiftRight_eq_div_pow]
  change x.toNat / 2^i = 0 ↔ _
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)

theorem fits_iff {w : Nat} (pos : 0 < w) (native : w ≤ 64) (xs : List UInt64)
    (valid : Limbs.Valid (2^w) (xs.map UInt64.toNat)) (bits : Nat) :
    fits w xs bits = true ↔ Limbs.value (2^w) (xs.map UInt64.toNat) < 2^bits := by
  have power : 2^bits = 2^(bits%w) * (2^w)^(bits/w) := by
    rw [← Nat.pow_mul,← Nat.pow_add,Nat.mod_add_div]
  rw [power,← Nat.div_lt_iff_lt_mul (Nat.pow_pos (Nat.two_pow_pos _)),← discarded w xs _ valid,fits]
  cases xs.drop (bits/w) with
  | nil => simp [Limbs.value,Nat.two_pow_pos]
  | cons x xs =>
    have lt := Nat.mod_lt bits pos
    rw [Bool.and_eq_true,shifted _ (Nat.lt_of_lt_of_le lt native),
      high_zero _ (Nat.two_pow_pos w),List.map_cons,Limbs.value]
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt lt)
    constructor
    · rintro ⟨low,zero⟩;simp [zero,low]
    · intro good
      refine ⟨by omega,?_⟩
      apply Nat.eq_zero_of_not_pos
      intro large
      have := Nat.le_mul_of_pos_right (2^w) large
      omega

def test (s : Store) (w : Word) (bits : Nat) : Option Bool := do
  let x ← read s.values w false
  return match x.digits with
    | .inline xs => fits 64 xs bits
    | .pooled xs => fits 32 (xs.map UInt32.toUInt64) bits

theorem test_eq {s : Store} {w : Word} {x} (issued : read s.values w false = some x)
    (bits : Nat) : test s w bits = some (decide (x.value.natAbs < 2^bits)) := by
  have abs : x.value.natAbs = x.digits.magnitude := by
    rw [Cell.value]
    split <;> simp
  rw [test,issued,abs]
  simp only [bind,Option.bind,pure]
  cases x.digits with
  | inline xs =>
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact fits_iff (by decide) (by decide : 64 ≤ 64) xs (Arithmetic.fit64 xs) bits
  | pooled xs =>
    have valid : Limbs.Valid (2^32) ((xs.map UInt32.toUInt64).map UInt64.toNat) := by
      simpa [List.map_map,Function.comp_def] using AnswerKey.fit xs
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [fits_iff (by decide) (by decide) _ valid,decide_eq_true_eq]
    simp [Digits.magnitude,List.map_map,Function.comp_def]

-- Domain::fits budgets the physical count of 32-bit limbs.
-- An inline value is billed for every slot, including its high zeros.
def limbs : Digits → Nat
  | .inline ws => ws.length*2
  | .pooled xs => xs.length

theorem fits_bound {x : Cell} {limit : Nat} (fits : limbs x.digits ≤ limit) :
    x.value.natAbs ≤ 2^(32*limit) - 1 := by
  have abs : x.value.natAbs = x.digits.magnitude := by
    rw [Cell.value]
    split <;> simp
  have core : x.digits.magnitude < 2^(32*limit) := by
    cases kind : x.digits with
    | inline ws =>
      rw [kind,limbs] at fits
      have bound := Limbs.fits radix (Arithmetic.fit64 ws)
      rw [List.length_map,radix,← Nat.pow_mul] at bound
      exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
    | pooled xs =>
      rw [kind,limbs] at fits
      have bound := Limbs.fits base (AnswerKey.fit xs)
      rw [List.length_map,base,← Nat.pow_mul] at bound
      exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
  omega

#print axioms fits_bound
#print axioms fits_iff
#print axioms test_eq
end No.WordPool.Width

import IntegerColumns
import WordPool
import AnswerDecimal

/- The two integer representations in numbers/src. Magnitudes have
   minimal length. Inline words always have four limbs and cannot
   occupy the reserved interval used for live pool addresses. -/
namespace No.WordPool.Arithmetic
open AnswerKey IntegerColumns

private theorem minimal {b : Nat} {xs : List Nat} (ok : Limbs.Valid b xs)
    (bound : ∀ i < xs.length, b^i ≤ Limbs.value b xs) : LimbOrder.Trimmed xs := by
  generalize h : xs.reverse = ys
  obtain rfl : xs = ys.reverse := by simp [← h]
  cases ys with
  | nil => simp [LimbOrder.Trimmed]
  | cons z zs =>
    simp only [LimbOrder.Trimmed,List.reverse_reverse,List.head?_cons,ne_eq,Option.some.injEq]
    intro zero
    subst z
    rw [List.reverse_cons] at ok bound
    have low := bound zs.reverse.length (by simp)
    have high := Limbs.fits b (List.forall_mem_append.mp ok).1
    rw [Limbs.concat] at low
    simp only [Limbs.value,Nat.mul_zero,Nat.add_zero] at low
    exact Nat.not_le_of_gt high low

theorem fit64 (xs : Word) : Limbs.Valid radix (xs.map UInt64.toNat) := by
  intro x mem
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
  exact v.toNat_lt

theorem cast32 {xs} (ok : Limbs.Valid base xs) :
    (xs.map Nat.toUInt32).map UInt32.toNat = xs := by
  rw [List.map_map]
  exact (List.map_congr_left (g:=id) (fun x hx => Nat.mod_eq_of_lt (ok x hx))).trans
    (List.map_id _)

theorem cast64 {xs} (ok : Limbs.Valid radix xs) :
    (xs.map Nat.toUInt64).map UInt64.toNat = xs := by
  rw [List.map_map]
  exact (List.map_congr_left (g:=id) (fun x hx => Nat.mod_eq_of_lt (ok x hx))).trans
    (List.map_id _)

def sum (x y : Magnitude) : Magnitude :=
  let (ds,c) := run false 32 (x.map UInt32.toNat) (y.map UInt32.toNat)
  (if c = 0 then ds else ds ++ [c]).map Nat.toUInt32

variable {x y : Magnitude}

theorem sum_ok (tx : (Digits.pooled x).Valid) (ty : (Digits.pooled y).Valid) :
    (Digits.pooled (sum x y)).Valid ∧ number (sum x y) = number x + number y := by
  obtain ⟨ok,len,bit,exact⟩ := add_ok (by decide : 0 < 32) (fit x) (fit y)
  let p := run false 32 (x.map UInt32.toNat) (y.map UInt32.toNat)
  change Limbs.Valid base p.1 at ok
  change p.1.length = max _ _ at len
  change p.2 ≤ 1 at bit
  change Limbs.value base p.1 + base^p.1.length*p.2 = number x + number y at exact
  change let ds := if p.2 = 0 then p.1 else p.1 ++ [p.2]
         LimbOrder.Trimmed ((ds.map Nat.toUInt32).map UInt32.toNat) ∧
           Limbs.value base ((ds.map Nat.toUInt32).map UInt32.toNat) = number x + number y
  dsimp only
  split
  · next clear =>
    rw [cast32 ok]
    rw [clear,Nat.mul_zero,Nat.add_zero] at exact
    refine ⟨minimal ok ?_,exact⟩
    intro i lt
    have one : i < (x.map UInt32.toNat).length ∨ i < (y.map UInt32.toNat).length := by omega
    rw [exact]
    rcases one with a|b
    · exact Nat.le_add_right_of_le (LimbOrder.lower (by decide : 0 < base) tx a)
    · exact Nat.le_add_left_of_le (LimbOrder.lower (by decide : 0 < base) ty b)
  · next carry =>
    have full : Limbs.Valid base (p.1 ++ [p.2]) := by
      exact List.forall_mem_append.mpr ⟨ok,by simp;unfold base;omega⟩
    rw [cast32 full,Limbs.concat]
    simpa [LimbOrder.Trimmed,carry,Limbs.value] using exact

def smaller (x y : Magnitude) :=
  LimbOrder.order (x.map UInt32.toNat) (y.map UInt32.toNat) == .lt

theorem smaller_iff (tx : (Digits.pooled x).Valid) (ty : (Digits.pooled y).Valid) :
    smaller x y = true ↔ number x < number y := by
  rw [smaller,beq_iff_eq,LimbOrder.canonical (by decide : 0 < base) (fit x) (fit y) tx ty]
  exact Nat.compare_eq_lt

def difference (x y : Magnitude) : Magnitude :=
  let (hi,lo) := if smaller x y then (y,x) else (x,y)
  let (ds,_) := run true 32 (hi.map UInt32.toNat) (lo.map UInt32.toNat)
  normalize (ds.map Nat.toUInt32)

private theorem descending (ty : (Digits.pooled y).Valid)
    (le : number y ≤ number x) :
    let p := run true 32 (x.map UInt32.toNat) (y.map UInt32.toNat)
    let out := normalize (p.1.map Nat.toUInt32)
    p.1.length = x.length ∧ p.2 = 0 ∧
      (Digits.pooled out).Valid ∧ number out = number x - number y := by
  have len : y.length ≤ x.length := by
    apply Nat.le_of_not_gt
    intro gt
    have lower := LimbOrder.lower (by decide : 0 < base) ty
      (show (x.map UInt32.toNat).length < (y.map UInt32.toNat).length by simpa)
    exact (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Limbs.fits base (fit x)) lower)) le
  obtain ⟨ok,size,clear,exact⟩ := sub_ok (by decide : 0 < 32) (fit x) (fit y) le
  refine ⟨by simpa [Nat.max_eq_left len] using size,clear,(normalized _).1,?_⟩
  exact (normalized _).2.trans (by rw [magnitude,cast32 ok]; exact exact)

theorem difference_ok (tx : (Digits.pooled x).Valid) (ty : (Digits.pooled y).Valid) :
    (Digits.pooled (difference x y)).Valid ∧
      number (difference x y) = (number x - number y) + (number y - number x) := by
  unfold difference
  by_cases lt : smaller x y
  · rw [if_pos lt]
    have le := Nat.le_of_lt ((smaller_iff tx ty).mp lt)
    rw [Nat.sub_eq_zero_of_le le,Nat.zero_add]
    exact (descending tx le).2.2
  · rw [if_neg lt]
    have le := Nat.le_of_not_gt (mt (smaller_iff tx ty).mpr lt)
    rw [Nat.sub_eq_zero_of_le le,Nat.add_zero]
    exact (descending ty le).2.2

def less (a b : Word) := LimbOrder.high UInt64.toNat a b == .lt

variable {a b : Word}

theorem less_iff (sa : a.length = 4) (sb : b.length = 4) :
    less a b = true ↔ value a < value b := by
  rw [less,beq_iff_eq,LimbOrder.fixed UInt64.toNat (sa.trans sb.symm)
    (base:=radix) (fun i _ => i.toNat_lt) (fun j _ => j.toNat_lt)]
  exact Nat.compare_eq_lt

def wordSum (a b : Word) : Option Word :=
  let (ds,c) := run false 64 (a.map UInt64.toNat) (b.map UInt64.toNat)
  let v := ds.map Nat.toUInt64
  if c ≠ 0 ∨ escaped v then none else some v

def InlineResult (n : Nat) : Option Word → Prop
  | some w => w.length = 4 ∧ escaped w = false ∧ value w = n
  | none => 2^256 - 2^64 ≤ n

theorem wordSum_ok (sa : a.length = 4) (sb : b.length = 4) :
    InlineResult (value a + value b) (wordSum a b) := by
  let p := run false 64 (a.map UInt64.toNat) (b.map UInt64.toNat)
  let v := p.1.map Nat.toUInt64
  obtain ⟨ok,len,_,exact⟩ := add_ok (by decide : 0 < 64) (fit64 a) (fit64 b)
  have size : p.1.length = 4 := by simpa [sa,sb] using len
  have fixed : v.length = 4 := (List.length_map ..).trans size
  have total : value v + 2^256*p.2 = value a + value b := by
    change Limbs.value radix (v.map UInt64.toNat) + _ = _
    rw [cast64 ok,← show radix^p.1.length = 2^256 by rw [size];decide]
    exact exact
  change InlineResult _ (if p.2 ≠ 0 ∨ escaped v then none else some v)
  split
  · next full =>
    change 2^256 - 2^64 ≤ _
    rw [reserved fixed] at full
    omega
  · next fits =>
    have clear : p.2 = 0 := by omega
    rw [clear,Nat.mul_zero,Nat.add_zero] at total
    exact ⟨fixed,Bool.eq_false_iff.mpr (fun used => fits (.inr used)),total⟩

def wordGap (a b : Word) : Word :=
  let (hi,lo) := if less a b then (b,a) else (a,b)
  (run true 64 (hi.map UInt64.toNat) (lo.map UInt64.toNat)).1.map Nat.toUInt64

private theorem gap_down (sa : a.length = 4) (sb : b.length = 4)
    (plain : escaped a = false) (ge : value b ≤ value a) :
    let out := (run true 64 (a.map UInt64.toNat) (b.map UInt64.toNat)).1.map Nat.toUInt64
    out.length = 4 ∧ escaped out = false ∧ value out = value a - value b := by
  obtain ⟨ok,len,_,exact⟩ := sub_ok (by decide : 0 < 64) (fit64 a) (fit64 b) ge
  let out := (run true 64 (a.map UInt64.toNat) (b.map UInt64.toNat)).1.map Nat.toUInt64
  have same : value out = value a - value b := by
    change Limbs.value radix (out.map UInt64.toNat) = _
    rw [cast64 ok]
    exact exact
  have fixed : out.length = 4 := by simpa [out,sa,sb] using len
  refine ⟨fixed,?_,same⟩
  rw [Bool.eq_false_iff,Ne,reserved fixed,same]
  rw [Bool.eq_false_iff,Ne,reserved sa] at plain
  omega

theorem wordGap_ok (sa : a.length = 4) (sb : b.length = 4)
    (pa : escaped a = false) (pb : escaped b = false) :
    let out := wordGap a b
    out.length = 4 ∧ escaped out = false ∧
      value out = (value a - value b) + (value b - value a) := by
  unfold wordGap
  by_cases lt : less a b
  · have le := Nat.le_of_lt ((less_iff sa sb).mp lt)
    rw [if_pos lt,Nat.sub_eq_zero_of_le le,Nat.zero_add]
    exact gap_down sb sa pb le
  · have le := Nat.le_of_not_gt (mt (less_iff sa sb).mpr lt)
    rw [if_neg lt,Nat.sub_eq_zero_of_le le,Nat.add_zero]
    exact gap_down sa sb pa le

#print axioms sum_ok
#print axioms difference_ok
#print axioms wordSum_ok
#print axioms wordGap_ok
end No.WordPool.Arithmetic

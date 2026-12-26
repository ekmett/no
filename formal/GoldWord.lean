import Goldilocks

/- Canonical early-field elements in one machine word. The proof
   field is erased. No widening multiply or external code is needed. -/
namespace No.GoldWord
open Goldilocks (F p)
set_option autoImplicit false

private def q : UInt64 := 18446744069414584321
private def radix : UInt64 := 4294967296

structure Word where
  val : UInt64
  bound : val.toNat < p

@[inline] def unpack (x : Word) : F := (⟨x.val.toNat,x.bound⟩ : Fin p)

private theorem lt : p < 2^64 := by decide
private theorem pos : 0 < p := by decide
private theorem qval : q.toNat = p := by decide
private theorem dval : radix.toNat = 4294967296 := by decide

@[inline] def pack (x : F) : Word :=
  let v : Fin p := x
  ⟨UInt64.ofNat v.val,by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (Nat.lt_trans v.isLt lt)]
    exact v.isLt⟩

theorem unpack_pack (x : F) : unpack (pack x) = x := by
  apply Fin.ext
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (show Fin p from x).isLt lt)

theorem pack_unpack (x : Word) : pack (unpack x) = x := by
  cases x with
  | mk v h =>
    simp only [pack,unpack,UInt64.ofNat_toNat]

@[inline] private def plus (x y : UInt64) :=
  if x < q-y then x+y else x-(q-y)

@[inline] private def minus (x y : UInt64) :=
  if y ≤ x then x-y else q-(y-x)

private theorem plus_val (x y : Word) :
    (plus x.val y.val).toNat = (x.val.toNat+y.val.toNat)%p := by
  have hx := x.bound
  have hy := y.bound
  have gap : (q-y.val).toNat = p-y.val.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [qval]; omega)),qval]
  unfold plus
  split
  · rename_i hit
    rw [UInt64.lt_iff_toNat_lt,gap] at hit
    have lesser : x.val.toNat+y.val.toNat < p := by omega
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (Nat.lt_trans lesser lt),Nat.mod_eq_of_lt lesser]
  · rename_i hit
    rw [UInt64.lt_iff_toNat_lt,gap] at hit
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [gap]; omega)),gap,
      Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

private theorem minus_val (x y : Word) :
    (minus x.val y.val).toNat = (p-y.val.toNat+x.val.toNat)%p := by
  have hx := x.bound
  have hy := y.bound
  unfold minus
  split
  · rename_i hit
    rw [UInt64.toNat_sub_of_le _ _ hit]
    rw [UInt64.le_iff_toNat_le] at hit
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i hit
    rw [UInt64.le_iff_toNat_le] at hit
    have h := UInt64.toNat_sub_of_le y.val x.val (UInt64.le_iff_toNat_le.mpr (by omega))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [qval,h]; omega)),h,
      qval,Nat.mod_eq_of_lt (by omega)]
    omega

@[inline] def add (x y : Word) : Word :=
  ⟨plus x.val y.val,by rw [plus_val]; exact Nat.mod_lt _ pos⟩

@[inline] def sub (x y : Word) : Word :=
  ⟨minus x.val y.val,by rw [minus_val]; exact Nat.mod_lt _ pos⟩

theorem unpack_add (x y : Word) : unpack (add x y) = unpack x + unpack y := by
  change (unpack (add x y) : Fin p) = (unpack x : Fin p) + (unpack y : Fin p)
  apply Fin.ext
  rw [Fin.val_add]
  simp only [unpack,add]
  exact plus_val x y

theorem unpack_sub (x y : Word) : unpack (sub x y) = unpack x - unpack y := by
  apply Fin.ext
  exact minus_val x y

private abbrev B := 4294967296
@[inline] private def low (x : Word) := x.val % radix
@[inline] private def high (x : Word) := x.val / radix

private theorem low_bound (x : Word) : (low x).toNat < B := by
  rw [low,UInt64.toNat_mod,dval]
  exact Nat.mod_lt _ (by decide)

private theorem high_bound (x : Word) : (high x).toNat < B := by
  rw [high,UInt64.toNat_div,dval]
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (UInt64.toNat_lt _)

private theorem limb_bound {x y : UInt64} (a : x.toNat < B) (b : y.toNat ≤ B) :
    x.toNat*y.toNat < p :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt a) b) (by decide)

@[inline] private def limb {x y : UInt64} (a : x.toNat < B) (b : y.toNat ≤ B) : Word :=
  ⟨x*y,by
    have h := limb_bound a b
    rw [UInt64.toNat_mul,Nat.mod_eq_of_lt (Nat.lt_trans h lt)]
    exact h⟩

-- B = 2^32 and B² = B−1 in this field. Both half-word products
-- fit in a canonical word even when the low half equals B−1.
@[inline] private def shift (x : Word) :=
  add (limb (low_bound x) (show radix.toNat ≤ B by decide))
    (limb (high_bound x) (show (radix-1).toNat ≤ B by decide))

-- The product is b + B(c+d) + B²a = (b−a) + B(c+d+a).
@[inline] def mul (x y : Word) : Word :=
  let a := limb (high_bound x) (Nat.le_of_lt (high_bound y))
  let b := limb (low_bound x) (Nat.le_of_lt (low_bound y))
  let c := limb (low_bound x) (Nat.le_of_lt (high_bound y))
  let d := limb (high_bound x) (Nat.le_of_lt (low_bound y))
  add (sub b a) (shift (add (add c d) a))

attribute [local instance] Lean.Grind.Semiring.natCast

private theorem as_field (x : Word) : unpack x = (x.val.toNat : F) := by
  apply Fin.ext
  exact (Nat.mod_eq_of_lt x.bound).symm

private theorem limb_eq {x y : UInt64} (a : x.toNat < B) (b : y.toNat ≤ B) :
    unpack (limb a b) = (x.toNat : F) * (y.toNat : F) := by
  rw [as_field,← Lean.Grind.Semiring.natCast_mul]
  have raw : (limb a b).val.toNat = x.toNat*y.toNat := by
    simp only [limb,UInt64.toNat_mul,Nat.mod_eq_of_lt (Nat.lt_trans (limb_bound a b) lt)]
  rw [raw]

private theorem split_word (x : Word) :
    unpack x = ((low x).toNat : F) + (B : F) * ((high x).toNat : F) := by
  rw [as_field,low,high,UInt64.toNat_div,UInt64.toNat_mod,dval,
    ← Lean.Grind.Semiring.natCast_mul,← Lean.Grind.Semiring.natCast_add,Nat.mod_add_div]

private theorem radix_eq : (B : F) * (B : F) = (B : F) - 1 := by decide

private theorem shift_eq (x : Word) : unpack (shift x) = (B : F) * unpack x := by
  have a : ((radix-1).toNat : F) = (B : F)-1 := by decide
  rw [shift,unpack_add,limb_eq,limb_eq,a,dval,split_word x]
  have step := radix_eq
  grind

theorem unpack_mul (x y : Word) : unpack (mul x y) = unpack x * unpack y := by
  simp only [mul,unpack_add,unpack_sub,shift_eq,limb_eq]
  rw [split_word x,split_word y]
  have step := radix_eq
  grind

#print axioms unpack_pack
#print axioms pack_unpack
#print axioms unpack_add
#print axioms unpack_sub
#print axioms unpack_mul
end No.GoldWord

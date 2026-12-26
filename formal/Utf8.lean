import Std

/- UTF-8 decoding in Lean 4.24. Separate the lead and continuation
   tags from their payloads, then concatenate the six-bit chunks. -/
namespace No.Utf8

private theorem mask (v x y z : UInt8) :
    (v &&& x ||| y) &&& z = (v &&& (x &&& z)) ||| (y &&& z) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_and,UInt8.toNat_or]
  rw [Nat.and_comm _ z.toNat,Nat.and_or_distrib_left,Nat.and_comm z.toNat,
    Nat.and_comm z.toNat,Nat.and_assoc]

private theorem low (n k : Nat) (h : k ≤ 8) :
    n % 2^8 &&& (2^k-1) = n % 2^k := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]

private theorem merge (k : Nat) (x y : Nat) (fit : x*2^k < 2^32) (small : y < 2^k) :
    (x*2^k % 2^32 ||| y) = x*2^k + y := by
  rw [Nat.mod_eq_of_lt fit,Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt small]

private theorem pair (v : UInt32) (h : v.toNat ≤ 2047) :
    (((v >>> 6).toUInt8 &&& 31).toUInt32 <<< 6) ||| (v.toUInt8 &&& 63).toUInt32 = v := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt8.toNat_toUInt32,
    UInt8.toNat_and,UInt32.toNat_toUInt8,UInt32.toNat_shiftRight,UInt8.reduceToNat,
    UInt32.reduceToNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.reduceMod]
  rw [low _ 5 (by decide),low _ 6 (by decide),merge 6 _ _ (by omega) (by omega)]
  omega

private theorem triple (v : UInt32) (h : v.toNat ≤ 65535) :
    (((v >>> 12).toUInt8 &&& 15).toUInt32 <<< 12) |||
    (((v >>> 6).toUInt8 &&& 63).toUInt32 <<< 6) ||| (v.toUInt8 &&& 63).toUInt32 = v := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt8.toNat_toUInt32,
    UInt8.toNat_and,UInt32.toNat_toUInt8,UInt32.toNat_shiftRight,UInt8.reduceToNat,
    UInt32.reduceToNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.reduceMod,Nat.or_assoc]
  rw [low _ 4 (by decide),low _ 6 (by decide),low _ 6 (by decide),
    merge 6 _ _ (by omega) (by omega),merge 12 _ _ (by omega) (by omega)]
  omega

private theorem quad (v : UInt32) (h : v.toNat < 1114112) :
    (((v >>> 18).toUInt8 &&& 7).toUInt32 <<< 18) |||
    (((v >>> 12).toUInt8 &&& 63).toUInt32 <<< 12) |||
    (((v >>> 6).toUInt8 &&& 63).toUInt32 <<< 6) ||| (v.toUInt8 &&& 63).toUInt32 = v := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt8.toNat_toUInt32,
    UInt8.toNat_and,UInt32.toNat_toUInt8,UInt32.toNat_shiftRight,UInt8.reduceToNat,
    UInt32.reduceToNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.reduceMod,Nat.or_assoc]
  rw [low _ 3 (by decide),low _ 6 (by decide),low _ 6 (by decide),low _ 6 (by decide),
    merge 6 _ _ (by omega) (by omega),merge 12 _ _ (by omega) (by omega),
    merge 18 _ _ (by omega) (by omega)]
  omega

private theorem firstBit (x : UInt8) (ok : x.toNat < 128) :
    x &&& 128 = 0 := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and]
  change x.toNat &&& 2 ^ 7 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : 7 = i
  · subst i
    simp [Nat.testBit_and, Nat.testBit_lt_two_pow (x := x.toNat) (i := 7) ok]
  · rw [Nat.testBit_and, Nat.testBit_two_pow]
    simp [h]

private theorem byte_at (a : ByteArray) (i : Nat) :
    a[i]? = a.data.toList[i]? := by
  simp [getElem?_def, ByteArray.size]
  rfl

private theorem dataBits (x bits tag : UInt8) (disjoint : tag &&& bits = 0) :
    (x &&& bits ||| tag) &&& bits = x &&& bits := by
  rw [mask,UInt8.and_self,disjoint,UInt8.or_zero]

private theorem tagBits {bits tag m expected : UInt8} (disjoint : bits &&& m = 0)
    (eq : tag &&& m = expected) (x : UInt8) :
    (x &&& bits ||| tag) &&& m = expected := by
  rw [mask,disjoint,eq,UInt8.and_zero,UInt8.zero_or]

private theorem read (a : ByteArray) (pre rest : List UInt8) (c : Char)
    (bytes : a.data.toList = pre ++ String.utf8EncodeChar c ++ rest) :
    String.utf8DecodeChar? a pre.length = some c := by
  obtain ⟨v,valid⟩ := c
  rw [List.append_assoc,String.utf8EncodeChar_eq_utf8EncodeCharFast] at bytes
  simp only [String.utf8EncodeCharFast,UInt32.le_iff_toNat_le,UInt32.reduceToNat] at bytes
  have range : v.toNat < 55296 ∨ 57343 < v.toNat ∧ v.toNat < 1114112 := valid
  have first (xs : List UInt8) (h : a.data.toList = pre ++ xs) : a[pre.length]? = xs[0]? := by
    rw [byte_at,h,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  have more (j : Nat) (xs : List UInt8) (h : a.data.toList = pre ++ xs) :
      a[pre.length+j]? = xs[j]? := by
    rw [byte_at,h,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  have tail := tagBits (bits:=63) (tag:=128) (m:=192) (expected:=128) rfl rfl
  have last (x : UInt8) := dataBits x 63 128 rfl
  split at bytes
  · next h =>
    have small : v.toUInt8.toNat = v.toNat := by rw [UInt32.toNat_toUInt8,Nat.mod_eq_of_lt (by omega)]
    have clean := firstBit v.toUInt8 (by omega)
    have eq : v.toUInt8.toUInt32 = v := UInt32.toNat_inj.mp ((UInt8.toNat_toUInt32 _).trans small)
    have b0 : a[pre.length]? = some v.toUInt8 := first _ bytes
    simp only [String.utf8DecodeChar?,b0,Option.bind_eq_bind,Option.bind_some,clean,beq_self_eq_true,if_true]
    exact congrArg some (Char.ext eq)
  split at bytes
  · next h =>
    have bottom : (128 : UInt32) ≤ v := by simp only [UInt32.le_iff_toNat_le,UInt32.reduceToNat]; omega
    have top : v < (55296 : UInt32) := by simp only [UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]; omega
    have b0 : a[pre.length]? = some ((v >>> 6).toUInt8 &&& 31 ||| 192) := first _ bytes
    have b1 : a[pre.length+1]? = some (v.toUInt8 &&& 63 ||| 128) := more _ _ bytes
    have no := tagBits (bits:=31) (tag:=192) (m:=128) (expected:=128) rfl rfl
    have yes := tagBits (bits:=31) (tag:=192) (m:=224) (expected:=192) rfl rfl
    have get (x : UInt8) := dataBits x 31 192 rfl
    simp only [String.utf8DecodeChar?,b0,b1,Option.bind_eq_bind,Option.bind_some,no,yes,
      show ((128 : UInt8) == 0) = false from rfl,beq_self_eq_true,Bool.false_eq_true,if_false,
      if_true,tail,get,last,pair v h,guard,bottom,dif_pos top,pure]
  split at bytes
  · next h =>
    have bottom : (2048 : UInt32) ≤ v := by
      simp only [UInt32.le_iff_toNat_le,UInt32.reduceToNat]; omega
    have top : v < 0xd800 ∨ 0xdfff < v ∧ v < 0x110000 := by
      simpa only [UInt32.lt_iff_toNat_lt,UInt32.reduceToNat] using range
    have b0 : a[pre.length]? = some ((v >>> 12).toUInt8 &&& 15 ||| 224) := first _ bytes
    have b1 : a[pre.length+1]? = some ((v >>> 6).toUInt8 &&& 63 ||| 128) := more _ _ bytes
    have b2 : a[pre.length+2]? = some (v.toUInt8 &&& 63 ||| 128) := more _ _ bytes
    have no := tagBits (bits:=15) (tag:=224) (m:=128) (expected:=128) rfl rfl
    have skip := tagBits (bits:=15) (tag:=224) (m:=224) (expected:=224) rfl rfl
    have yes := tagBits (bits:=15) (tag:=224) (m:=240) (expected:=224) rfl rfl
    have get (x : UInt8) := dataBits x 15 224 rfl
    simp only [String.utf8DecodeChar?,b0,b1,b2,Option.bind_eq_bind,Option.bind_some,no,skip,yes,
      show ((128 : UInt8) == 0) = false from rfl,show ((224 : UInt8) == 192) = false from rfl,
      beq_self_eq_true,Bool.false_eq_true,if_false,if_true,tail,get,last,triple v h,
      Bool.and_self,guard,bottom,dif_pos top,pure]
  · have top : (65536 : UInt32) ≤ v ∧ v < 1114112 := by
      simp only [UInt32.le_iff_toNat_le,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]; omega
    have b0 : a[pre.length]? = some ((v >>> 18).toUInt8 &&& 7 ||| 240) := first _ bytes
    have b1 : a[pre.length+1]? = some ((v >>> 12).toUInt8 &&& 63 ||| 128) := more _ _ bytes
    have b2 : a[pre.length+2]? = some ((v >>> 6).toUInt8 &&& 63 ||| 128) := more _ _ bytes
    have b3 : a[pre.length+3]? = some (v.toUInt8 &&& 63 ||| 128) := more _ _ bytes
    have no := tagBits (bits:=7) (tag:=240) (m:=128) (expected:=128) rfl rfl
    have skip := tagBits (bits:=7) (tag:=240) (m:=224) (expected:=224) rfl rfl
    have next := tagBits (bits:=7) (tag:=240) (m:=240) (expected:=240) rfl rfl
    have yes := tagBits (bits:=7) (tag:=240) (m:=248) (expected:=240) rfl rfl
    have get (x : UInt8) := dataBits x 7 240 rfl
    simp only [String.utf8DecodeChar?,b0,b1,b2,b3,Option.bind_eq_bind,Option.bind_some,no,skip,next,yes,
      show ((128 : UInt8) == 0) = false from rfl,show ((224 : UInt8) == 192) = false from rfl,
      show ((240 : UInt8) == 224) = false from rfl,beq_self_eq_true,Bool.false_eq_true,if_false,
      if_true,tail,get,last,quad v (by omega),Bool.and_self,guard,dif_pos top,pure]

-- Lean 4.24 keeps the UTF-8 loops private. These local definitions
-- expose their induction parameters. The two equalities below check
-- definitional equality with the library operations.
private def validate (a : ByteArray) (i : Nat) : Option Unit := do
  if i < a.size then
    let c ← String.utf8DecodeChar? a i
    validate a (i + c.utf8Size)
  else pure ()
termination_by a.size - i
decreasing_by exact Nat.sub_lt_sub_left ‹_› (Nat.lt_add_of_pos_right c.utf8Size_pos)

private def decode (a : ByteArray) (i : Nat) (acc : String) : String :=
  if i < a.size then
    let c := (String.utf8DecodeChar? a i).getD default
    decode a (i + c.utf8Size) (acc.push c)
  else acc
termination_by a.size - i
decreasing_by exact Nat.sub_lt_sub_left ‹_› (Nat.lt_add_of_pos_right c.utf8Size_pos)

private theorem validate_eq (a : ByteArray) : String.validateUTF8 a = (validate a 0).isSome := by with_unfolding_all rfl

private theorem decode_eq (a : ByteArray) (ok : String.validateUTF8 a) :
    String.fromUTF8 a ok = decode a 0 "" := by with_unfolding_all rfl

private theorem loops (a : ByteArray) (xs : List Char) (pre : List UInt8) (acc : String)
    (bytes : a.data.toList = pre ++ xs.flatMap String.utf8EncodeChar) :
    validate a pre.length = some () ∧
      (decode a pre.length acc).data = acc.data ++ xs := by
  have size : a.size = a.data.toList.length := by simp [ByteArray.size]
  induction xs generalizing pre acc with
  | nil =>
    have done : ¬ pre.length < a.size := by simp [size,bytes]
    rw [validate.eq_1,if_neg done,decode.eq_1,if_neg done]
    simp
  | cons c xs ih =>
    rw [List.flatMap_cons,← List.append_assoc] at bytes
    have more : pre.length < a.size := by
      rw [size,bytes,List.length_append,List.length_append,String.length_utf8EncodeChar]
      have := c.utf8Size_pos
      omega
    have first := read a pre _ c bytes
    have step := ih (pre ++ String.utf8EncodeChar c) (acc.push c) bytes
    rw [validate.eq_1,if_pos more,decode.eq_1,if_pos more]
    simpa [first] using step

theorem roundtrip (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  obtain ⟨valid,text⟩ := loops s.toUTF8 s.data [] "" rfl
  have good : String.validateUTF8 s.toUTF8 := by
    rw [validate_eq]
    exact congrArg Option.isSome valid
  rw [String.fromUTF8?,dif_pos good,decode_eq]
  exact congrArg some (String.ext text)

#print axioms roundtrip
end No.Utf8

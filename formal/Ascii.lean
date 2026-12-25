import Std

namespace No.Ascii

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

private theorem encode {c : Char} (ok : c.toNat < 128) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  have h : c.val.toNat ≤ 127 := Nat.le_of_lt_succ ok
  simp [String.utf8EncodeChar, h, Char.toNat]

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

private theorem read {a : ByteArray} {i : Nat} {c : Char} (ok : c.toNat < 128)
    (h : a[i]? = some (UInt8.ofNat c.toNat)) :
    String.utf8DecodeChar? a i = some c := by
  have value : (UInt8.ofNat c.toNat).toNat = c.toNat := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have mask := firstBit (UInt8.ofNat c.toNat) (by simpa [value] using ok)
  simp [String.utf8DecodeChar?, h, mask]
  apply Char.ext
  apply UInt32.toNat_inj.mp
  exact (UInt8.toNat_toUInt32 _).trans value

private theorem loops (a : ByteArray) (xs : List Char)
    (ok : ∀ c ∈ xs, c.toNat < 128) (pre : List UInt8) (acc : String)
    (bytes : a.data.toList = pre ++ xs.flatMap String.utf8EncodeChar) :
    validate a pre.length = some () ∧
      (decode a pre.length acc).data = acc.data ++ xs := by
  have size : a.size = a.data.toList.length := by simp [ByteArray.size]
  induction xs generalizing pre acc with
  | nil =>
    have done : ¬ pre.length < a.size := by simp [size, bytes]
    rw [validate.eq_1, if_neg done, decode.eq_1, if_neg done]
    simp
  | cons c xs ih =>
    have hc := ok c (by simp)
    rw [List.flatMap_cons, encode hc, List.singleton_append] at bytes
    have more : pre.length < a.size := by simp [size, bytes]
    have first : String.utf8DecodeChar? a pre.length = some c := by
      apply read hc
      rw [byte_at, bytes, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have step : c.utf8Size = 1 := by
      rw [← String.length_utf8EncodeChar, encode hc]
      rfl
    have next := ih (fun x h => ok x (by simp [h])) (pre ++ [UInt8.ofNat c.toNat])
      (acc.push c) (by simpa using bytes)
    rw [validate.eq_1, if_pos more, decode.eq_1, if_pos more]
    simpa [first, step] using next

theorem roundtrip {s : String} (ok : ∀ c ∈ s.data, c.toNat < 128) :
    String.fromUTF8? s.toUTF8 = some s := by
  obtain ⟨valid, text⟩ := loops s.toUTF8 s.data ok [] "" rfl
  have good : String.validateUTF8 s.toUTF8 := by
    rw [validate_eq]
    exact congrArg Option.isSome valid
  rw [String.fromUTF8?, dif_pos good, decode_eq]
  exact congrArg some (String.ext text)

#print axioms roundtrip
end No.Ascii

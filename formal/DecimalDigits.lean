import DecimalText

/- Decimal input common to fixed records and unbounded integers.
   Accept only nonempty ASCII digit strings at the byte boundary.
   The destination chooses the actual block width and limb base. -/
namespace No.DecimalDigits
open DecimalText (cursor)

abbrev limit : Nat := 19

def digit (b : UInt8) := decide (48 ≤ b.toNat ∧ b.toNat ≤ 57)
def step (v : Nat) (b : UInt8) := v*10 + (b.toNat-48)
def number (bs : List UInt8) := bs.foldl step 0
def accumulate (v : UInt64) (b : UInt8) := v*10 + (b-48).toUInt64

private theorem decimal_fits {k : Nat} (small : k ≤ limit) : 10^k < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) small) (by decide)

private theorem power {k : Nat} (small : k ≤ limit) :
    ((10 : UInt64)^k).toNat = 10^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [UInt64.pow_succ,UInt64.toNat_mul,ih (by omega),Nat.pow_succ]
    exact Nat.mod_eq_of_lt (by simpa [Nat.pow_succ] using decimal_fits small)

def scale (bs : List UInt8) : UInt64 := 10^bs.length.toUInt32.toNat

theorem scale_eq {bs : List UInt8} (small : bs.length ≤ limit) :
    (scale bs).toNat = 10^bs.length := by
  have cast : bs.length.toUInt32.toNat = bs.length := by
    rw [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt]
    unfold limit at small; omega
  rw [scale,cast,power small]

-- The partially accumulated value is below 10^k after k digits.
-- This also bounds every intermediate multiplication and addition.
private theorem accumulate_ok {bs : List UInt8} {v : UInt64} {k : Nat}
    (digits : ∀ b ∈ bs, digit b = true) (len : k + bs.length ≤ limit) (start : v.toNat < 10^k) :
    (bs.foldl accumulate v).toNat = bs.foldl step v.toNat ∧
      (bs.foldl accumulate v).toNat < 10^(k + bs.length) := by
  induction bs generalizing v k with
  | nil => exact ⟨rfl,start⟩
  | cons b bs ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp digits
    obtain ⟨lo,hi⟩ := of_decide_eq_true ok
    have small : v.toNat*10 + (b.toNat-48) < 10^(k+1) := by rw [Nat.pow_succ]; omega
    have safe := Nat.lt_trans small (decimal_fits (by simp at len; omega))
    have exactStep : (accumulate v b).toNat = v.toNat*10 + (b.toNat-48) := by
      rw [accumulate,UInt64.toNat_add,UInt64.toNat_mul,UInt8.toNat_toUInt64,
        UInt8.toNat_sub_of_le b 48 (by rw [UInt8.le_iff_toNat_le];exact lo)]
      change (v.toNat*10 % 2^64 + (b.toNat-48)) % 2^64 = _
      rw [Nat.mod_eq_of_lt (show v.toNat*10 < 2^64 by omega),Nat.mod_eq_of_lt safe]
    have size : k + (b::bs).length = k+1 + bs.length := by simp; omega
    rw [size] at len ⊢
    have next := ih (v:=accumulate v b) tail len (by rwa [exactStep])
    rw [List.foldl_cons,List.foldl_cons,step,← exactStep]
    exact next

theorem block_ok {bs : List UInt8} (digits : ∀ b ∈ bs, digit b = true)
    (len : bs.length ≤ limit) :
    (bs.foldl accumulate 0).toNat = number bs ∧
      (bs.foldl accumulate 0).toNat < (scale bs).toNat := by
  rw [scale_eq len]
  simpa [number] using accumulate_ok (v:=0) (k:=0) digits (by simpa using len) (by decide)

-- The product and incoming carry fit before the reduction. The
-- outgoing carry satisfies exactly the same bound as the incoming one.
theorem carry {base : Nat} {x m c : UInt64} (limb : x.toNat < base) (room : m.toNat*base ≤ 2^64)
    (incoming : c.toNat < m.toNat) :
    x.toNat*m.toNat+c.toNat < 2^64 ∧ (x*m+c).toNat = x.toNat*m.toNat+c.toNat ∧
      (x*m+c).toNat / base < m.toNat := by
  have lt : x.toNat*m.toNat+c.toNat < m.toNat*base := calc
    _ < x.toNat*m.toNat + m.toNat := Nat.add_lt_add_left incoming _
    _ = m.toNat*(x.toNat+1) := by rw [Nat.mul_succ,Nat.mul_comm x.toNat]
    _ ≤ m.toNat*base := Nat.mul_le_mul_left _ limb
  have total := Nat.lt_of_lt_of_le lt room
  have step : (x*m+c).toNat = x.toNat*m.toNat+c.toNat := by
    rw [UInt64.toNat_add,UInt64.toNat_mul,Nat.mod_eq_of_lt (show x.toNat*m.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt total]
  refine ⟨total,step,?_⟩
  rw [step]
  exact (Nat.div_lt_iff_lt_mul (Nat.lt_of_le_of_lt (Nat.zero_le _) limb)).mpr lt

theorem fold_add (bs : List UInt8) (u v : Nat) :
    bs.foldl step (u+v) = u * 10^bs.length + bs.foldl step v := by
  induction bs generalizing u v with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,List.foldl_cons,List.length_cons,Nat.pow_succ',← Nat.mul_assoc]
    unfold step
    rw [Nat.add_mul,Nat.add_assoc]
    exact ih (u*10) (v*10 + (b.toNat-48))

-- Every multibyte UTF-8 encoding contains a nondigit. An ASCII digit
-- is a singleton byte of exactly the character's numerical value.
theorem digit_char (c : Char) :
    (∀ b ∈ String.utf8EncodeChar c, digit b = true) ↔ c.isDigit = true := by
  have cont : digit (UInt8.ofNat (c.val.toNat % 64 + 128)) = false := by
    simp only [digit,UInt8.toNat_ofNat',decide_eq_false_iff_not]
    omega
  simp only [String.utf8EncodeChar,Char.isDigit,Bool.and_eq_true,
    decide_eq_true_eq,UInt32.le_iff_toNat_le]
  change _ ↔ 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57
  split
  · simp [digit,Nat.mod_eq_of_lt (by omega : c.val.toNat < 2^8)]
  · split
    · simp only [List.forall_mem_cons,cont,Bool.false_eq_true,false_and,and_false,false_iff]; omega
    · split <;> simp only [List.forall_mem_cons,cont,Bool.false_eq_true,false_and,and_false,false_iff] <;> omega

theorem alphabet (s : String) :
    s.toUTF8.data.toList.all digit = true ↔ ∀ c ∈ s.data, c.isDigit = true := by
  rw [List.all_eq_true]
  change (∀ b ∈ s.data.flatMap String.utf8EncodeChar, digit b = true) ↔ _
  simp only [List.forall_mem_flatMap,digit_char]

theorem encoded_fold (cs : List Char) (v : Nat) (ok : ∀ c ∈ cs, c.isDigit = true) :
    (cs.flatMap String.utf8EncodeChar).foldl step v =
      cs.foldl (fun n c => n*10 + (c.toNat - '0'.toNat)) v := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨yes,tail⟩ := List.forall_mem_cons.mp ok
    have small : c.val.toNat ≤ 57 := by
      simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le] at yes
      exact yes.2
    have rep : String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] := by
      simp [String.utf8EncodeChar,show c.val.toNat ≤ 127 by omega]
    rw [List.flatMap_cons,rep,List.singleton_append,List.foldl_cons,ih _ tail,List.foldl_cons]
    rw [step,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega : c.val.toNat < 2^8)]
    rfl

theorem ascii {s : String} (valid : s.isNat = true) :
    s.utf8ByteSize = s.length ∧ (∀ c ∈ s.data, c.isDigit = true) ∧
    ∀ {α : Type} (f : α → Char → α) (v : α), s.foldl f v = s.data.foldl f v := by
  simp [String.isNat,String.all,String.any] at valid
  have digits := (cursor s).1.mp valid.2
  obtain ⟨len,fold⟩ := (cursor s).2 digits
  exact ⟨len,digits,fold⟩

-- Match str::is_empty and bytes().all(is_ascii_digit) independently
-- of the conversion. Non-ASCII digits and signs fail the byte test.
def numeral (s : String) := !s.isEmpty && s.toUTF8.data.toList.all digit

theorem numeral_eq (s : String) : numeral s = s.isNat := by
  apply Bool.eq_iff_iff.mpr
  rw [numeral,String.isNat,Bool.and_eq_true,Bool.and_eq_true,alphabet]
  simp [String.all,String.any,(cursor s).1]

#print axioms scale_eq
#print axioms block_ok
#print axioms carry
#print axioms alphabet
#print axioms numeral_eq
end No.DecimalDigits

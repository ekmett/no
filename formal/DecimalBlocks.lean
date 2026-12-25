import RecordLimbs

/- Ingest the same left-aligned byte blocks as record::parse_digits.
   A final short block uses its own decimal scale. The fixed-width
   result lives in the ordinary RecordLimbs representation. -/
namespace No.RecordLimbs.Decimal

abbrev width : Nat := 14

-- Rust computes floor(log10(u64::MAX / RADIX)).
theorem width_exact :
    10^width ≤ (2^64-1)/base ∧ (2^64-1)/base < 10^(width+1) := by decide

def digit (b : UInt8) := decide (48 ≤ b.toNat ∧ b.toNat ≤ 57)
def step (v : Nat) (b : UInt8) := v*10 + (b.toNat-48)
def number (bs : List UInt8) := bs.foldl step 0
def accumulate (v : UInt64) (b : UInt8) := v*10 + (b-48).toUInt64

private theorem decimal_fits {k : Nat} (small : k ≤ width) : 10^k < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) small) (by decide)

private theorem power {k : Nat} (small : k ≤ width) :
    ((10 : UInt64)^k).toNat = 10^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [UInt64.pow_succ,UInt64.toNat_mul,ih (by omega),Nat.pow_succ]
    exact Nat.mod_eq_of_lt (by simpa [Nat.pow_succ] using decimal_fits small)

def scale (bs : List UInt8) : UInt64 := 10^bs.length.toUInt32.toNat

theorem scale_eq {bs : List UInt8} (small : bs.length ≤ width) :
    (scale bs).toNat = 10^bs.length := by
  have cast : bs.length.toUInt32.toNat = bs.length := by
    rw [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt]
    unfold width at small; omega
  rw [scale,cast,power small]

-- The partially accumulated value is below 10^k after k digits.
-- This also bounds every intermediate multiplication and addition.
private theorem accumulate_ok {bs : List UInt8} {v : UInt64} {k : Nat}
    (digits : ∀ b ∈ bs, digit b = true) (len : k + bs.length ≤ width) (start : v.toNat < 10^k) :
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
    (len : bs.length ≤ width) :
    (bs.foldl accumulate 0).toNat = number bs ∧
      (bs.foldl accumulate 0).toNat < (scale bs).toNat := by
  rw [scale_eq len]
  simpa [number] using accumulate_ok (v:=0) (k:=0) digits (by simpa using len) (by decide)

-- The product and incoming carry fit before the reduction. The
-- outgoing carry satisfies exactly the same bound as the incoming one.
theorem carry {x m c : UInt64} (limb : x.toNat < base) (factor : m.toNat ≤ 10^width)
    (incoming : c.toNat < m.toNat) :
    x.toNat*m.toNat+c.toNat < 2^64 ∧ (x*m+c).toNat = x.toNat*m.toNat+c.toNat ∧
      ((x*m+c)/65536).toNat < m.toNat := by
  have lt : x.toNat*m.toNat+c.toNat < m.toNat*base := calc
    _ < x.toNat*m.toNat + m.toNat := Nat.add_lt_add_left incoming _
    _ = m.toNat*(x.toNat+1) := by rw [Nat.mul_succ,Nat.mul_comm x.toNat]
    _ ≤ m.toNat*base := Nat.mul_le_mul_left _ limb
  have total := Nat.lt_of_lt_of_le lt
    (Nat.le_trans (Nat.mul_le_mul_right base factor) (by decide : 10^width * base ≤ 2^64))
  have step : (x*m+c).toNat = x.toNat*m.toNat+c.toNat := by
    rw [UInt64.toNat_add,UInt64.toNat_mul,Nat.mod_eq_of_lt (show x.toNat*m.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt total]
  refine ⟨total,step,?_⟩
  rw [UInt64.toNat_div,step]
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < base)).mpr lt

-- Read little-endian limbs in increasing order. A nonzero final
-- carry rejects the word before it can be supplied to a gate.
def push (m : UInt64) : Words → UInt64 → Option Words
  | [], c => if c == 0 then some [] else none
  | x::xs, c =>
    let y := x*m+c
    (push m xs (y/65536)).map ((y%65536) :: ·)

theorem push_eq {n xs} {m c : UInt64} (hx : Fits n xs)
    (factor : m.toNat ≤ 10^width) (small : c.toNat < m.toNat) :
    push m xs c = digits n (value xs * m.toNat + c.toNat) := by
  induction xs generalizing n c with
  | nil =>
    rw [← hx.1]
    change (if c == 0 then some [] else none) = digits 0 (0*m.toNat+c.toNat)
    simp [digits, ← UInt64.toNat_inj (a:=c) (b:=0)]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp hx.2
    obtain ⟨_,exactStep,next⟩ := carry head factor small
    have split : value (x::xs)*m.toNat+c.toNat =
        x.toNat*m.toNat+c.toNat + base*(value xs*m.toNat) := by
      change (x.toNat + base*value xs)*m.toNat+c.toNat = _
      rw [Nat.add_mul,Nat.mul_assoc]
      ac_rfl
    have low : (x*m+c)%65536 = ((value (x::xs)*m.toNat+c.toNat)%base).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod,exactStep,split,Nat.add_mul_mod_self_left,Nat.toUInt64,
        UInt64.toNat_ofNat',Nat.mod_eq_of_lt
          (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < base)) (by decide : base < 2^64))]
      rfl
    have high : value xs*m.toNat + ((x*m+c)/65536).toNat =
        (value (x::xs)*m.toNat+c.toNat)/base := by
      rw [UInt64.toNat_div,exactStep,split,Nat.add_mul_div_left _ _ (by decide : 0 < base)]
      exact Nat.add_comm ..
    rw [← hx.1,List.length_cons,digits,push,ih ⟨rfl,tail⟩ next,low,high]

private theorem fold_add (bs : List UInt8) (u v : Nat) :
    bs.foldl step (u+v) = u * 10^bs.length + bs.foldl step v := by
  induction bs generalizing u v with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,List.foldl_cons,List.length_cons,Nat.pow_succ',← Nat.mul_assoc]
    unfold step
    rw [Nat.add_mul,Nat.add_assoc]
    exact ih (u*10) (v*10 + (b.toNat-48))

def block (bs : List UInt8) (old : Option Words) :=
  old.bind fun xs => push (scale bs) xs (bs.foldl accumulate 0)

theorem block_eq {bs : List UInt8} (ok : ∀ b ∈ bs, digit b = true)
    (len : bs.length ≤ width) (n v : Nat) :
    block bs (digits n v) = digits n (bs.foldl step v) := by
  have val : bs.foldl step v = v * 10^bs.length + number bs := fold_add bs v 0
  rw [val]
  cases h : digits n v with
  | none =>
    -- Overflowing a prefix cannot be repaired by later digits.
    have outside : ¬v < base^n := by rw [← digits_some,h]; simp
    have more := Nat.mul_le_mul_left v (show 1 ≤ 10^bs.length from Nat.pow_pos (by decide))
    rw [Nat.mul_one] at more
    have bad : ¬ v*10^bs.length + number bs < base^n := by omega
    rw [← digits_some] at bad
    cases how : digits n (v*10^bs.length + number bs) with
    | none => rfl
    | some xs => exact (bad (by rw [how]; rfl)).elim
  | some xs =>
    obtain ⟨fit,rfl⟩ := digits_iff.mp h
    obtain ⟨exactBlock,small⟩ := block_ok ok len
    have bound := Nat.pow_le_pow_right (by decide : 0 < 10) len
    rw [block,Option.bind_some,push_eq fit (by rw [scale_eq len];exact bound) small,
      scale_eq len,exactBlock]

-- Consume from the beginning. The last block can have any length
-- from one through width. No read follows an overflowing block.
def scan : List UInt8 → Option Words → Option Words
  | [], old => old
  | _::_, none => none
  | b::bs, some xs => scan ((b::bs).drop width) (block ((b::bs).take width) (some xs))
termination_by bs _ => bs.length
decreasing_by simp [width]; omega

private theorem scan_none (bs : List UInt8) : scan bs none = none := by cases bs <;> rw [scan]

private theorem advance (b : UInt8) (bs : List UInt8) (old : Option Words) :
    scan (b::bs) old = scan ((b::bs).drop width) (block ((b::bs).take width) old) := by
  cases old with
  | none => rw [scan_none,block,Option.bind_none,scan_none]
  | some xs => rw [scan]

theorem scan_eq (bs : List UInt8) (ok : ∀ b ∈ bs, digit b = true) (n v : Nat) :
    scan bs (digits n v) = digits n (bs.foldl step v) := by
  cases shape : bs with
  | nil => rw [scan]; rfl
  | cons b bs =>
    rw [shape] at ok
    have init : ∀ d ∈ (b::bs).take width, digit d = true :=
      fun d h => ok d (List.mem_of_mem_take h)
    have rest : ∀ d ∈ (b::bs).drop width, digit d = true :=
      fun d h => ok d (List.mem_of_mem_drop h)
    rw [advance,block_eq init (List.length_take_le ..),
      scan_eq ((b::bs).drop width) rest,← List.foldl_append,List.take_append_drop]
termination_by bs.length
decreasing_by simp [shape,width]; omega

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

private theorem encoded_fold (cs : List Char) (v : Nat) (ok : ∀ c ∈ cs, c.isDigit = true) :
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

theorem run (s : String) (ok : ∀ c ∈ s.data, c.isDigit = true) (n : Nat) :
    scan s.toUTF8.data.toList (some (List.replicate n 0)) =
      digits n (s.data.foldl (fun v c => v*10 + (c.toNat - '0'.toNat)) 0) := by
  have bytes := List.all_eq_true.mp ((alphabet s).mpr ok)
  rw [← digits_zero,scan_eq _ bytes]
  exact congrArg (digits n) (encoded_fold s.data _ ok)

#print axioms width_exact
#print axioms scale_eq
#print axioms block_ok
#print axioms carry
#print axioms push_eq
#print axioms block_eq
#print axioms scan_eq
#print axioms alphabet
#print axioms run
end No.RecordLimbs.Decimal

import RecordLimbs
import DecimalDigits

/- Ingest the same left-aligned byte blocks as record::parse_digits.
   A final short block uses its own decimal scale. The fixed-width
   result lives in the ordinary RecordLimbs representation. -/
namespace No.RecordLimbs.Decimal
open DecimalDigits

abbrev width : Nat := 14

-- Rust computes floor(log10(u64::MAX / RADIX)).
theorem width_exact :
    10^width ≤ (2^64-1)/base ∧ (2^64-1)/base < 10^(width+1) := by decide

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
    have room := Nat.le_trans (Nat.mul_le_mul_right base factor)
      (by decide : 10^width * base ≤ 2^64)
    obtain ⟨_,exactStep,next⟩ := carry head room small
    have bound : ((x*m+c)/65536).toNat < m.toNat := by rw [UInt64.toNat_div];exact next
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
    rw [← hx.1,List.length_cons,digits,push,ih ⟨rfl,tail⟩ bound,low,high]

def block (bs : List UInt8) (old : Option Words) :=
  old.bind fun xs => push (DecimalDigits.scale bs) xs (bs.foldl accumulate 0)

theorem block_eq {bs : List UInt8} (ok : ∀ b ∈ bs, digit b = true)
    (len : bs.length ≤ width) (n v : Nat) :
    block bs (digits n v) = digits n (bs.foldl step v) := by
  have val : bs.foldl step v = v * 10^bs.length + number bs := fold_add bs v 0
  have fits := Nat.le_trans len (by decide : width ≤ limit)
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
    obtain ⟨exactBlock,small⟩ := block_ok ok fits
    have bound := Nat.pow_le_pow_right (by decide : 0 < 10) len
    rw [block,Option.bind_some,push_eq fit (by rw [scale_eq fits];exact bound) small,
      scale_eq fits,exactBlock]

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

theorem run (s : String) (ok : ∀ c ∈ s.data, c.isDigit = true) (n : Nat) :
    scan s.toUTF8.data.toList (some (List.replicate n 0)) =
      digits n (s.data.foldl (fun v c => v*10 + (c.toNat - '0'.toNat)) 0) := by
  have bytes := List.all_eq_true.mp ((alphabet s).mpr ok)
  rw [← digits_zero,scan_eq _ bytes]
  exact congrArg (digits n) (encoded_fold s.data _ ok)

#print axioms width_exact
#print axioms push_eq
#print axioms block_eq
#print axioms scan_eq
#print axioms run
end No.RecordLimbs.Decimal

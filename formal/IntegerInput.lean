import IntegerPool
import DecimalDigits

/- Decimal ingestion for language integers. The number of 32-bit limbs
   is unrestricted. Only the decimal block and its carry have a fixed
   width. The input reader counts the original digit bytes. -/
namespace No.WordPool.Numeral
open AnswerKey Arithmetic DecimalDigits

abbrev width := 9

theorem width_exact : 10^width < base ∧ base ≤ 10^(width+1) := by decide

def push (m : UInt64) : Magnitude → UInt64 → Magnitude
  | [],c => if c = 0 then [] else [c.toUInt32]
  | x::xs,c =>
    let z := x.toUInt64*m+c
    z.toUInt32 :: push m xs (z >>> 32)

theorem push_eq {m c : UInt64} (factor : m.toNat ≤ 10^width) (small : c.toNat < m.toNat)
    (n : Nat) : push m (digits n) c = digits (n*m.toNat+c.toNat) := by
  have fits := Nat.lt_of_le_of_lt factor width_exact.1
  have room := Nat.le_trans (Nat.mul_le_mul_right base factor) (by decide : 10^width*base ≤ 2^64)
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n
      rw [digits,if_pos rfl,push,Nat.zero_mul,Nat.zero_add,digits]
      have exact := Nat.lt_trans small fits
      have low : c.toUInt32 = c.toNat.toUInt32 := by
        rw [← UInt32.toNat_inj,UInt64.toNat_toUInt32,Nat.toUInt32,UInt32.toNat_ofNat']
      rw [low,Nat.div_eq_of_lt exact,digits,if_pos rfl]
      simp [← UInt64.toNat_inj (a:=c) (b:=0)]
    have pos : 0 < n*m.toNat+c.toNat :=
      Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero zero)
        (Nat.lt_of_le_of_lt (Nat.zero_le _) small)) (Nat.le_add_right ..)
    let x := n.toUInt32.toUInt64
    let z := x*m+c
    have lo : x.toNat = n%base := by
      rw [show x = n.toUInt32.toUInt64 from rfl,UInt32.toNat_toUInt64];rfl
    have limb : x.toNat < base := by rw [lo];exact Nat.mod_lt _ (by decide)
    obtain ⟨_,step,next⟩ := carry limb room small
    have split : n*m.toNat+c.toNat = z.toNat+base*(n/base*m.toNat) := by
      have rep := congrArg (fun k => k*m.toNat+c.toNat) (Nat.mod_add_div n base).symm
      dsimp only at rep
      rw [show z = x*m+c from rfl,step,lo,rep,Nat.add_mul,Nat.mul_assoc]
      ac_rfl
    have exact : (z >>> 32).toNat = z.toNat/base := by
      rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
      rfl
    have low : z.toUInt32 = (n*m.toNat+c.toNat).toUInt32 := by
      rw [← UInt32.toNat_inj,UInt64.toNat_toUInt32,split,Nat.toUInt32,UInt32.toNat_ofNat',
        Nat.add_mul_mod_self_left]
    have high : n/base*m.toNat+(z >>> 32).toNat = (n*m.toNat+c.toNat)/base := by
      rw [exact,split,Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.add_comm]
    rw [digits,if_neg zero,push,digits.eq_1 (n*m.toNat+c.toNat),if_neg (Nat.ne_of_gt pos)]
    change z.toUInt32 :: push m (digits (n/base)) (z >>> 32) = _
    rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide))
      (by rwa [exact]),low,high]

def block (bs : List UInt8) (xs : Magnitude) :=
  push (DecimalDigits.scale bs) xs (bs.foldl accumulate 0)

theorem block_eq {bs : List UInt8} (ok : ∀ b ∈ bs, digit b = true)
    (len : bs.length ≤ width) (n : Nat) : block bs (digits n) = digits (bs.foldl step n) := by
  have fits := Nat.le_trans len (by decide : width ≤ limit)
  obtain ⟨exact,small⟩ := block_ok ok fits
  have val : bs.foldl step n = n*10^bs.length + DecimalDigits.number bs := fold_add bs n 0
  have factor : (DecimalDigits.scale bs).toNat ≤ 10^width := by
    rw [scale_eq fits]
    exact Nat.pow_le_pow_right (by decide) len
  rw [val,block,push_eq factor small,scale_eq fits,exact]

def scan : List UInt8 → Magnitude → Magnitude
  | [],xs => xs
  | b::bs,xs => scan ((b::bs).drop width) (block ((b::bs).take width) xs)
termination_by bs _ => bs.length
decreasing_by simp [width];omega

theorem scan_eq (bs : List UInt8) (ok : ∀ b ∈ bs, digit b = true) (n : Nat) :
    scan bs (digits n) = digits (bs.foldl step n) := by
  cases shape : bs with
  | nil => rw [scan];rfl
  | cons b bs =>
    rw [shape] at ok
    have init : ∀ d ∈ (b::bs).take width, digit d = true :=
      fun d h => ok d (List.mem_of_mem_take h)
    have rest : ∀ d ∈ (b::bs).drop width, digit d = true :=
      fun d h => ok d (List.mem_of_mem_drop h)
    rw [scan,block_eq init (List.length_take_le ..),scan_eq ((b::bs).drop width) rest,
      ← List.foldl_append,List.take_append_drop]
termination_by bs.length
decreasing_by simp [shape,width];omega

def parse (s : String) : Option Magnitude := do
  guard (numeral s)
  return scan s.toUTF8.data.toList []

theorem parse_eq (s : String) : parse s = s.toNat?.map digits := by
  rw [parse,numeral_eq]
  by_cases valid : s.isNat
  · obtain ⟨_,all,fold⟩ := ascii valid
    have bytes := List.all_eq_true.mp ((alphabet s).mpr all)
    have read := scan_eq s.toUTF8.data.toList bytes 0
    rw [digits,if_pos rfl] at read
    rw [show s.toUTF8.data.toList = s.data.flatMap String.utf8EncodeChar from rfl,
      encoded_fold _ _ all] at read
    simp [String.toNat?,valid,guard,fold]
    exact read
  · simp [String.toNat?,valid,guard]

-- str::parse::<u64>() is used on an already checked digit token.
-- Specify its full-width contract, independently of host index size.
def narrow (bs : List UInt8) :=
  let n := DecimalDigits.number bs
  if n < radix then some n.toUInt64 else none

def Cached (s : Store) :=
  read s.values (index 0) false = some (field false true (.pooled [1]))

theorem initial (h : Hash) :
    let s := (Store.empty.assign h [1] true).2
    History h s ∧ Cached s := ⟨(WordPool.initial h).2,rfl⟩

theorem Cached.kept {s t : Store} (cache : Cached s) (old : Preserves s.values t.values) :
    Cached t := retained old cache

def token (h : Hash) (s : Store) (minus : Bool) (word : String) :
    Option (Word × Store) := do
  guard (numeral word)
  let bs := word.toUTF8.data.toList
  if let some x := narrow bs then
    if minus = false ∨ x = 0 then return (single x,s)
    if x = 1 then return (index 0,s)
  return s.assign h (scan bs []) minus

def signedValue (minus : Bool) (n : Nat) : Int := if minus then -(n : Int) else n

private theorem fast {s h} (ok : History h s) (room : s.values.size < radix) (cache : Cached s)
    (n : Nat) (small : n < radix) (minus : Bool) :
    (if minus = false ∨ n.toUInt64 = 0 then (single n.toUInt64,s)
     else if n.toUInt64 = 1 then (index 0,s) else issue h s (signedValue minus n)) =
      issue h s (signedValue minus n) := by
  have cast : n.toUInt64.toNat = n := Nat.mod_eq_of_lt small
  split
  · next yes =>
    have same : signedValue minus n = (value (single n.toUInt64) : Int) := by
      rw [(single_exact _).1]
      rcases yes with rfl|zero
      · simp [signedValue,cast]
      · rw [zero] at cast
        have zeroN : n = 0 := cast.symm
        simp [signedValue,zeroN]
    rw [same,immediate ok room (a:=single n.toUInt64) rfl rfl]
  · next nope =>
    split
    · next one =>
      have neg : minus = true := by cases minus <;> simp_all
      rw [one] at cast
      have oneN : n = 1 := cast.symm
      rw [neg,oneN]
      exact (reuse ok room (a:=index 0) rfl cache).symm
    · rfl

theorem token_eq {s h} (ok : History h s) (room : s.values.size < radix) (cache : Cached s)
    (minus : Bool) (word : String) :
    token h s minus word = word.toNat?.map (fun n => issue h s (signedValue minus n)) := by
  by_cases valid : word.isNat
  · obtain ⟨_,all,fold⟩ := ascii valid
    let bs := word.toUTF8.data.toList
    let n := DecimalDigits.number bs
    have parsed : word.toNat? = some n := by
      rw [String.toNat?,if_pos valid,fold]
      exact congrArg some (encoded_fold word.data 0 all).symm
    have scan_ok : scan bs [] = digits n := by
      have eq := scan_eq bs (List.all_eq_true.mp ((alphabet word).mpr all)) 0
      rwa [digits,if_pos rfl] at eq
    obtain ⟨trim,same⟩ := digits_exact n
    have issued : s.assign h (scan bs []) minus = issue h s (signedValue minus n) := by
      rw [scan_ok,assign_eq h s trim,integer,same]
      rfl
    unfold bs at issued
    rw [parsed,token,numeral_eq]
    by_cases small : n < radix
    · have hit : narrow bs = some n.toUInt64 := if_pos small
      unfold bs at hit
      simp only [guard,valid,if_true,bind,Option.bind,pure,hit,issued,Option.map_some]
      have eq := congrArg some (fast ok room cache n small minus)
      by_cases zero : minus = false ∨ n.toUInt64 = 0
      · rw [if_pos zero] at eq ⊢; exact eq
      · rw [if_neg zero] at eq ⊢
        by_cases one : n.toUInt64 = 1
        · rw [if_pos one] at eq ⊢; exact eq
        · rw [if_neg one]
    · have miss : narrow bs = none := if_neg small
      unfold bs at miss
      simp only [guard,valid,if_true,bind,Option.bind,pure,miss,issued,Option.map_some]
  · simp [token,numeral_eq,String.toNat?,valid,guard]

#print axioms width_exact
#print axioms push_eq
#print axioms scan_eq
#print axioms parse_eq
#print axioms token_eq
end No.WordPool.Numeral

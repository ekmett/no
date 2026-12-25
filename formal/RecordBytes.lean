import RecordInputs
import Encoding

/- Decimal input and little-endian emission for the 16-bit wire cells
   in proof/src/record.rs. Lexing the plan and assigning its gate indices
   precede these operations. -/
namespace No.RecordLimbs
open Encoding

private def pair (x : UInt64) :=
  let y := x.toUInt16
  [y.toUInt8,(y >>> 8).toUInt8]

def emit (xs : Words) : Bytes := xs.flatMap pair

private theorem pair_eq {x : UInt64} (fit : x.toNat < base) :
    pair x = little 2 x.toNat := by
  have low : x.toUInt16.toNat = x.toNat := by
    rw [UInt64.toNat_toUInt16,Nat.mod_eq_of_lt fit]
  simp only [pair,little,List.cons.injEq,← UInt8.toNat_inj,
    UInt16.toNat_toUInt8,UInt16.toNat_shiftRight,low,Nat.shiftRight_eq_div_pow]
  exact ⟨rfl,rfl,trivial⟩

theorem emit_eq {xs n} (ok : Fits n xs) : emit xs = limbBytes n (value xs) := by
  induction xs generalizing n with
  | nil => rw [← ok.1]; rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok.2
    have size : value (x::xs) = x.toNat + base * value xs := rfl
    rw [← ok.1, List.length_cons, limbBytes,size,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt head,
      Nat.add_mul_div_left _ _ (by decide : 0 < base), Nat.div_eq_of_lt head, Nat.zero_add,
      ← pair_eq head, ← ih ⟨rfl,tail⟩]
    rfl

theorem emit_roundtrip {xs n} (ok : Fits n xs) : decode (emit xs) = value xs := by
  rw [emit_eq ok, two_bytes]
  apply roundtrip
  have range := digits_some.mp (Option.isSome_iff_exists.mpr ⟨xs,digits_iff.mpr ⟨ok,rfl⟩⟩)
  rw [Nat.pow_mul]
  exact range

-- Multiply the current wire by ten and add a digit. The initial digit
-- and every later carry are less than ten.
private def push : Words → UInt64 → Option Words
  | [], c => if c == 0 then some [] else none
  | x::xs, c =>
    let y := x*10+c
    (push xs (y/65536)).map ((y%65536) :: ·)

private theorem push_eq {n xs} {c : UInt64} (hx : Fits n xs) (small : c.toNat < 10) :
    push xs c = digits n (value xs * 10 + c.toNat) := by
  induction xs generalizing n c with
  | nil =>
    rw [← hx.1]
    change (if c == 0 then some [] else none) = digits 0 (0*10+c.toNat)
    simp [digits, ← UInt64.toNat_inj (a:=c) (b:=0)]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp hx.2
    have y : (x*10+c).toNat = x.toNat * 10 + c.toNat := by
      rw [UInt64.toNat_add,UInt64.toNat_mul]
      change (x.toNat * 10 % 2^64 + c.toNat) % 2^64 = _
      unfold base at head
      omega
    have q : ((x*10+c)/65536).toNat = (x.toNat*10+c.toNat)/base := by
      rw [UInt64.toNat_div,y]
      rfl
    have qsmall : ((x*10+c)/65536).toNat < 10 := by
      rw [q]
      unfold base at *
      omega
    have low : (x*10+c)%65536 = ((value (x::xs)*10+c.toNat)%base).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod,y, Nat.toUInt64,UInt64.toNat_ofNat']
      change (x.toNat*10+c.toNat)%base = ((x.toNat + base * value xs)*10+c.toNat)%base%2^64
      unfold base
      omega
    have high : value xs * 10 + ((x*10+c)/65536).toNat = (value (x::xs)*10+c.toNat)/base := by
      rw [q]
      change _ = ((x.toNat + base * value xs)*10+c.toNat)/base
      unfold base
      omega
    rw [← hx.1,List.length_cons,digits,push,ih ⟨rfl,tail⟩ qsmall,low,high]

private def accumulate (acc : Option Words) (c : Char) :=
  acc.bind fun xs => push xs (c.toNat - '0'.toNat).toUInt64

private theorem step {c : Char} (valid : c.isDigit = true) (n v) :
    accumulate (digits n v) c = digits n (v * 10 + (c.toNat - '0'.toNat)) := by
  have small : c.toNat - '0'.toNat < 10 := by
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq,
      UInt32.le_iff_toNat_le] at valid
    change _ ∧ c.val.toNat ≤ 57 at valid
    change c.val.toNat - 48 < 10
    omega
  cases h : digits n v with
  | none =>
    have no : ¬v < base^n := by rw [← digits_some,h]; simp
    have bad : ¬ v*10+(c.toNat - '0'.toNat) < base^n := by omega
    rw [← digits_some] at bad
    cases how : digits n (v*10+(c.toNat - '0'.toNat)) with
    | none => rfl
    | some xs => exact (bad (by rw [how]; rfl)).elim
  | some xs =>
    obtain ⟨bound,rfl⟩ := digits_iff.mp h
    have eq : (c.toNat - '0'.toNat).toUInt64.toNat = c.toNat - '0'.toNat := by
      rw [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    change push xs (c.toNat - '0'.toNat).toUInt64 = _
    rw [push_eq bound (by rw [eq]; exact small),eq]

private theorem fold_digits (n : Nat) (s : String) (i : String.Pos) (v : Nat)
    (ok : s.anyAux s.endPos (fun c => !c.isDigit) i = false) :
    String.foldlAux accumulate s s.endPos i (digits n v) =
      digits n (String.foldlAux (fun x c => x*10 + (c.toNat - '0'.toNat)) s s.endPos i v) := by
  conv => lhs; rw [String.foldlAux]
  conv => rhs; rw [String.foldlAux]
  rw [String.anyAux] at ok
  split
  · rename_i lt
    rw [dif_pos lt] at ok
    split at ok
    · contradiction
    · rename_i hd
      have valid : (s.get i).isDigit = true := by simpa using hd
      rw [step valid, fold_digits n s (s.next i) _ ok]
  · rfl
termination_by s.endPos.1 - i.1
decreasing_by exact Nat.sub_lt_sub_left (by assumption : i < s.endPos) (String.lt_next s i)

-- The Rust header limits bytes, while TextRecord limits characters.
-- Each accepted digit advances the UTF-8 cursor by exactly one byte.
private theorem digit_length {s : String} (valid : s.isNat = true) :
    s.utf8ByteSize = s.length := by
  have all : s.anyAux s.endPos (fun c => !c.isDigit) 0 = false := by
    simp [String.isNat,String.all,String.any] at valid
    exact valid.2
  suffices ∀ (cs : List Char) (i : String.Pos),
      (∀ j, i ≤ j → s.get j = String.utf8GetAux cs i j) →
      i.byteIdx + String.utf8ByteSize.go cs = s.endPos.byteIdx →
      s.anyAux s.endPos (fun c => !c.isDigit) i = false →
      String.utf8ByteSize.go cs = cs.length by
    exact this s.data 0 (by cases s; intros; rfl) (by cases s; simp [String.endPos,String.utf8ByteSize]) all
  intro cs
  induction cs with
  | nil => intros; rfl
  | cons c cs ih =>
    intro i reads count checked
    have get : s.get i = c := by rw [reads i (String.Pos.le_iff.mpr (Nat.le_refl _)),String.utf8GetAux]; simp
    rw [String.utf8ByteSize.go] at count ⊢
    have lt : i < s.endPos := by
      have := c.utf8Size_pos
      rw [String.Pos.lt_iff]
      omega
    rw [String.anyAux,dif_pos lt,get] at checked
    split at checked
    · contradiction
    next hd =>
      have one : c.utf8Size = 1 := by
        have digit : c.isDigit = true := by simpa using hd
        simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at digit
        have upper : c.val ≤ 127 := UInt32.le_trans digit.2 (by decide)
        exact if_pos upper
      simp only [String.next,get] at checked
      have pos : (i+c).byteIdx = i.byteIdx + 1 := by simp [String.Pos.addChar_eq,one]
      have rest : ∀ j, i+c ≤ j → s.get j = String.utf8GetAux cs (i+c) j := by
        intro j after
        rw [String.Pos.le_iff,pos] at after
        have diff : i ≠ j := by intro e; subst j; omega
        rw [reads _ (by rw [String.Pos.le_iff]; omega),String.utf8GetAux,if_neg diff]
      rw [ih (i+c) rest (by omega) checked,one]
      rfl

-- Before the loop, reject the empty token, more than 160 ASCII digits
-- and all other characters, including a sign and surrounding whitespace.
def parse (n : Nat) (s : String) : Option Words := do
  guard (s.utf8ByteSize ≤ 160 ∧ s.isNat = true)
  s.foldl accumulate (some (List.replicate n 0))

theorem parse_eq (n : Nat) (s : String) :
    parse n s = (TextRecord.number s).bind (digits n) := by
  by_cases valid : s.isNat = true
  · by_cases size : s.length ≤ 160
    · have check : s.anyAux s.endPos (fun c => !c.isDigit) 0 = false := by
        simp [String.isNat,String.all,String.any] at valid
        exact valid.2
      simp [parse,TextRecord.number,guard,digit_length valid,size,valid,String.toNat?,String.foldl,← digits_zero,
        fold_digits _ _ _ _ check]
    · simp [parse,TextRecord.number,guard,digit_length valid,size]
      rfl
  · simp [parse,TextRecord.number,guard,valid,String.toNat?]

#guard parse 1 "0065535" == some [65535]
#guard parse 1 "65536" == none
#guard parse 1 "０" == none
#guard parse 1 (String.mk (List.replicate 160 '0')) == some [0]
#guard parse 1 (String.mk (List.replicate 161 '0')) == none

open Record Boundary

def read (n : Nat) (s : String) := (parse n s).map value

theorem read_iff {n s v} :
    read n s = some v ↔ TextRecord.number s = some v ∧ v < 2^(16*n) := by
  rw [read,parse_eq,Nat.pow_mul]
  cases token : TextRecord.number s with
  | none => simp
  | some x =>
    simp only [Option.bind_some, Option.some.injEq]
    cases got : digits n x with
    | none =>
      have h : ¬ x < base^n := by rw [← digits_some,got]; simp
      simp only [Option.map_none,reduceCtorEq, false_iff]
      exact fun ⟨eq,fit⟩ => h (eq ▸ fit)
    | some xs =>
      have h := digits_some.mp (Option.isSome_iff_exists.mpr ⟨_,got⟩)
      simp only [Option.map_some,Option.some.injEq,(digits_iff.mp got).2]
      exact ⟨fun eq => ⟨eq,eq ▸ h⟩,And.left⟩

private theorem tokens_iff {n} (tokens : List String) (xs) :
    tokens.mapM (read n) = some xs ↔
      tokens.mapM TextRecord.number = some xs ∧ ∀ x ∈ xs, x < 2^(16*n) := by
  induction tokens generalizing xs with
  | nil => cases xs <;> simp
  | cons t ts ih =>
    cases xs <;> simp [List.mapM_cons,Option.bind_eq_some_iff,read_iff,ih] <;> grind

private theorem collected {xs limit} (slots : Slots) (ok : ∀ x ∈ xs, x < limit) :
    ∀ x ∈ collect slots xs, x < limit := by
  induction slots generalizing xs with
  | nil => simp [collect]
  | cons w ws ih =>
    cases xs with
    | nil => cases w <;> simp [collect]
    | cons x xs =>
      obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
      cases w <;> simp [collect,h] <;> exact ih t

def emitAll (n : Nat) (xs : List Nat) : Option Bytes := do
  let words ← xs.mapM (digits n)
  return words.flatMap emit

theorem emitAll_eq {n xs} (fit : ∀ x ∈ xs, x < 2^(16*n)) :
    emitAll n xs = some (cells n xs) := by
  rw [show 2^(16*n) = base^n from Nat.pow_mul ..] at fit
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp fit
    obtain ⟨w,got⟩ := Option.isSome_iff_exists.mp (digits_some.mpr h)
    obtain ⟨small,eq⟩ := digits_iff.mp got
    obtain ⟨ws,right,done⟩ := Option.bind_eq_some_iff.mp (ih t)
    have out : ws.flatMap emit = cells n xs := Option.some.inj done
    simp [emitAll,List.mapM_cons,got,right,emit_eq small,eq,cells] at out ⊢
    exact out

-- The compact format adds a canonical spelling check. All definitions
-- and tests have succeeded by the time an emitted payload can escape.
def payload (p : Plan) (c : SlotSweep.Colors) (tokens : List String) := do
  let data ← tokens.mapM (read (p.width/16))
  guard (tokens = data.map toString)
  (replay p c data).map (List.flatMap emit)

theorem payload_iff {source p c text line tokens bytes}
    (parsed : TextRecord.decodePlan source = some p)
    (safe : ExactSweep.validate p c = true)
    (one : TextRecord.lines text = [line]) (fields : line.splitOn " " = "$boundary" :: tokens) :
    payload p c tokens = some bytes ↔
      ∃ full xs, record p text = some full ∧ prepare p full = some xs ∧ check p full = true ∧
        bytes = cells (p.width/16) xs := by
  obtain ⟨n,size,_,range,_⟩ := TextRecord.decoded_layout parsed
  have width : p.width/16 = n := by omega
  have rd : ∀ full, record p text = some full ↔
      ∃ data, tokens.mapM TextRecord.number = some data ∧ tokens = data.map toString ∧
        reconstruct p data = some full := by
    intro full
    simp [record,one,fields,guard,Option.bind_eq_some_iff]
  have stream (data) : (replay p c data).map (List.flatMap emit) =
      (ExactSweep.replayExact p c data).bind (emitAll (p.width/16)) := by
    rw [replay_eq size range safe,width]
    cases ExactSweep.replayExact p c data with
    | none => rfl
    | some xs =>
      simp [emitAll]
      cases xs.mapM (digits n) <;> rfl
  simp only [payload, Option.bind_eq_bind,stream,Option.bind_eq_some_iff,tokens_iff,
    ExactSweep.replay_iff safe,rd]
  constructor
  · rintro ⟨ds,⟨num,_⟩,_,canonical,xs,⟨full,rec,ready,ok⟩,out⟩
    have spell : tokens = ds.map toString := by
      unfold guard at canonical
      split at canonical <;> first | assumption | contradiction
    have fits := (prepare_iff.mp ready).2.1
    rw [size] at fits
    rw [width,emitAll_eq fits] at out
    exact ⟨full,xs,⟨ds,num,spell,rec⟩,ready,ok,by rw [width,Option.some.inj out]⟩
  · rintro ⟨full,xs,⟨ds,num,spell,rec⟩,ready,ok,rfl⟩
    have fits := (prepare_iff.mp ready).2.1
    rw [size] at fits
    have inBounds : ∀ x ∈ ds, x < 2^(16*n) := by
      rw [(unique_payload ready ok ds).mp rec]
      exact collected _ fits
    rw [width]
    exact ⟨ds,⟨num,inBounds⟩,(),by simp [guard,spell],xs,⟨full,rec,ready,ok⟩,emitAll_eq fits⟩

#print axioms emit_eq
#print axioms emit_roundtrip
#print axioms parse_eq
#print axioms read_iff
#print axioms emitAll_eq
#print axioms payload_iff
end No.RecordLimbs

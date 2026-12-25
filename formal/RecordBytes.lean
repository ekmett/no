import RecordInputs
import ExactAllocation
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

private def digitValue (c : Char) := c.toNat - '0'.toNat
private def decimalValue (cs : List Char) := cs.foldl (fun x c => x*10+digitValue c) 0

private theorem digitChar {c : Char} (valid : c.isDigit = true) :
    digitValue c < 10 ∧ Nat.digitChar (digitValue c) = c ∧ (digitValue c = 0 ↔ c = '0') := by
  have range : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le] at valid
    exact valid
  have h : ∀ x : Fin 10, (Nat.digitChar x).toNat = x+48 := by decide
  have lt : digitValue c < 10 := by change c.toNat - 48 < 10; omega
  refine ⟨lt,?_,?_⟩
  · apply Char.ext
    apply UInt32.toNat_inj.mp
    have := h ⟨digitValue c,lt⟩
    change (Nat.digitChar (digitValue c)).toNat = digitValue c + 48 at this
    change (Nat.digitChar (digitValue c)).toNat = c.toNat
    rw [this]
    change c.toNat - 48 + 48 = c.toNat
    omega
  · constructor
    · intro z
      apply Char.ext
      apply UInt32.toNat_inj.mp
      change c.toNat = 48
      change c.toNat - 48 = 0 at z
      omega
    · rintro rfl; rfl

private def accumulate (acc : Option Words) (c : Char) :=
  acc.bind fun xs => push xs (c.toNat - '0'.toNat).toUInt64

private theorem step {c : Char} (valid : c.isDigit = true) (n v) :
    accumulate (digits n v) c = digits n (v * 10 + (c.toNat - '0'.toNat)) := by
  have small : c.toNat - '0'.toNat < 10 := (digitChar valid).1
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

private theorem fold_digits (n : Nat) (cs : List Char) (v : Nat)
    (ok : ∀ c ∈ cs, c.isDigit = true) :
    cs.foldl accumulate (digits n v) =
      digits n (cs.foldl (fun x c => x*10 + (c.toNat - '0'.toNat)) v) := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨digit,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.foldl_cons,List.foldl_cons,step digit,ih _ rest]

-- The Rust header limits bytes, while TextRecord limits characters.
-- Each accepted digit advances the UTF-8 cursor by exactly one byte.
private theorem cursor (s : String) :
    (s.anyAux s.endPos (fun c => !c.isDigit) 0 = false ↔ ∀ c ∈ s.data, c.isDigit = true) ∧
    ((∀ c ∈ s.data, c.isDigit = true) → s.utf8ByteSize = s.length ∧
      ∀ {α : Type} (f : α → Char → α) (v : α), s.foldl f v = s.data.foldl f v) := by
  suffices ∀ (cs : List Char) (i : String.Pos),
      (∀ j, i ≤ j → s.get j = String.utf8GetAux cs i j) →
      i.byteIdx + String.utf8ByteSize.go cs = s.endPos.byteIdx →
      (s.anyAux s.endPos (fun c => !c.isDigit) i = false ↔ ∀ c ∈ cs, c.isDigit = true) ∧
      ((∀ c ∈ cs, c.isDigit = true) → String.utf8ByteSize.go cs = cs.length ∧
        ∀ {α : Type} (f : α → Char → α) (v : α), String.foldlAux f s s.endPos i v = cs.foldl f v) by
    exact this s.data 0 (by cases s; intros; rfl) (by cases s; simp [String.endPos,String.utf8ByteSize])
  intro cs
  induction cs with
  | nil =>
    intro i _ count
    have stop : ¬i < s.endPos := by
      rw [String.Pos.lt_iff]
      simp [String.utf8ByteSize.go] at count
      omega
    rw [String.anyAux,dif_neg stop]
    refine ⟨by simp,fun _ => ⟨rfl,?_⟩⟩
    intro α f v
    rw [String.foldlAux,dif_neg stop]
    rfl
  | cons c cs ih =>
    intro i reads count
    have get : s.get i = c := by rw [reads i (String.Pos.le_iff.mpr (Nat.le_refl _)),String.utf8GetAux]; simp
    rw [String.utf8ByteSize.go] at count ⊢
    have lt : i < s.endPos := by
      have := c.utf8Size_pos
      rw [String.Pos.lt_iff]
      omega
    rw [String.anyAux,dif_pos lt,get]
    by_cases digit : c.isDigit = true
    · have one : c.utf8Size = 1 := by
        simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq] at digit
        have upper : c.val ≤ 127 := UInt32.le_trans digit.2 (by decide)
        exact if_pos upper
      have pos : (i+c).byteIdx = i.byteIdx + 1 := by simp [String.Pos.addChar_eq,one]
      have rest : ∀ j, i+c ≤ j → s.get j = String.utf8GetAux cs (i+c) j := by
        intro j after
        rw [String.Pos.le_iff,pos] at after
        have diff : i ≠ j := by intro e; subst j; omega
        rw [reads _ (by rw [String.Pos.le_iff]; omega),String.utf8GetAux,if_neg diff]
      obtain ⟨valid,walk⟩ := ih (i+c) rest (by omega)
      refine ⟨by simpa [digit,String.next,get] using valid,fun all => ?_⟩
      obtain ⟨size,fold⟩ := walk (List.forall_mem_cons.mp all).2
      refine ⟨by rw [size,one]; rfl,?_⟩
      intro α f v
      rw [String.foldlAux,dif_pos lt]
      simp only [String.next,get,List.foldl_cons,fold]
    · simp [digit]

private theorem ascii {s : String} (valid : s.isNat = true) :
    s.utf8ByteSize = s.length ∧ (∀ c ∈ s.data, c.isDigit = true) ∧
    ∀ {α : Type} (f : α → Char → α) (v : α), s.foldl f v = s.data.foldl f v := by
  simp [String.isNat,String.all,String.any] at valid
  have digits := (cursor s).1.mp valid.2
  obtain ⟨len,fold⟩ := (cursor s).2 digits
  exact ⟨len,digits,fold⟩

-- Before the loop, reject the empty token, more than 160 ASCII digits
-- and all other characters, including a sign and surrounding whitespace.
def parse (n : Nat) (s : String) : Option Words := do
  guard (s.utf8ByteSize ≤ 160 ∧ s.isNat = true)
  s.foldl accumulate (some (List.replicate n 0))

theorem parse_eq (n : Nat) (s : String) :
    parse n s = (TextRecord.number s).bind (digits n) := by
  by_cases valid : s.isNat = true
  · obtain ⟨bytes,all,fold⟩ := ascii valid
    by_cases size : s.length ≤ 160
    · simp [parse,TextRecord.number,guard,bytes,size,valid,String.toNat?,fold,← digits_zero,
        fold_digits _ _ _ all]
    · simp [parse,TextRecord.number,guard,bytes,size]
      rfl
  · simp [parse,TextRecord.number,guard,valid,String.toNat?]

#guard parse 1 "0065535" == some [65535]
#guard parse 1 "65536" == none
#guard parse 1 "０" == none
#guard parse 1 (String.mk (List.replicate 160 '0')) == some [0]
#guard parse 1 (String.mk (List.replicate 161 '0')) == none

-- Decimal printing repeatedly removes the last digit. The positive
-- prefix of a numeral without a leading zero supplies enough fuel
-- to recover every earlier digit, including internal zeroes.
private theorem repr_head {n fuel} (lt : n < fuel) (pos : 0 < n) (ds : List Char) :
    (Nat.toDigitsCore 10 fuel n ds).head? ≠ some '0' := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
    rw [Nat.toDigitsCore]
    split
    · have nz : ∀ x : Fin 10, x.val ≠ 0 → Nat.digitChar x.val ≠ '0' := by decide
      have goal := nz ⟨n%10,by omega⟩ (by change n%10 ≠ 0; omega)
      simpa using goal
    · exact ih (by omega) (by omega) _

private theorem snoc {motive : List Char → Prop} (xs : List Char)
    (nil : motive []) (append_singleton : ∀ ys c, motive ys → motive (ys++[c])) : motive xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons x xs ih => rw [List.reverse_cons]; exact append_singleton xs.reverse x ih

private theorem decimal_repr {cs : List Char} (nonempty : cs ≠ [])
    (digits : ∀ c ∈ cs, c.isDigit = true) (head : cs.head? ≠ some '0') :
    cs.length ≤ decimalValue cs ∧
    ∀ fuel ds, cs.length ≤ fuel → Nat.toDigitsCore 10 fuel (decimalValue cs) ds = cs ++ ds := by
  induction cs using snoc with
  | nil => contradiction
  | append_singleton cs c ih =>
    obtain ⟨lt,char,zero⟩ := digitChar (digits c (by simp))
    by_cases empty : cs = []
    · subst cs
      have nz : 0 < digitValue c := Nat.pos_of_ne_zero (fun z => head (by rw [zero.mp z]; rfl))
      have run : decimalValue ([] ++ [c]) = digitValue c := by simp [decimalValue]
      rw [run]
      refine ⟨nz,?_⟩
      rintro (_|f) ds le
      · simp at le
      · rw [Nat.toDigitsCore,if_pos (by omega : digitValue c / 10 = 0),Nat.mod_eq_of_lt lt,char]
        rfl
    have hd : cs.head? ≠ some '0' := by
      cases cs with
      | nil => contradiction
      | cons => exact head
    obtain ⟨lower,eq⟩ := ih empty (fun _ h => digits _ (List.mem_append_left _ h)) hd
    have positive : 0 < cs.length := List.length_pos_iff.mpr empty
    have run : decimalValue (cs ++ [c]) = decimalValue cs * 10 + digitValue c := by simp [decimalValue]
    rw [run,List.length_append,List.length_singleton]
    refine ⟨by omega,?_⟩
    rintro (_|f) ds le
    · omega
    · rw [Nat.toDigitsCore,show (decimalValue cs * 10 + digitValue c)/10 = decimalValue cs by omega,
        if_neg (by omega : decimalValue cs ≠ 0),show (decimalValue cs*10+digitValue c)%10 = digitValue c by omega,char,
        eq f _ (by omega)]
      simp

-- Counting the decimal budget down, independently of the printer's
-- fuel, proves both parse-after-print and the bound on token length.
private theorem printed_prefix {budget n fuel : Nat} (nonzero : 0 < budget)
    (bound : n < 10^budget) (enough : n < fuel) (ds : List Char) :
    ∃ cs, Nat.toDigitsCore 10 fuel n ds = cs ++ ds ∧ cs ≠ [] ∧ cs.length ≤ budget ∧
      (∀ c ∈ cs, c.isDigit = true) ∧ decimalValue cs = n := by
  induction budget generalizing fuel n ds with
  | zero => contradiction
  | succ k ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      have digit : ∀ a : Fin 10, (Nat.digitChar a).isDigit = true ∧
          digitValue (Nat.digitChar a) = a.val := by decide
      have ⟨valid,value⟩ := digit ⟨n%10,by omega⟩
      change (Nat.digitChar (n%10)).isDigit = true at valid
      change digitValue (Nat.digitChar (n%10)) = n%10 at value
      rw [Nat.pow_succ] at bound
      rw [Nat.toDigitsCore]
      split
      · exact ⟨[Nat.digitChar (n%10)],rfl,by simp,by simp,by simpa using valid,by
          simpa [decimalValue,show n%10 = n by omega] using value⟩
      · have pos : 0 < k := by
          cases k with
          | zero => simp at bound; omega
          | succ => omega
        obtain ⟨pre,eq,_,size,digits,parsed⟩ :=
          ih pos (n:=n/10) (fuel:=f) (by omega) (by omega) (Nat.digitChar (n%10) :: ds)
        refine ⟨pre ++ [Nat.digitChar (n%10)],by simp [eq],by simp,by simpa using size,?_,?_⟩
        · exact List.forall_mem_append.mpr ⟨digits,by simpa using valid⟩
        · have fold : decimalValue (pre ++ [Nat.digitChar (n%10)]) =
              decimalValue pre * 10 + digitValue (Nat.digitChar (n%10)) := by simp [decimalValue]
          rw [fold,parsed,value]
          omega

theorem printed {n : Nat} (bound : n < 10^160) :
    TextRecord.number (toString n) = some n ∧ ∀ c ∈ (toString n).data, c.isDigit = true := by
  obtain ⟨cs,repr,nonempty,size,digits,value⟩ :=
    printed_prefix (by decide : 0 < 160) bound (Nat.lt_succ_self _) []
  have same : (toString n).data = cs := repr.trans (List.append_nil _)
  rw [← same] at nonempty size digits value
  refine ⟨?_,digits⟩
  obtain ⟨bytes,fold⟩ := (cursor (toString n)).2 digits
  have nonzero : (toString n).endPos ≠ 0 := by
    intro h
    have empty : (toString n).utf8ByteSize = 0 := congrArg String.Pos.byteIdx h
    exact nonempty (List.length_eq_zero_iff.mp (bytes.symm.trans empty))
  have valid : (toString n).isNat = true := by
    simp [String.isNat,String.isEmpty,nonzero,String.all,String.any,(cursor _).1.mpr digits]
  have len : (toString n).length ≤ 160 := size
  simp only [TextRecord.number,guard,if_pos len,Option.bind_eq_bind,
    String.toNat?,if_pos valid,fold]
  exact congrArg some value

-- The boundary parser in tape.rs checks only the first byte and
-- length. On a valid digit string this is exactly canonical spelling.
def shortest (s : String) := decide (s.utf8ByteSize ≤ 1) || s.data.head? != some '0'

theorem shortest_iff {s v} (parsed : TextRecord.number s = some v) :
    shortest s = true ↔ s = toString v := by
  obtain ⟨_,_,got⟩ := Option.bind_eq_some_iff.mp parsed
  unfold String.toNat? at got
  split at got <;> try contradiction
  rename_i valid
  obtain ⟨size,all,fold⟩ := ascii valid
  have value : decimalValue s.data = v := by
    rw [fold] at got
    exact Option.some.inj got
  constructor
  · intro short
    by_cases head : s.data.head? = some '0'
    · have small : s.data.length ≤ 1 := by simpa [shortest,head,size] using short
      have eq : s = "0" := by
        apply String.ext
        change s.data = ['0']
        cases h : s.data with
        | nil => simp [h] at head
        | cons c cs =>
          rw [h] at small head
          simp at small head
          rw [head,small]
      subst s
      have zero : v = 0 := value.symm
      rw [zero]
      rfl
    · have nonempty : s.data ≠ [] := by
        intro h
        have empty : s = "" := String.ext h
        subst s
        contradiction
      obtain ⟨len,repr⟩ := decimal_repr nonempty all head
      apply String.ext
      rw [← value]
      change s.data = Nat.toDigitsCore 10 (decimalValue s.data + 1) (decimalValue s.data) []
      rw [repr _ _ (by omega),List.append_nil]
  · rintro rfl
    cases v with
    | zero => rfl
    | succ v =>
      apply Bool.or_eq_true_iff.mpr
      exact .inr (bne_iff_ne.mpr (repr_head (n:=v+1) (fuel:=v+1+1) (by omega) (by omega) []))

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

-- Every packed private cell in a valid plan fits the decimal reader,
-- including the full unsigned 512-bit range.
theorem packed_bound {source p full xs} (parsed : TextRecord.decodePlan source = some p)
    (ready : prepare p full = some xs) : ∀ x ∈ pack p xs, x < 10^160 := by
  obtain ⟨n,size,_,upper,_⟩ := TextRecord.decoded_layout parsed
  intro x mem
  have fit := collected _ (prepare_iff.mp ready).2.1 x mem
  refine Nat.lt_of_lt_of_le fit ?_
  rw [size,Nat.pow_mul,show 160 = 5 * 32 by decide,Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2^16 ≤ 10^5) n)
    (Nat.pow_le_pow_right (by decide) upper)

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

def compactWord (n : Nat) (s : String) := if shortest s then parse n s else none

#guard compactWord 1 "0" == some [0]
#guard compactWord 1 "00" == none
#guard compactWord 1 "0007" == none

theorem compactWord_eq (n : Nat) (s : String) :
    compactWord n s = (do
      let v ← read n s
      guard (s = toString v)
      digits n v) := by
  rw [compactWord,read]
  cases h : parse n s with
  | none => simp
  | some xs =>
    obtain ⟨v,tok,encoded⟩ := Option.bind_eq_some_iff.mp ((parse_eq n s).symm.trans h)
    have val := (digits_iff.mp encoded).2
    simp [val,shortest_iff tok,guard]
    split <;> simp [encoded] <;> rfl

private theorem compactWords_eq (n : Nat) (tokens : List String) :
    tokens.mapM (compactWord n) = (do
      let data ← tokens.mapM (read n)
      guard (tokens = data.map toString)
      data.mapM (digits n)) := by
  induction tokens with
  | nil => rfl
  | cons t ts ih =>
    cases h : read n t with
    | none => simp [List.mapM_cons,compactWord_eq n t,h]
    | some v =>
      cases len : ts.mapM (read n) with
      | none => simp [List.mapM_cons,compactWord_eq n t,h,ih,len]
      | some vs =>
        by_cases head : t = toString v <;> by_cases rest : ts = vs.map toString <;>
          simp only [List.mapM_cons,compactWord_eq n t,h,ih,len,
            Option.bind_eq_bind,Option.bind_some,guard] <;>
          simp [head,rest] <;> cases digits n v <;> rfl

-- Decimal input feeds the packed array directly. Any rejection drops
-- the provisional word stream before the caller can use its bytes.
def payload (p : Plan) (c : SlotSweep.Colors) (tokens : List String) := do
  let n := p.width/16
  let words ← tokens.mapM (compactWord n)
  let t ← Inputs.pending n p words.flatten.toArray
  (Scratch.run p c n t.read).map (List.flatMap emit)

theorem payload_eq {p : Plan} (positive : 0 < p.width/16) (c tokens) :
    payload p c tokens = (do
      let data ← tokens.mapM (read (p.width/16))
      guard (tokens = data.map toString)
      (replay p c data).map (List.flatMap emit)) := by
  let n := p.width/16
  rw [payload,compactWords_eq]
  cases vals : tokens.mapM (read n) with
  | none => rfl
  | some data =>
    by_cases spell : tokens = data.map toString
    · simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,guard,if_pos spell,replay]
      cases cell : data.mapM (digits n) with
      | none =>
        have bad : Inputs.flat n data = none := by simp [Inputs.flat,cell]
        dsimp [n] at bad
        simp [Inputs.build,guard,bad]
      | some ws =>
        have ok : Inputs.flat n data = some ws.flatten.toArray := by simp [Inputs.flat,cell]
        simp only [Option.bind_some,Inputs.pending_eq p positive ok]
        cases Inputs.build .opening n p data <;> rfl
    · simp [guard,spell]
      rfl

theorem payload_iff {source p c text tokens bytes}
    (parsed : TextRecord.decodePlan source = some p)
    (safe : ExactSweep.validate p c = true)
    (fields : compactFields text = some tokens) :
    payload p c tokens = some bytes ↔
      ∃ full xs, record p text = some full ∧ prepare p full = some xs ∧ check p full = true ∧
        bytes = cells (p.width/16) xs := by
  obtain ⟨n,size,positive,range,_⟩ := TextRecord.decoded_layout parsed
  have width : p.width/16 = n := by omega
  have rd : ∀ full, record p text = some full ↔
      ∃ data, tokens.mapM TextRecord.number = some data ∧ tokens = data.map toString ∧
        reconstruct p data = some full := by
    intro full
    simp [record,fields,guard,Option.bind_eq_some_iff]
  have stream (data) : (replay p c data).map (List.flatMap emit) =
      (ExactSweep.replayExact p c data).bind (emitAll (p.width/16)) := by
    rw [replay_eq size range safe,width]
    cases ExactSweep.replayExact p c data with
    | none => rfl
    | some xs =>
      simp [emitAll]
      cases xs.mapM (digits n) <;> rfl
  rw [payload_eq (by omega)]
  simp only [Option.bind_eq_bind,stream,Option.bind_eq_some_iff,tokens_iff,
    ExactSweep.replay_iff safe,rd]
  constructor
  · rintro ⟨ds,⟨num,_⟩,_,canonical,xs,⟨full,rec,ready,ok⟩,out⟩
    have spell : tokens = ds.map toString := by
      by_cases eq : tokens = ds.map toString
      · exact eq
      · simp [guard,eq] at canonical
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

-- This is the compact branch of the opening reader. Full assignments
-- have a separate grammar and are permitted before exact validation.
def framed (p : Plan) (c : SlotSweep.Colors) (raw : ByteArray) := do
  let text ← String.fromUTF8? raw
  let tokens ← compactFields text
  payload p c tokens

private theorem separates {n words} {tokens : List String}
    (valid : tokens.mapM (compactWord n) = some words) :
    ∀ s ∈ tokens, ∀ c ∈ s.data, c ≠ ' ' ∧ c ≠ '\n' := by
  induction tokens generalizing words with
  | nil => simp
  | cons s ts ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at valid
    obtain ⟨w,parsed,ws,rest,_⟩ := valid
    refine List.forall_mem_cons.mpr ⟨?_,ih rest⟩
    unfold compactWord at parsed
    split at parsed <;> try contradiction
    unfold parse at parsed
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp parsed
    simp [guard] at ok
    intro c h
    have digit := (ascii ok.2).2.1 c h
    constructor <;> rintro rfl <;> contradiction

-- Characterize framing independently of the splitter. A successful
-- token stream admits either ending, and no extra character anywhere.
theorem framed_payload_iff {p c raw bytes} :
    framed p c raw = some bytes ↔
      ∃ tokens last, payload p c tokens = some bytes ∧ (last = [] ∨ last = ['\n']) ∧
        String.fromUTF8? raw = some (String.mk ("$boundary".data ++
          (tokens.flatMap fun t => ' ' :: t.data) ++ last)) := by
  simp only [framed,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨text,read,tokens,got,ok⟩
    obtain ⟨last,ending,shape⟩ := compactFields_spelling got
    exact ⟨tokens,last,ok,ending,read.trans (congrArg some (String.ext shape))⟩
  · rintro ⟨tokens,last,ok,ending,read⟩
    have valid := separates (Option.bind_eq_some_iff.mp ok).choose_spec.1
    exact ⟨_,read,tokens,(compactFields_eq valid).mpr ⟨last,ending,rfl⟩,ok⟩

theorem framed_iff {source p c raw bytes}
    (parsed : TextRecord.decodePlan source = some p)
    (safe : ExactSweep.validate p c = true) :
    framed p c raw = some bytes ↔
      ∃ text full xs, String.fromUTF8? raw = some text ∧ (compactFields text).isSome = true ∧
        record p text = some full ∧ prepare p full = some xs ∧ check p full = true ∧
        bytes = cells (p.width/16) xs := by
  cases h : String.fromUTF8? raw with
  | none => simp [framed,h]
  | some text =>
    cases f : compactFields text with
    | none => simp [framed,h,f]
    | some ts =>
      simpa [framed,h,f] using payload_iff (bytes:=bytes) parsed safe f

theorem framed_spelling {source p c raw bytes}
    (parsed : TextRecord.decodePlan source = some p)
    (safe : ExactSweep.validate p c = true)
    (accepted : framed p c raw = some bytes) :
    ∃ xs last, bytes = cells (p.width/16) xs ∧ (last = [] ∨ last = ['\n']) ∧
      String.fromUTF8? raw = some (String.mk ("$boundary".data ++
        ((pack p xs).flatMap fun x => ' ' :: (toString x).data) ++ last)) := by
  obtain ⟨text,full,xs,read,tag,decoded,ready,ok,rfl⟩ := (framed_iff parsed safe).mp accepted
  obtain ⟨ts,fields⟩ := Option.isSome_iff_exists.mp tag
  simp [record,fields,guard,Option.bind_eq_some_iff] at decoded
  obtain ⟨data,_,rfl,got⟩ := decoded
  rw [(unique_payload ready ok data).mp got] at fields
  obtain ⟨last,ending,shape⟩ := compactFields_spelling fields
  refine ⟨xs,last,rfl,ending,?_⟩
  rw [read,Option.some.injEq]
  apply String.ext
  simpa [List.flatMap_map] using shape

-- From statement text and compact input bytes alone. The verified
-- allocator supplies the scratch layout, with no certificate input.
def compactBytes (source : String) (raw : ByteArray) : Option Bytes := do
  let p ← TextRecord.decodePlan source
  framed p (ExactAllocation.allocate p) raw

theorem compactBytes_iff {source raw bytes} :
    compactBytes source raw = some bytes ↔
      ∃ p text full xs, TextRecord.decodePlan source = some p ∧
        String.fromUTF8? raw = some text ∧ (compactFields text).isSome = true ∧
        record p text = some full ∧ prepare p full = some xs ∧ check p full = true ∧
        bytes = cells (p.width/16) xs := by
  cases parsed : TextRecord.decodePlan source with
  | none => simp [compactBytes,parsed]
  | some p =>
    simpa [compactBytes,parsed] using
      framed_iff (raw:=raw) (bytes:=bytes) parsed (ExactAllocation.checked parsed)

#print axioms emit_eq
#print axioms emit_roundtrip
#print axioms parse_eq
#print axioms read_iff
#print axioms emitAll_eq
#print axioms packed_bound
#print axioms printed
#print axioms shortest_iff
#print axioms compactWord_eq
#print axioms payload_eq
#print axioms payload_iff
#print axioms framed_payload_iff
#print axioms framed_iff
#print axioms framed_spelling
#print axioms compactBytes_iff
end No.RecordLimbs

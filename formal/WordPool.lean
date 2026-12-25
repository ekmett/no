import AnswerKey

/- Four-word inline integers and pool-backed scalars from numbers/src/lib.rs.
   A raw escaped word is meaningful only relative to its own live pool. -/
namespace No.WordPool
open AnswerKey

abbrev Word := List UInt64
abbrev Magnitude := List UInt32
abbrev radix : Nat := 2^64
abbrev cap : UInt64 := 0xffffffffffffffff

def number (xs : Magnitude) := (Digits.pooled xs).magnitude
def value (w : Word) := (Digits.inline w).magnitude

private def pair (x y : UInt32) := x.toUInt64 ||| (y.toUInt64 <<< 32)

private theorem pair_value (x y : UInt32) :
    (pair x y).toNat = x.toNat + base * y.toNat := by
  rw [pair,UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt32.toNat_toUInt64,UInt32.toNat_toUInt64,
    Nat.shiftLeft_eq]
  change x.toNat ||| (y.toNat * base % radix) = _
  have fit : y.toNat * base < radix := Nat.mul_lt_mul_of_pos_right y.toNat_lt (by decide : 0 < base)
  rw [Nat.mod_eq_of_lt fit,Nat.mul_comm y.toNat,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt x.toNat_lt,
    Nat.add_comm]

-- Positions 2i and 2i+1 contribute the low and high half of cell i.
-- Unwritten cells and the high half of the last odd limb start at zero.
def pack : Nat → Magnitude → Word
  | 0,_ => []
  | n+1,[] => 0 :: pack n []
  | n+1,[x] => pair x 0 :: pack n []
  | n+1,x::y::xs => pair x y :: pack n xs

theorem pack_length (n xs) : (pack n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    match xs with
    | [] | [_] | _::_::_ => simp [pack,ih]

theorem pack_value {n xs} (fit : List.length xs ≤ 2*n) :
    value (pack n xs) = number xs := by
  induction n generalizing xs with
  | zero =>
    obtain rfl : xs = [] := by simpa using fit
    rfl
  | succ n ih =>
    unfold value number Digits.magnitude at ih ⊢
    match xs with
    | [] => simp [pack,Limbs.value,ih (xs:=[]) (by simp)]
    | [x] => simp [pack,pair_value,Limbs.value,ih (xs:=[]) (by simp)]
    | x::y::xs =>
      have small : xs.length ≤ 2*n := by simp at fit; omega
      simp only [pack,List.map_cons,Limbs.value,pair_value,ih small]
      rw [Nat.mul_add,← Nat.mul_assoc,show base * base = radix by decide,Nat.add_assoc]

def escaped (w : Word) := w.tail.all (· == cap)

private theorem bound (w : Word) : value w < radix^w.length := by
  change Limbs.value radix (w.map UInt64.toNat) < radix^w.length
  rw [← List.length_map (f:=UInt64.toNat) (as:=w)]
  apply Limbs.fits
  intro x mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact a.toNat_lt

private theorem all_max (w : Word) :
    w.all (· == cap) = true ↔ value w + 1 = radix^w.length := by
  induction w with
  | nil => simp [value,Digits.magnitude,Limbs.value]
  | cons x w ih =>
    have v : value (x::w) = x.toNat + radix * value w := rfl
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq,ih,v,List.length_cons,Nat.pow_succ]
    rw [← UInt64.toNat_inj]
    have small := x.toNat_lt
    have fits := bound w
    change x.toNat = 18446744073709551615 ∧ _ ↔ _
    unfold radix at *
    omega

theorem reserved {w : Word} (size : w.length = 4) :
    escaped w = true ↔ 2^256 - 2^64 ≤ value w := by
  cases w with
  | nil => contradiction
  | cons x w =>
    have len : w.length = 3 := Nat.succ.inj size
    have v : value (x::w) = x.toNat + radix * value w := rfl
    rw [escaped,List.tail_cons,all_max,len,v]
    have fits := bound w
    rw [len] at fits
    have small := x.toNat_lt
    unfold radix at *
    omega

def inline (xs : Magnitude) : Option Word :=
  if xs.length > 8 then none else
    let w := pack 4 xs
    if escaped w then none else some w

theorem inline_iff (xs w) :
    inline xs = some w ↔ xs.length ≤ 8 ∧ number xs < 2^256 - 2^64 ∧ w = pack 4 xs := by
  unfold inline
  split
  · simp; omega
  next fit =>
    have exact : value (pack 4 xs) = number xs := pack_value (by omega)
    simp [reserved (pack_length 4 xs),exact,show xs.length ≤ 8 by omega,eq_comm]

-- Parsing a u64 and extracting a host index are distinct operations.
def single (x : UInt64) : Word := [x,0,0,0]

def singleValue : Word → Option UInt64
  | [x,y,z,t] => if y = 0 ∧ z = 0 ∧ t = 0 then some x else none
  | _ => none

def indexValue (width : Nat) (w : Word) : Option Nat := do
  let x ← singleValue w
  if x.toNat < 2^width then some x.toNat else none

theorem single_exact (x : UInt64) :
    value (single x) = x.toNat ∧ singleValue (single x) = some x := by
  simp [single,singleValue,value,Digits.magnitude,Limbs.value]

private theorem four {w : Word} (size : w.length = 4) :
    ∃ a b c d, w = [a,b,c,d] := by
  match w with
  | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at size

theorem index_iff {w : Word} (size : w.length = 4) {width : Nat} (fits : width ≤ 64) (n) :
    indexValue width w = some n ↔ value w = n ∧ n < 2^width := by
  obtain ⟨x,y,z,t,rfl⟩ := four size
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) fits
  have form : value [x,y,z,t] = x.toNat + radix * (y.toNat + radix * (z.toNat + radix * t.toNat)) := by
    simp [value,Digits.magnitude,Limbs.value,radix]
  rw [form]
  rw [indexValue,singleValue]
  split
  · next zero =>
    obtain ⟨rfl,rfl,rfl⟩ := zero
    by_cases bound : x.toNat < 2^width <;> simp [bound] <;> omega
  · next miss =>
    have nz : y.toNat ≠ 0 ∨ z.toNat ≠ 0 ∨ t.toNat ≠ 0 := by
      simp [← UInt64.toNat_inj] at miss
      omega
    simp
    unfold radix
    omega

structure Entry where
  negative : Bool
  limbs : Magnitude
  deriving DecidableEq

abbrev Pool := Array Entry

def index (i : Nat) : Word := [i.toUInt64,cap,cap,cap]

def field (natural negative : Bool) (d : Digits) : Cell :=
  ⟨if natural then .nat else if negative then .negative else .nonnegative,d⟩

def read (p : Pool) (w : Word) (natural : Bool) : Option Cell := do
  if escaped w then
    let entry ← p[(w.head?.getD 0).toNat]?
    return field natural entry.negative (.pooled entry.limbs)
  return field natural false (.inline w)

def Preserves (p q : Pool) := ∀ (i : Nat) (e : Entry), p[i]? = some e → q[i]? = some e

theorem retained {p q : Pool} (kept : Preserves p q)
    {w natural x} (seen : read p w natural = some x) :
    read q w natural = some x := by
  unfold read at seen ⊢
  by_cases h : escaped w
  · rw [if_pos h] at seen ⊢
    obtain ⟨e,hit,result⟩ := Option.bind_eq_some_iff.mp seen
    rw [kept _ _ hit]
    exact result
  · rw [if_neg h] at seen ⊢
    exact seen

-- The hash table supplies a chain of candidate indices. Readback
-- needs only the full comparison at each candidate, independently
-- of the hash, the order of links, and the number of collisions.
def intern (p : Pool) (bucket : List Nat) (e : Entry) : Word × Pool :=
  match bucket.find? (fun i => decide (p[i]? = some e)) with
  | some i => (index i,p)
  | none => (index p.size,p.push e)

theorem intern_ok {p : Pool} (room : p.size < radix) (bucket e) :
    let (w,q) := intern p bucket e
    Preserves p q ∧ ∃ i, w = index i ∧ i < radix ∧ q[i]? = some e := by
  unfold intern
  cases hit : bucket.find? (fun i => decide (p[i]? = some e)) with
  | some i =>
    have eq : p[i]? = some e := by simpa using List.find?_some hit
    obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp eq
    exact ⟨fun _ _ ok => ok,i,rfl,Nat.lt_trans bound room,eq⟩
  | none =>
    refine ⟨?_,p.size,rfl,room,by simp⟩
    intro i x h
    obtain ⟨hi,_⟩ := Array.getElem?_eq_some_iff.mp h
    simpa [Array.getElem?_push,hi,Nat.ne_of_lt hi] using h

theorem index_read {p : Pool} {i : Nat} {e} (fits : i < radix) (hit : p[i]? = some e) (natural) :
    read p (index i) natural = some (field natural e.negative (.pooled e.limbs)) := by
  have cast : i.toUInt64.toNat = i := by
    rw [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits]
  simp [read,index,escaped,cast,hit]

def signed (p : Pool) (bucket : List Nat) (xs : Magnitude) (negative : Bool) : Word × Pool :=
  if xs.isEmpty then (single 0,p)
  else if negative then intern p bucket ⟨true,xs⟩
  else match inline xs with
    | some w => (w,p)
    | none => intern p bucket ⟨false,xs⟩

private theorem scale {xs : Magnitude} (trim : (Digits.pooled xs).Valid) (n : Nat) :
    number xs < base^n ↔ xs.length ≤ n := by
  have valid : Limbs.Valid base (xs.map UInt32.toNat) := by
    intro x mem
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
    exact y.toNat_lt
  constructor
  · intro small
    apply Nat.le_of_not_gt
    intro long
    exact Nat.not_lt_of_ge (LimbOrder.lower (by decide : 0 < base) trim
      (by simpa using long : n < (xs.map UInt32.toNat).length)) small
  · intro short
    exact Nat.lt_of_lt_of_le (Limbs.fits base valid)
      (Nat.pow_le_pow_right (by decide) (by simpa using short))

theorem inline_some {xs : Magnitude} (trim : (Digits.pooled xs).Valid) :
    (inline xs).isSome = true ↔ number xs < 2^256 - 2^64 := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨w,hit⟩
    exact ((inline_iff ..).mp hit).2.1
  · intro small
    have width : number xs < base^8 := by unfold base; omega
    exact ⟨_,(inline_iff ..).mpr ⟨(scale trim 8).mp width,small,rfl⟩⟩

def integer (xs : Magnitude) (negative : Bool) : Int :=
  if negative then -(number xs : Int) else number xs

def Stored (p : Pool) (result : Word × Pool) (xs : Magnitude) (negative : Bool) :=
  let (w,q) := result
  Preserves p q ∧ w.length = 4 ∧
    (∀ natural : Bool, (natural = true → 0 ≤ integer xs negative) →
      ∃ x, read q w natural = some x ∧ x.Valid ∧
        x.isInt = !natural ∧ x.value = integer xs negative) ∧
    ∀ width, width ≤ 64 → ∀ n,
      indexValue width w = some n ↔ integer xs negative = n ∧ n < 2^width

private theorem immediate (p : Pool) {w xs} (ok : inline xs = some w) :
    Stored p (w,p) xs false := by
  obtain ⟨short,small,rfl⟩ := (inline_iff ..).mp ok
  have size := pack_length 4 xs
  have same := pack_value (n:=4) short
  have esc : escaped (pack 4 xs) = false := by
    rw [Bool.eq_false_iff,Ne,reserved size,same]
    omega
  refine ⟨fun _ _ h => h,size,?_,?_⟩
  · intro natural _
    refine ⟨field natural false (.inline (pack 4 xs)),by simp [read,esc],?_⟩
    unfold value at same
    cases natural <;>
      simp [field,Cell.Valid,Digits.Valid,Cell.isInt,Cell.value,integer,same]
  · intro width fits n
    rw [index_iff size fits,same]
    simp [integer]
    omega

private theorem allocated {p : Pool} (room : p.size < radix)
    {xs : Magnitude} (trim : (Digits.pooled xs).Valid) (positive : 0 < number xs)
    {neg : Bool} (large : neg = true ∨ 2^256 - 2^64 ≤ number xs) (bucket) :
    Stored p (intern p bucket ⟨neg,xs⟩) xs neg := by
  have got := intern_ok room bucket ⟨neg,xs⟩
  generalize result : intern p bucket ⟨neg,xs⟩ = answer at *
  obtain ⟨w,q⟩ := answer
  obtain ⟨kept,i,rfl,fit,hit⟩ := got
  refine ⟨kept,rfl,?_,?_⟩
  · intro natural legal
    refine ⟨_,index_read fit hit natural,?_⟩
    unfold number at positive
    cases natural <;> cases neg <;>
      simp [field,Cell.Valid,Cell.isInt,Cell.value,integer,number,trim,positive] at legal ⊢
    omega
  · intro width fits n
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) fits
    have none : indexValue width (index i) = none := by rfl
    rw [none]
    cases neg <;> simp [integer] at large ⊢ <;> omega

theorem signed_ok {p : Pool} (room : p.size < radix) {xs : Magnitude}
    (trim : (Digits.pooled xs).Valid) (negative bucket) :
    Stored p (signed p bucket xs negative) xs negative := by
  by_cases empty : xs = []
  · subst xs
    have zero : inline [] = some (single 0) := by decide
    have eq : integer [] negative = integer [] false := by
      cases negative <;> simp [integer,number,Digits.magnitude,Limbs.value]
    simpa [signed,Stored,eq] using immediate p zero
  have pos : 0 < number xs := by
    have size := scale trim 0
    simp [empty] at size
    omega
  rw [signed,if_neg (by simpa)]
  cases negative with
  | true => exact allocated room trim pos (.inl rfl) bucket
  | false =>
    simp only [Bool.false_eq_true,if_false]
    cases result : inline xs with
    | some w => exact immediate p result
    | none =>
      have wide := inline_some trim
      rw [result] at wide
      exact allocated room trim pos (.inr (by simp at wide; exact wide)) bucket

-- Addresses are local. Re-intern from the source pool even when
-- the target already has a different entry at that exact index.
def importWord (dst src : Pool) (w : Word) (bucket : List Nat) : Option (Word × Pool) := do
  if escaped w then
    let e ← src[(w.head?.getD 0).toNat]?
    return signed dst bucket e.limbs e.negative
  return (w,dst)

private theorem as_field {p w x} (source : read p w false = some x)
    (valid : x.Valid) {natural : Bool} (legal : natural = true → 0 ≤ x.value) :
    ∃ y, read p w natural = some y ∧ y.Valid ∧ y.isInt = !natural ∧ y.value = x.value := by
  have retag (neg : Bool) (d : Digits) (ok : (field false neg d).Valid)
      (allowed : natural = true → 0 ≤ (field false neg d).value) :
      let y := field natural neg d
      y.Valid ∧ y.isInt = !natural ∧ y.value = (field false neg d).value := by
    cases natural <;> cases neg <;>
      simp [field,Cell.Valid,Cell.isInt,Cell.value] at ok allowed ⊢ <;> grind
  by_cases h : escaped w
  · cases slot : p[(w.head?.getD 0).toNat]? with
    | none => simp [read,h,slot] at source
    | some e =>
      simp [read,h,slot] at source
      subst x
      exact ⟨_,by simp [read,h,slot],retag e.negative (.pooled e.limbs) valid legal⟩
  · simp [read,h] at source
    subst x
    exact ⟨_,by simp [read,h],retag false (.inline w) valid legal⟩

private theorem imported {dst src : Pool} {w : Word} {x} (size : w.length = 4)
    (source : read src w false = some x) (valid : x.Valid) (room : dst.size < radix) (bucket) :
    ∃ w' q y, importWord dst src w bucket = some (w',q) ∧ Preserves dst q ∧ w'.length = 4 ∧
      read q w' false = some y ∧ y.Valid ∧ y.value = x.value := by
  by_cases h : escaped w
  · cases slot : src[(w.head?.getD 0).toNat]? with
    | none => simp [read,h,slot] at source
    | some e =>
      simp [read,h,slot] at source
      subst x
      have ok := signed_ok room (xs:=e.limbs) valid.1 e.negative bucket
      cases shape : signed dst bucket e.limbs e.negative with
      | mk w' q =>
        rw [shape] at ok
        obtain ⟨keep,width,restore,_⟩ := ok
        obtain ⟨y,seen,good,_,valueEq⟩ := restore false (by simp)
        refine ⟨w',q,y,by simp [importWord,h,slot,shape],keep,width,seen,good,?_⟩
        rw [valueEq]
        cases e.negative <;> rfl
  · refine ⟨w,dst,x,by simp [importWord,h],fun _ _ hx => hx,size,?_,valid,rfl⟩
    simpa [read,h] using source

theorem import_ok {dst src : Pool} {w : Word} {x} (size : w.length = 4)
    (source : read src w false = some x) (valid : x.Valid) (room : dst.size < radix) (bucket) :
    ∃ w' q, importWord dst src w bucket = some (w',q) ∧ Preserves dst q ∧ w'.length = 4 ∧
      ∀ natural : Bool, (natural = true → 0 ≤ x.value) →
      ∃ before after, read src w natural = some before ∧ read q w' natural = some after ∧
        before.value = after.value ∧ encode [before] = encode [after] := by
  obtain ⟨w',q,y,moved,keep,width,seen,good,equal⟩ := imported size source valid room bucket
  refine ⟨w',q,moved,keep,width,fun natural legal => ?_⟩
  obtain ⟨a,ra,va,ta,ea⟩ := as_field source valid legal
  obtain ⟨b,rb,vb,tb,eb⟩ := as_field seen good (by rw [equal]; exact legal)
  have eq := ea.trans (eb.trans equal).symm
  refine ⟨a,b,ra,rb,eq,?_⟩
  rw [injective (by simpa [Valid] using va) (by simpa [Valid] using vb)]
  simp [ta,tb,eq]

-- The first reserved pattern also exercises a mixed-sign bucket.
-- The existing positive value must be found past the negative one.
#guard Id.run do
  let ones : UInt32 := 0xffffffff
  let last := [ones,ones,ones-1] ++ List.replicate 5 ones
  let start := [0,0] ++ List.replicate 6 ones
  let some inlineLast := inline last | return false
  let (x,p) := signed #[] [] start false
  let (y,q) := signed p [0] start true
  let (z,r) := signed q [1,0] start false
  let some a := read r x false | return false
  let some b := read r y false | return false
  -- Both pools have valid but different entries at offset zero.
  let (u,dst) := signed #[] [] [7] true
  let some (moved,t) := importWord dst r x [0] | return false
  let some old := read t u false | return false
  let some copy := read t moved false | return false
  let low := single (2^32)
  return value inlineLast + 1 == number start && (inline start).isNone &&
    escaped x && a.value == 2^256 - 2^64 && b.value == -a.value &&
    u == x && moved != x && old.value == -7 && copy.value == a.value &&
    x == z && r.size == 2 && (signed r [] [] true).1 == single 0 &&
    (indexValue 32 low).isNone && indexValue 64 low == some (2^32)

#print axioms pack_length
#print axioms pack_value
#print axioms reserved
#print axioms inline_iff
#print axioms single_exact
#print axioms index_iff
#print axioms retained
#print axioms intern_ok
#print axioms index_read
#print axioms inline_some
#print axioms signed_ok
#print axioms import_ok
end No.WordPool

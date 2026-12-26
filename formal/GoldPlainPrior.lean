import GoldTransform
import FriVector
import GoldPlainEarly
import GoldPlainFrame
import FastExtend

/- Shared plain commitment. Expand one checked record, extend its
   eight bit columns in natural order, then derive the member pins
   from the same tree and each public nonce. -/
namespace No.GoldPlainPrior
open Encoding
open GoldPlain (Data Source)
open Goldilocks (F encoding)
open EarlyGeometry (depth h outer shift)
open GoldPlainEarly (width)
open MerklePrefix (Pin)
open NativeProjection (Selection)
open NativeFri (Suite)

structure Prior where
  words : List Nat
  bytes : Bytes
  columns : Array (Array F)
  first : Pin

def row (columns : Array (Array F)) (i : Nat) : GoldTables.First :=
  fun j => (columns[j.val]?.getD #[])[i]?.getD 0

def Prior.bits (z : Prior) := row z.columns

variable {P : Record.Plan}

structure Valid (hash : Suite) (d : Data P) (z : Prior) : Prop where
  words : z.words = d.x.record.words
  bytes : z.bytes = d.bytes
  bits : ∀ i, i < 2^(depth (width P)+2) →
    z.bits i = fun j => d.first j (ProtectedBatch.goldPoint (width P) i)
  first : z.first = GoldPlainEarly.first hash d

def source (text : String) : Option ((p : Record.Plan) × Source p) :=
  match parsed : TextRecord.decodePlan text with
  | none => none
  | some p =>
    if ok : Compare.supported p = true ∧ GoldRequest.active p ≤ 16384 ∧
        GoldRequest.payload p < 2^18 then
      some ⟨p, text,parsed,ok.1,ok.2.1,ok.2.2⟩
    else none

private def column (bytes : Array UInt8) (pad : Nat → Fin 8 → F) (j : Fin 8) (i : Nat) :=
  if i < bytes.size then
    encoding.cast (PayloadBits.digit (bytes[i]?.getD 0).toNat j.val)
  else pad i j

def extendWith (w : Nat) (bytes : Bytes) (pad : Nat → Fin 8 → F) : Array (Array F) :=
  let data := bytes.toArray
  Array.ofFn fun j : Fin 8 =>
    GoldTransform.table (depth w) (h encoding w) (outer encoding w) (shift encoding) (column data pad j)

def extend (w : Nat) (bytes : Bytes) : Array (Array F) :=
  extendWith w bytes (fun _ _ => 0)

def prepare (hash : Suite) (_src : Source P) (xs : List Nat) : Option Prior := do
  let full ← Compare.expand P xs
  let words ← Record.prepare (Compare.compile P) full
  let bytes := GoldOpening.pack P words []
  let cols := extend (width P) bytes
  return ⟨words,bytes,cols,GoldPlainMix.first hash (width P) (row cols)⟩

def select (hash : Suite) (src : Source P) (z : Prior) (nonce : Pin) :
    Option (Bytes × Selection) :=
  let pin := GoldPlain.start hash src z.first nonce
  (NativeProjection.select hash pin).map fun s => (pin,s)

theorem source_ok (src : Source P) : source src.text = some ⟨P,src⟩ := by
  unfold source
  split
  · rename_i bad; rw [src.parsed] at bad; contradiction
  · rename_i p parsed
    obtain rfl := Option.some.inj (parsed.symm.trans src.parsed)
    rw [dif_pos ⟨src.supported,src.lim,src.small⟩]

theorem source_text {text : String} {src : Source P}
    (ok : source text = some ⟨P,src⟩) : src.text = text := by
  unfold source at ok
  split at ok
  · contradiction
  · split at ok
    · cases ok; rfl
    · contradiction

variable {hash : Suite} {d : Data P} {z : Prior}

theorem select_eq (src : Source P) (v : Valid hash d z) (nonce : Pin) :
    select hash src z nonce =
      let key := GoldPlain.start hash src (GoldPlainEarly.first hash d) nonce
      (NativeProjection.select hash key).map fun s => (key,s) := by
  simp [select,v.first]

theorem root_eq {A : Type} (k : Nat) (hs : Merkle.Batch.Digests A Bytes)
    {a b : Nat → A} (same : ∀ i, i < 2^k → a i = b i) :
    HonestFri.root hs a k = HonestFri.root hs b k := by
  apply congrArg (Merkle.root hs)
  exact GoldLateHonest.segment_eq (fun i _ hi => same i (by simpa using hi))

theorem pin_eq {A : Type} (hash : Suite) (w : Nat) (code : GoldMerkle.Code A)
    {a b : Nat → A} (same : ∀ i, i < 2^(depth w+2) → a i = b i) :
    GoldPlainMix.pin hash w code a = GoldPlainMix.pin hash w code b := by
  apply Subtype.ext
  exact root_eq (depth w+2) (GoldPlainMix.digests hash w code) (a:=a) (b:=b) same

theorem opened_eq {A : Type} (k : Nat) (hs : Merkle.Batch.Digests A Bytes)
    {a b : Nat → A} (same : ∀ i, i < 2^k → a i = b i)
    {ids} (bounded : Merkle.Batch.InRange k ids) :
    HonestFri.opened hs a k ids = HonestFri.opened hs b k ids :=
  FriVector.opened_in_range k hs same bounded

theorem checked {src : Source P} {xs : List Nat} (hit : prepare hash src xs = some z) :
    Record.check P xs = true := by
  obtain ⟨full,expanded,_⟩ := Option.bind_eq_some_iff.mp hit
  exact (Compare.expand_iff.mp expanded).choose_spec.2.2.1

private theorem column_eq (b : Bytes) (pad : Nat → Fin 8 → F) (j : Fin 8) :
    column b.toArray pad j = fun i => if i < b.length then
        encoding.cast (PayloadBits.bits b (8*i+j)) else pad i j := by
  funext i
  have lt := j.isLt
  simp [column,PayloadBits.bits,show (8*i+j.val)/8 = i by omega,
    show (8*i+j.val)%8 = j.val by omega]

theorem lookupWith {w : Nat} (fit : depth w ≤ 30) (b : Bytes) (pad : Nat → Fin 8 → F)
    (i : Nat) (hi : i < 2^(depth w+2)) :
    row (extendWith w b pad) i =
      fun j => EarlyMasked.first encoding (depth w) (h encoding w) b pad j
        (ProtectedBatch.goldPoint w i) := by
  funext j
  simp only [row,extendWith,Array.getElem?_ofFn,dif_pos j.isLt,Option.getD_some]
  rw [GoldTransform.table_eq,FastExtend.lookup _ _ _ _ _ hi,FFT.extended _ _ _ _ (EarlyGeometry.outer_ok _ _ fit) hi,
    column_eq]
  rfl

theorem lookup (d : Data P) (i : Nat) (hi : i < 2^(depth (width P)+2)) :
    row (extend (width P) d.bytes) i =
      fun j => d.first j (ProtectedBatch.goldPoint (width P) i) := by
  have fit : depth (width P) ≤ 30 := (EarlyGeometry.fits _).mpr
    (by have := d.small; unfold width EarlyMasked.width; omega)
  simp only [extend,lookupWith fit _ _ i hi,GoldPlain.Data.first,GoldSample.inputs,
    GoldSample.Mode.width,d.length]
  rfl

theorem prepare_eq (hash : Suite) (src : Source P) {xs : List Nat}
    (expanded : Compare.expand P xs = some d.x.record.inputs)
    (packed : d.bytes = GoldOpening.pack P d.x.record.words []) :
    ∃ z, prepare hash src xs = some z ∧ Valid hash d z := by
  have ready : Record.prepare (Compare.compile P) d.x.record.inputs = some d.x.record.words :=
    d.x.record.ready
  let cols := extend (width P) d.bytes
  let first := GoldPlainMix.first hash (width P) (row cols)
  refine ⟨⟨d.x.record.words,d.bytes,cols,first⟩,?_,rfl,rfl,lookup d,?_⟩
  · simp [prepare,expanded,ready,← packed,cols,first]
  · exact pin_eq hash (width P) GoldMerkle.early (a:=row cols)
      (b:=fun i j => d.first j (ProtectedBatch.goldPoint (width P) i)) (lookup d)

theorem prepare_ok (hash : Suite) (src : Source P) (xs : List Nat)
    (ok : Record.check P xs = true) :
    ∃ d : Data P, ∃ z, Compare.expand P xs = some d.x.record.inputs ∧
      d.bytes = GoldOpening.pack P d.x.record.words [] ∧
      prepare hash src xs = some z ∧ Valid hash d z := by
  obtain ⟨d,expanded,packed⟩ := GoldPlain.prepare src xs ok
  obtain ⟨z,hit,v⟩ := prepare_eq (d:=d) hash src expanded packed
  exact ⟨d,z,expanded,packed,hit,v⟩

theorem first {src : Source P} {nonce : Pin} {pin : Bytes} {sel : Selection}
    (ok : select hash src z nonce = some (pin,sel)) :
    pin = GoldPlain.start hash src z.first nonce ∧ NativeProjection.First hash pin sel := by
  obtain ⟨s,hit,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact ⟨rfl,NativeProjection.first hit⟩

#print axioms source_ok
#print axioms source_text
#print axioms select_eq
#print axioms checked
#print axioms prepare_eq
#print axioms prepare_ok
#print axioms first
end No.GoldPlainPrior

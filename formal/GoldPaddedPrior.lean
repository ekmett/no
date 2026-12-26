import GoldPlainPrior
import GoldPaddedInput

/- The public statement fixes the retained widths and the eight early
   columns. Their free cells are filled in row-major order before a
   native field or an outside point is selected. -/
namespace No.GoldPaddedPrior
open Encoding (Bytes little)
open Goldilocks (F encoding)
open OrdinaryPrivacy (RecordInput)
open ProtectedSelection (PriorDraw)
open ProtectedPrefix (gold)
open EarlyGeometry (depth)
open LateMask (Coin)

def prepare (P : Record.Plan) (xs : List Nat) : Option (List Nat) :=
  (Compare.expand P xs).bind (Record.prepare (Compare.compile P))

def payload (P : Record.Plan) (words : List Nat) (keys : List Coin) :=
  GoldOpening.pack P words (keys.flatMap fun k => little 64 k.val)

def width (P : Record.Plan) := EarlyMasked.width (GoldRequest.scalarBytes P) 2048

@[macro_inline] def bits (P : Record.Plan) (bytes : Bytes) (pads : List F) : Nat → GoldTables.First :=
  let a := pads.toArray
  let n := bytes.length
  let cols := GoldPlainPrior.extendWith (width P) bytes
    (fun i j => a[8*(i-n)+j.val]?.getD 0)
  GoldPlainPrior.row cols

variable {P : Record.Plan} {source : String} {xs words : List Nat}
  {keys : List Coin} {pads : List F}

theorem checked (parsed : TextRecord.decodePlan source = some P)
    (hit : prepare P xs = some words) :
    ∃ w : RecordInput P, w.r.words = words ∧ Compare.expand P xs = some w.r.inputs := by
  obtain ⟨full,expanded,ready⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,original,pos,pass,eq⟩ := Compare.expand_iff.mp expanded
  have valid : Record.check (Compare.compile P) full = true := by
    rw [eq]
    exact (Compare.compile_iff original pos _).mpr ⟨pass,rfl⟩
  let r := Rows.Witness.ofRead (CompareWidths.roundtrip (RetainedRecord.valid parsed) ready valid)
  exact ⟨⟨r,valid⟩,rfl,expanded⟩

theorem ready (parsed : TextRecord.decodePlan source = some P) (pass : Record.check P xs = true) :
    ∃ words, prepare P xs = some words := by
  obtain ⟨full,ws,_,expanded,prepared,_⟩ :=
    GoldOpening.honest (h:=0) (reserve:=[]) (RetainedRecord.valid parsed) pass [] rfl
  exact ⟨ws,Option.bind_eq_some_iff.mpr ⟨full,expanded,prepared⟩⟩

theorem payload_eq (w : RecordInput P) (keys : List Coin) :
    payload P w.r.words keys = GoldView.body w.r keys := rfl

theorem payload_length (P : Record.Plan) (words : List Nat) (len : keys.length = 3) :
    (payload P words keys).length = GoldRequest.scalarBytes P := by
  simp only [payload,GoldOpening.pack,List.length_append,RetainedRecord.encode_size,
    List.length_flatMap,Encoding.little_length,List.map_const',List.sum_replicate_nat,len]
  rfl

theorem depth_eq (P : Record.Plan) : depth (width P) = gold P := by
  unfold depth width gold GoldProtocol.depth EarlyMasked.width
  rw [Nat.max_eq_left (by omega)]
  rfl

theorem bits_eq (lim : ProtectedSetup.Limits P) (w : RecordInput P)
    (len : keys.length = 3) (size : pads.length = ProtectedBytes.firstCount P)
    (draw : PriorDraw P 2048)
    (same : ∀ j i, draw (.bit j) i =
      pads[8*(i.val.val-ProtectedTape.body P)+j.val]?.getD 0)
    (i : Nat) (live : i < 2^(gold P+2)) :
    bits P (payload P w.r.words keys) pads i =
      fun j => EarlyMasked.first encoding (depth (width P)) (EarlyGeometry.h encoding (width P))
        (GoldView.body w.r keys)
        (fun k j => EarlyView.pad (GoldSample.bytes P 1) 2048 draw k (.bit j)) j
        (ProtectedBatch.goldPoint (width P) i) := by
  have fit : depth (width P) ≤ 30 := by
    rw [depth_eq]
    exact Nat.le_trans (GoldEnvelope.depth_bounds lim).2 (by decide)
  rw [← depth_eq] at live
  rw [bits,GoldPlainPrior.lookupWith fit _ _ i live]
  funext j
  unfold EarlyMasked.first
  apply congrArg (fun v => FFT.polynomial (depth (width P)) (EarlyGeometry.h encoding (width P))
    v (ProtectedBatch.goldPoint (width P) i))
  funext k
  dsimp only
  rw [← payload_eq,payload_length P w.r.words len,List.getElem?_toArray]
  split
  · rfl
  next outside =>
    unfold EarlyView.pad
    simp only [EarlyMasked.count]
    split
    · rw [dif_pos (show GoldSample.bytes P 1 ≤ k from Nat.le_of_not_lt outside)]
      rw [same]
      rfl
    next after =>
      change ¬ k < 2^depth (width P) at after
      rw [depth_eq] at after
      have bound : pads.length ≤ 8*(k-GoldRequest.scalarBytes P)+j.val := by
        rw [size,ProtectedBytes.firstCount,ProtectedBytes.earlyRows]
        change 8*(2^gold P-GoldRequest.scalarBytes P) ≤ _
        omega
      rw [List.getElem?_eq_none bound]
      rfl

open ProtectedSetup (Limits Chosen script)
open NativeProjection (Selection)
open LinkedComplete (Field)
open ProtectedPrefix (Prefix)

variable {sel : Selection} {u : Field sel} (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
    (w : RecordInput P)

include p in
theorem bits_read (len : keys.length = 3) (size : pads.length = ProtectedBytes.firstCount P)
    (tail : List F) (i : Nat) (live : i < 2^(gold P+2)) :
    bits P (payload P w.r.words keys) pads i =
      fun j => EarlyMasked.first encoding (depth (width P)) (EarlyGeometry.h encoding (width P))
        (GoldView.body w.r keys) (fun k j => EarlyView.pad (GoldSample.bytes P 1) 2048
          (ProtectedTape.read (script lim ok) (pads ++ tail)).1 k (.bit j)) j
        (ProtectedBatch.goldPoint (width P) i) := by
  apply bits_eq lim w len size _ _ i live
  exact ProtectedBytes.prior_read (ProtectedPrivacy.run p lim ok) pads tail size

private theorem bit_value (b : Bytes) (s : GoldMix.Spec) (len : b.length = s.bytes)
    (draw : EarlyView.Coins F GoldRate.Axis s.bytes 2048) (x : F) (j : Fin 8) :
    let k := EarlyMasked.width s.bytes 2048
    EarlyMasked.first encoding (depth k) (EarlyGeometry.h encoding k) b
      (fun i j => EarlyView.pad s.bytes 2048 draw i (.bit j)) j x =
      EarlyView.read encoding s.bytes 2048 (GoldPlainCarry.rows b s) draw x (.bit j) := by
  intro k
  simp only [EarlyView.read,EarlyRows.interpolate,EarlyMasked.first,EarlyMasked.fill,EarlyMasked.count,
    GoldPlainCarry.rows,EarlyRows.table,GoldPlainCarry.input,len]
  apply congrArg (fun v => FFT.polynomial (depth k) (EarlyGeometry.h encoding k) v x)
  funext i
  split <;> simp [*]

theorem bits_row (len : keys.length = 3) (size : pads.length = ProtectedBytes.firstCount P)
    (native : List (Field sel)) (tail : List F) (valid : RetainedRecord.Valid P)
    (i : Nat) (live : i < 2^(gold P+2)) :
    GoldMerkle.early.emit (bits P (payload P w.r.words keys) pads i) =
      GoldPadded.committed p lim ok w keys native (pads ++ tail) valid (SaltedMerkle.Tree.bits.tag,i) := by
  rw [bits_read p lim ok w len size tail i live]
  let a := script lim ok
  let s := (a.plan (a.reply w.r keys)).s
  let draw := (ProtectedTape.read a (pads ++ tail)).1
  let x := ProtectedBatch.goldPoint (width P) i
  have length : (GoldView.body w.r keys).length = s.bytes := payload_length P w.r.words len
  apply congrArg GoldMerkle.early.emit
  funext j
  exact bit_value _ s length draw x j

#print axioms checked
#print axioms ready
#print axioms bits_eq
#print axioms bits_read
#print axioms bits_row
end No.GoldPaddedPrior

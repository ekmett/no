import GoldPaddedStart
import GoldPaddedVector
import GoldPaddedMix
import GoldPaddedHelpers

/- One deterministic computation on a finite byte tape, including its
   unused suffix. All three rejection scans share the same cursor.
   The five typed payloads feed both commitments and opening batches. -/
namespace No.GoldPaddedWriter
open Encoding
open ProtectedPrefix (Prefix field outside)
open SingleRelease (Source)
open NativeProjection (Selection)
open GoldPaddedTape (Prior)
open LinkedComplete (Field)
open SaltedMerkle (Tree)
open SaltedBatch (Word Salts)
open SaltedBatch.Schedule (Roots)
open GoldPaddedTrees (root packetsAt)

structure Native (sel : Selection) where
  table : GoldPaddedTrace.Trace sel
  trace : Word
  aux : Word

structure Early where
  helpers : Nat → GoldTables.Last
  mask : Nat → GoldCubic.E
  last : Word
  blind : Word

variable {P : Record.Plan} {sel : Selection}

def rows (z : First) (n : Native sel) (e : Early) : SaltedBatch.Rows := fun (tag,i) =>
  match tag.stage,tag.purpose with
  | 0,0 => GoldMerkle.early.emit (z.bits i)
  | 1,0 => GoldRotatedLate.rowBytes (n.table.trace i)
  | 1,1 => GoldRotatedLate.auxBytes (n.table.aux i)
  | 2,0 => GoldMerkle.late.emit (e.helpers i)
  | 2,1 => GoldMerkle.cubic.emit (e.mask i)
  | _,_ => []

def roots (z : First) (n : Native sel) (e : Early) : Roots :=
  [z.root,n.trace,n.aux,e.last,e.blind]

def native (p : Prefix) (P : Record.Plan) (t : Prior) (words : List Nat)
    (sel : Selection) (cs : List (Field sel)) : Native sel :=
  let a := GoldPaddedTrace.build P words sel t.keys cs
  ⟨a,root p P sel t.salts .trace (GoldRotatedLate.rowBytes ∘ a.trace),
    root p P sel t.salts .aux (GoldRotatedLate.auxBytes ∘ a.aux)⟩

def early (p : Prefix) (P : Record.Plan) (sel : Selection) (t : Prior) (z : First)
    (spec : GoldMix.Spec) (tail : List Goldilocks.F) : Early :=
  let pads := t.bits ++ tail
  let h := GoldPaddedHelpers.make z.body spec pads
  let m := GoldPaddedHelpers.mask P pads
  ⟨h,m,root p P sel t.salts .helper (GoldMerkle.late.emit ∘ h),
    root p P sel t.salts .mask (GoldMerkle.cubic.emit ∘ m)⟩

def fold (p : Prefix) (P : Record.Plan) (z : First) (n : Native sel)
    (u : Field sel) (claim : AdaptiveScaled.Head (Field sel)) :=
  let ws := ProtectedWeights.weights p P sel u [z.root,n.trace,n.aux] claim
  let v := GoldPaddedMix.vectorAt P sel u n.table claim ws.val
  GoldPaddedVector.start p P sel u z.root n.trace n.aux claim v

def send (p : Prefix) (P : Record.Plan) (t : Prior) (z : First) (n : Native sel)
    (e : Early) (spec : GoldMix.Spec) (st : GoldPaddedVector.Start P sel) : Option Bytes :=
  let rs := roots z n e
  let ready := GoldPaddedVector.resume p P sel rs st
  let ws := ready.goldWeights.getD []
  let v := GoldPaddedHelpers.mixed spec ws z.bits e.helpers e.mask
  let pass := GoldPaddedVector.finish p P sel rs ready v
  let ids := pass.ids P sel
  let batches := packetsAt p P sel t.salts (rows z n e) rs ids.1 ids.2
  pass.emit p P sel rs batches

def finish (p : Prefix) (P : Record.Plan) (words : List Nat) (t : Prior) (z : First)
    (sel : Selection) (tape : Bytes) : Option (Bytes × Bytes) := do
  let (cs,next) ← GoldPaddedTape.native P sel tape
  let n := native p P t words sel cs
  let u ← outside p P sel z.root n.trace n.aux
  let claim := n.table.claim u
  let st := fold p P z n u claim
  guard st.ok
  let spec ← GoldPaddedMix.spec P sel u claim
  let (pads,rest) ← GoldPaddedTape.early P next
  let e := early p P sel t z spec pads
  let bytes ← send p P t z n e spec st
  return (bytes,rest)

def file (hash : NativeFri.Suite) (src : Source P) (xs : List Nat) (tape : Bytes) :
    Option (Bytes × Bytes) := do
  let (words,t,z,sel,rest) ← beginProof hash src xs tape
  finish (context hash src t) P words t z sel rest

def prove (hash : NativeFri.Suite) (fuel : Nat) (text : String) (xs : List Nat) (tape : Bytes) :
    Option (Bytes × Bytes) := do
  let ⟨_,src⟩ ← source fuel text
  file hash src xs tape

theorem prove_eq (hash : NativeFri.Suite) (src : Source P) (xs : List Nat) (tape : Bytes) :
    prove hash src.fuel src.text xs tape = file hash src xs tape := by
  rw [prove,source_ok]
  rfl

#print axioms prove_eq
end No.GoldPaddedWriter

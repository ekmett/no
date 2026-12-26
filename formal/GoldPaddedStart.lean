import GoldPaddedPrior
import GoldPaddedTape
import GoldPaddedTrees
import SingleRelease

/- A zero-cap scalar opening. The nonce and salts come from the
   supplied finite tape. The bit table and its commitment are fixed
   before native selection, independently of all later draws. -/
namespace No.GoldPaddedWriter
open Encoding ProtectedPrefix
open SingleRelease (Source)
open GoldPaddedTape (Prior)
open NativeProjection (Selection)
open NativeFri (Suite)
open LinkedComplete (Field)
open OrdinaryPrivacy (RecordInput Setup)
open ProtectedSetup (Limits Chosen)
open SaltedMerkle (Tree)
open SaltedBatch (Word)

variable {P : Record.Plan}

def source (fuel : Nat) (text : String) : Option ((p : Record.Plan) × Source p) :=
  match parsed : TextRecord.decodePlan text with
  | none => none
  | some p =>
    if yes : Compare.supported p = true ∧ GoldRequest.zeroCap p = true ∧
        rows p ≤ 2^15 ∧ GoldRequest.scalarBytes p + 2048 < 2^18 then
      some ⟨p,text,fuel,parsed,yes.1,yes.2.1,yes.2.2.1,yes.2.2.2⟩
    else none

theorem source_ok (src : Source P) : source src.fuel src.text = some ⟨P,src⟩ := by
  unfold source
  split
  · rename_i bad; rw [src.parsed] at bad; contradiction
  · rename_i p parsed
    obtain rfl := Option.some.inj (parsed.symm.trans src.parsed)
    rw [dif_pos ⟨src.supported,src.zero,src.limits.native,src.limits.early⟩]

theorem source_text {fuel : Nat} {text : String} {src : Source P}
    (ok : source fuel text = some ⟨P,src⟩) : src.text = text ∧ src.fuel = fuel := by
  unfold source at ok
  split at ok
  · contradiction
  · split at ok
    · cases ok; exact ⟨rfl,rfl⟩
    · contradiction

structure First where
  body : Bytes
  bits : Nat → GoldTables.First
  root : Word

variable (hash : Suite) (src : Source P) (t : Prior)

def context : Prefix := ⟨hash,src.fuel,src.text,t.nonce.val⟩

def setup (law : NativeJoint.Xof hash) : Setup (context hash src t) P :=
  ⟨⟨src.parsed,src.supported,src.zero,src.limits⟩,t.nonce.property,law⟩

def start (p : Prefix) (P : Record.Plan) (words : List Nat) (t : Prior) : First :=
  let b := GoldPaddedPrior.payload P words t.keys
  let cols := GoldPaddedPrior.bits P b t.bits
  let root := GoldPaddedTrees.bits p P t.salts (GoldMerkle.early.emit ∘ cols)
  ⟨b,cols,root⟩

variable (p : Prefix) (lim : Limits P) {sel : Selection} {u : Field sel}
    (ok : Chosen P sel u) (w : RecordInput P) (valid : RetainedRecord.Valid P)

theorem root_eq (len : t.keys.length = 3) (size : t.bits.length = ProtectedBytes.firstCount P)
    (native : List (Field sel)) (tail : List Goldilocks.F) :
    let row := GoldPadded.committed p lim ok w t.keys native (t.bits ++ tail) valid
    (start p P w.r.words t).root =
      GoldPaddedTrees.root p P sel t.salts .bits (fun i => row (Tree.bits.tag,i)) := by
  apply GoldPaddedTrees.root_congr p P sel t.salts .bits
    (row:=GoldMerkle.early.emit ∘ GoldPaddedPrior.bits P
      (GoldPaddedPrior.payload P w.r.words t.keys) t.bits)
  exact GoldPaddedPrior.bits_row p lim ok w len size native tail valid

-- This is the executable prefix also used by the full writer.
def beginProof (xs : List Nat) (tape : Bytes) :
    Option (List Nat × Prior × First × Selection × Bytes) := do
  let words ← GoldPaddedPrior.prepare P xs
  let (prior,rest) ← GoldPaddedTape.prior P tape
  let p := context hash src prior
  let z := start p P words prior
  let sel ← field p P z.root
  return (words,prior,z,sel,rest)

theorem began {xs words : List Nat} {tape rest : Bytes} {prior : Prior}
    {z : First} {sel : Selection}
    (hit : beginProof hash src xs tape = some (words,prior,z,sel,rest)) :
    let p := context hash src prior
    (∃ r : RecordInput P, r.r.words = words ∧ Compare.expand P xs = some r.r.inputs) ∧
    GoldPaddedTape.prior P tape = some (prior,rest) ∧
    prior.keys.length = 3 ∧ prior.bits.length = ProtectedBytes.firstCount P ∧
    z = start p P words prior ∧ field p P z.root = some sel ∧
      NativeProjection.First hash (pin p P (word z.root)) sel := by
  obtain ⟨_,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨_,_⟩,prefixRead,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,found,done⟩ := Option.bind_eq_some_iff.mp hit
  cases done
  have sizes := GoldPaddedTape.prior_ok prefixRead
  exact ⟨GoldPaddedPrior.checked src.parsed read,prefixRead,sizes.1,sizes.2,rfl,
    found,NativeProjection.first found⟩

#print axioms source_ok
#print axioms root_eq
#print axioms began
end No.GoldPaddedWriter

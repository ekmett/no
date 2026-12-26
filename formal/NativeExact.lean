import PlanLayout
import RevisionText
import WireOpening

/- Pinned public replay. A full record and a reconstructed boundary
   have the same range, gate and declaration-order hashing obligations.
   No field selection or active arithmetic row is required. -/
namespace No.NativeExact
open Encoding WireOpening
open TapeRevision.RecordText (compact fullFields)

def inputs (p : Record.Plan) (text : String) : Option (List Nat) := do
  if compact text then Boundary.record p text
  else (← fullFields text).mapM TextRecord.number

-- Prepare once. Reuse the complete checked vector for the pin.
def verify (hash : Bytes → Bytes) (source text : String) (nonce pin : Bytes) : Bool :=
  (do
    guard (nonce.length = 32 ∧ pin.length = 32)
    let p ← TextRecord.decodePlan source
    let full ← inputs p text
    let words ← Record.prepare p full
    guard (p.gates.all (Record.test (Record.values words)))
    let digest := hash source.toUTF8.data.toList
    guard (digest.length = 32)
    guard (hash (message (p.width/16) digest nonce words) = pin) : Option Unit).isSome

theorem verify_iff {hash source text nonce pin} :
    verify hash source text nonce pin = true ↔
      pin.length = 32 ∧ ∃ p, TextRecord.decodePlan source = some p ∧
        ∃ r : Bounded p, inputs p text = some r.inputs ∧ Record.check p r.inputs = true ∧
          r.planHash = hash source.toUTF8.data.toList ∧ r.nonce = nonce ∧ hash r.bytes = pin := by
  simp [verify,guard,Option.bind_eq_some_iff,Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨salt,len⟩,p,parsed,full,read,words,ready,gates,digest,pinned⟩
    obtain ⟨k,width,_⟩ := TextRecord.decoded_layout parsed
    let r : Bounded p := ⟨full,words,p.width/16,_,nonce,digest,salt,by omega,ready⟩
    exact ⟨len,p,parsed,r,read,by simpa [r,Record.check,ready] using gates,rfl,rfl,pinned⟩
  · rintro ⟨len,p,parsed,r,read,valid,digest,rfl,pinned⟩
    have size : p.width/16 = r.limbs := by have := r.width; omega
    refine ⟨⟨r.nonceSize,len⟩,p,parsed,r.inputs,read,r.words,r.ready,?_,?_,?_⟩
    · simpa [Record.check,r.ready] using valid
    · rw [← digest]; exact r.hashSize
    · rw [← digest,size]; exact pinned

#print axioms verify_iff
end No.NativeExact

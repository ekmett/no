import PlanLayout
import RevisionText
import WireOpening
import NativeRelation
import SignedAir

/- Pinned public replay. A full record and a reconstructed boundary
   have the same range, gate and declaration-order hashing obligations.
   No field selection or active arithmetic row is required. -/
namespace No.NativeExact
open Encoding WireOpening
open TapeRevision.RecordText (compact fullFields)

def inputs (p : Record.Plan) (text : String) : Option (List Nat) := do
  if compact text then Boundary.record p text
  else (← fullFields text).mapM TextRecord.number

-- Both entry points take p from decoding exactly planText. Reuse the
-- same declaration vector for all gates, the pin and any public answer.
private def checkedWords (hash : Bytes → Bytes) (p : Record.Plan) (planText text : String)
    (nonce pin : Bytes) : Option (List Nat) := do
  guard (nonce.length = 32 ∧ pin.length = 32)
  let full ← inputs p text
  let words ← Record.prepare p full
  guard (p.gates.all (Record.test (Record.values words)))
  let digest := hash planText.toUTF8.data.toList
  guard (digest.length = 32)
  guard (hash (message (p.width/16) digest nonce words) = pin)
  return words

def verify (hash : Bytes → Bytes) (source text : String) (nonce pin : Bytes) : Bool :=
  ((TextRecord.decodePlan source).bind fun p => checkedWords hash p source text nonce pin).isSome

def verifyRelation (hash : Bytes → Bytes) (source planText text : String) (nonce pin : Bytes) :
    Option String := do
  let d ← SourceText.problemWith source planText []
  guard (Source.certified d.query d.plan d.formula)
  let words ← checkedWords hash d.plan planText text nonce pin
  return NativeRelation.display d words

private theorem checked_iff {hash p planText text nonce pin words}
    (parsed : TextRecord.decodePlan planText = some p) :
    checkedWords hash p planText text nonce pin = some words ↔
      pin.length = 32 ∧ ∃ r : Bounded p, inputs p text = some r.inputs ∧
        Record.check p r.inputs = true ∧ r.planHash = hash planText.toUTF8.data.toList ∧
        r.nonce = nonce ∧ hash r.bytes = pin ∧ r.words = words := by
  simp [checkedWords,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨salt,len⟩,full,read,ws,ready,gates,digest,pinned,rfl⟩
    obtain ⟨k,width,_⟩ := TextRecord.decoded_layout parsed
    let r : Bounded p := ⟨full,ws,p.width/16,_,nonce,digest,salt,by omega,ready⟩
    exact ⟨len,r,read,by simpa [r,Record.check,ready] using gates,rfl,rfl,pinned,rfl⟩
  · rintro ⟨len,r,read,valid,digest,rfl,pinned,rfl⟩
    have size : p.width/16 = r.limbs := by have := r.width; omega
    refine ⟨⟨r.nonceSize,len⟩,r.inputs,read,r.words,r.ready,?_,?_,?_,rfl⟩
    · simpa [Record.check,r.ready] using valid
    · rw [← digest]; exact r.hashSize
    · rw [← digest,size]; exact pinned

theorem verify_iff {hash source text nonce pin} :
    verify hash source text nonce pin = true ↔
      pin.length = 32 ∧ ∃ p, TextRecord.decodePlan source = some p ∧
        ∃ r : Bounded p, inputs p text = some r.inputs ∧ Record.check p r.inputs = true ∧
          r.planHash = hash source.toUTF8.data.toList ∧ r.nonce = nonce ∧ hash r.bytes = pin := by
  rw [verify,Option.isSome_iff_exists]
  constructor
  · rintro ⟨words,ok⟩
    obtain ⟨p,parsed,checked⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨len,r,read,valid,digest,salt,pinned,_⟩ := (checked_iff parsed).mp checked
    exact ⟨len,p,parsed,r,read,valid,digest,salt,pinned⟩
  · rintro ⟨len,p,parsed,r,read,valid,digest,salt,pinned⟩
    exact ⟨r.words,Option.bind_eq_some_iff.mpr ⟨p,parsed,(checked_iff parsed).mpr
      ⟨len,r,read,valid,digest,salt,pinned,rfl⟩⟩⟩

theorem relation_iff {hash source planText text nonce pin} :
    (verifyRelation hash source planText text nonce pin).isSome = true ↔
      verify hash planText text nonce pin = true ∧
      ∃ d, SourceText.problemWith source planText [] = some d ∧
        Source.certified d.query d.plan d.formula = true := by
  simp [verifyRelation,guard,Option.isSome_iff_exists,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,d,read,cert,words,checked,_⟩
    exact ⟨by simp [verify,NativeRelation.decoded read,checked],d,read,cert⟩
  · rintro ⟨ok,d,read,cert⟩
    simp [verify,NativeRelation.decoded read,Option.isSome_iff_exists] at ok
    obtain ⟨words,checked⟩ := ok
    exact ⟨_,d,read,cert,words,checked,rfl⟩

-- The public answer comes from the very words checked and hashed.
theorem relation_ground {hash source planText text nonce pin answer}
    (ok : verifyRelation hash source planText text nonce pin = some answer) :
    pin.length = 32 ∧ ∃ (d : SourceText.Problem) (r : Bounded d.plan),
      SourceText.problemWith source planText r.inputs = some d ∧
      Source.certified d.query d.plan d.formula = true ∧
      inputs d.plan text = some r.inputs ∧ Record.check d.plan r.inputs = true ∧
      r.planHash = hash planText.toUTF8.data.toList ∧ r.nonce = nonce ∧ hash r.bytes = pin ∧
      answer = NativeRelation.display d r.words ∧ NativeRelation.Ground d r.words := by
  simp [verifyRelation,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,read,cert,words,checked,rfl⟩ := ok
  obtain ⟨len,r,opened,valid,digest,salt,pinned,rfl⟩ :=
    (checked_iff (NativeRelation.decoded read)).mp checked
  exact ⟨len,{d with inputs := r.inputs},r,SourceText.problemWith_replace read _,cert,
    opened,valid,digest,salt,pinned,rfl,NativeRelation.Ground.of_checked cert valid⟩

-- Recover the signed tuple from the same declaration vector checked
-- against the pin. Its private prefix includes computed query inputs.
def verifySigned (hash : Bytes → Bytes) (width source planText text : String) (nonce pin : Bytes) :
    Option String := do
  let d ← SignedAir.read width source planText
  let p := SignedPlan.compile d.plan
  let words ← checkedWords hash p planText text nonce pin
  return SignedText.certificate d (← SignedText.recover d (Boundary.collect p.slots words))

private theorem collect_inputs {slots ins words} (b : Record.Binds slots ins words) :
    Boundary.collect slots words = ins := by
  induction b <;> simp_all [Boundary.collect]

theorem signed_ground {hash width source planText text nonce pin answer}
    (ok : verifySigned hash width source planText text nonce pin = some answer) :
    pin.length = 32 ∧ ∃ (d : SignedText.Problem)
      (r : Bounded (SignedPlan.compile d.plan)) (a : Array Int),
      SignedAir.Agrees width source planText d ∧
      inputs (SignedPlan.compile d.plan) text = some r.inputs ∧
      Record.check (SignedPlan.compile d.plan) r.inputs = true ∧
      r.planHash = hash planText.toUTF8.data.toList ∧ r.nonce = nonce ∧ hash r.bytes = pin ∧
      SignedText.recover d r.inputs = some a ∧ d.call.Realizes a ∧
      SignedText.Fits d.plan.k d.query a ∧ answer = SignedText.certificate d a := by
  simp [verifySigned,Option.bind_eq_some_iff] at ok
  obtain ⟨d,read,words,checked,a,back,rfl⟩ := ok
  have link := SignedAir.read_iff.mp read
  obtain ⟨len,r,opened,valid,digest,salt,pinned,rfl⟩ := (checked_iff link.decoded).mp checked
  rw [collect_inputs (Record.prepare_iff.mp r.ready).1] at back
  obtain ⟨_,found,holds,fit⟩ := SignedAir.readback link.parsed valid
  obtain rfl := Option.some.inj (found.symm.trans back)
  exact ⟨len,d,r,_,link,opened,valid,digest,salt,pinned,back,holds,fit,rfl⟩

theorem signed_iff {hash width source planText text nonce pin} :
    (verifySigned hash width source planText text nonce pin).isSome = true ↔
      verify hash planText text nonce pin = true ∧
      ∃ d, SignedAir.Agrees width source planText d := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨len,d,r,_,link,opened,valid,digest,salt,pinned,_⟩ := signed_ground ok
    exact ⟨verify_iff.mpr ⟨len,_,link.decoded,r,opened,valid,digest,salt,pinned⟩,d,link⟩
  · rintro ⟨ok,d,link⟩
    simp [verify,link.decoded,Option.isSome_iff_exists] at ok
    obtain ⟨words,checked⟩ := ok
    obtain ⟨_,r,_,valid,_,_,_,rfl⟩ := (checked_iff link.decoded).mp checked
    obtain ⟨a,back,_⟩ := SignedAir.readback link.parsed valid
    simp [verifySigned,SignedAir.read_iff.mpr link,checked,
      collect_inputs (Record.prepare_iff.mp r.ready).1,back]

#print axioms signed_iff
#print axioms signed_ground
#print axioms verify_iff
#print axioms relation_iff
#print axioms relation_ground
end No.NativeExact

import GoldPaddedProof

/- The executable source path. Expose the original assignment, the
   exact prefix read on that execution, and the public reader's verdict. -/
namespace No.GoldPaddedWriter
open Encoding
open NativeProjection (Selection)
open NativeFri (Suite)
open SingleRelease (Source Original)
open OrdinaryPrivacy (RecordInput)

variable {P : Record.Plan} {sel : Selection} {hash : Suite} {src : Source P}
    {xs words : List Nat} {tape rest proof : Bytes} {d : Draws sel}

theorem Reads.fits (read : Reads d tape rest P) : d.Fits P :=
  ⟨read.lengths.1,read.lengths.2.1,read.lengths.2.2.1⟩

theorem checked (src : Source P) (hit : GoldPaddedPrior.prepare P xs = some words) :
    Record.check P xs = true ∧ ∃ w : RecordInput P, w.r.words = words ∧ Original w xs := by
  obtain ⟨w,eq,expanded⟩ := GoldPaddedPrior.checked src.parsed hit
  obtain ⟨_,ready,_,yes,full⟩ := Compare.expand_iff.mp expanded
  have prefixOK : w.r.inputs.take (P.slots.count none) = xs := by
    rw [full,← Compare.count (Record.prepare_iff.mp ready).1,List.take_left]
  have original := Compare.prepared_prefix (TextRecord.decoded_scope src.parsed) w.r.ready
  rw [prefixOK] at original
  exact ⟨yes,w,eq,expanded,prefixOK,original⟩

theorem file_ok (law : NativeJoint.Xof hash)
    (hit : file hash src xs tape = some (proof,rest)) :
    Record.check P xs = true ∧ GoldCRTReader.verify hash src.fuel .padded src.text proof = true ∧
    ∃ w : RecordInput P, Original w xs ∧ ∃ s, ∃ ds : Draws s, Reads ds tape rest P ∧
      ∃ chosen : Selected hash src w.r.words ds,
        render hash src w.r.words ds = some proof ∧ ¬Refused w ds hash src chosen := by
  obtain ⟨_,s,ds,prepared,read,chosen,issued⟩ := file_iff.mp hit
  obtain ⟨yes,w,rfl,original⟩ := checked src prepared
  have verified := valid_frame w ds read.fits hash src law chosen issued
  exact ⟨yes,verified,w,original,s,ds,read,chosen,issued,
    (emission w ds read.fits hash src law chosen).mp ⟨proof,issued,verified⟩⟩

theorem file_of (law : NativeJoint.Xof hash) (pass : Record.check P xs = true)
    {w : RecordInput P} (original : Original w xs) (read : Reads d tape rest P)
    (chosen : Selected hash src w.r.words d) (drawn : ¬Refused w d hash src chosen) :
    ∃ b, file hash src xs tape = some (b,rest) ∧
      GoldCRTReader.verify hash src.fuel .padded src.text b = true := by
  obtain ⟨b,rendered,valid⟩ := (emission w d read.fits hash src law chosen).mpr drawn
  exact ⟨b,file_iff.mpr ⟨_,_,_,prepare pass original,read,chosen,rendered⟩,valid⟩

/-- For every accepted source assignment the chosen record is fixed
    before the tape. Sufficient bytes, the certified selectors, and
    successful public samplers yield a verified padded file. -/
theorem complete (hash : Suite) (src : Source P) (law : NativeJoint.Xof hash)
    (pass : Record.check P xs = true) :
    ∃ w : RecordInput P, Original w xs ∧
      ∀ (tape rest : Bytes) (s : Selection) (ds : Draws s), Reads ds tape rest P →
      ∀ chosen : Selected hash src w.r.words ds, ¬Refused w ds hash src chosen →
        ∃ b, prove hash src.fuel src.text xs tape = some (b,rest) ∧
          GoldCRTReader.verify hash src.fuel .padded src.text b = true := by
  obtain ⟨_,prepared⟩ := GoldPaddedPrior.ready src.parsed pass
  obtain ⟨_,w,_,original⟩ := checked src prepared
  refine ⟨w,original,?_⟩
  intro tape rest s ds read chosen drawn
  rw [prove_eq hash src]
  exact file_of law pass original read chosen drawn

/-- Every emitted proof verifies against the supplied public text.
    Replacing the unused suffix can change only the returned suffix. -/
theorem sound {fuel : Nat} {text : String} (law : NativeJoint.Xof hash)
    (hit : prove hash fuel text xs tape = some (proof,rest)) :
    (∃ p, TextRecord.decodePlan text = some p ∧ Record.check p xs = true) ∧
    GoldCRTReader.verify hash fuel .padded text proof = true ∧
    ∃ used, tape = used ++ rest ∧ ∀ tail,
      prove hash fuel text xs (used ++ tail) = some (proof,tail) := by
  obtain ⟨⟨_,s⟩,parsed,issued⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rfl,rfl⟩ := source_text parsed
  obtain ⟨pass,valid,_⟩ := file_ok law issued
  obtain ⟨used,eq,same⟩ := consumed issued
  refine ⟨⟨_,s.parsed,pass⟩,valid,used,eq,?_⟩
  intro tail
  rw [prove_eq hash s]
  exact same tail

#print axioms checked
#print axioms file_ok
#print axioms file_of
#print axioms complete
#print axioms sound
end No.GoldPaddedWriter

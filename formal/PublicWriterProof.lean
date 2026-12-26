import PublicWriter
import PublicBatch

/- The canonical line is the reader's exact case, including its LF.
   Keep the finite batch model out of the executable dependency graph. -/
namespace No.PublicWriter
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldVerifierInput (Relation)
open GoldWriterInput (Job)
open Encoding (Bytes)

variable {hash : Suite} {fuel : Nat} {mode : Mode} {plan input : ByteArray}
    {relation : Relation ByteArray} {line : String} {job : Job} {tape proof : Bytes}

theorem prepared (ready : prepare hash fuel mode plan relation input = .ok (line,job)) :
    PublicDisclosure.disclose plan relation input = some line.toUTF8 ∧
    PublicStatement.Satisfied plan relation line.toUTF8 ∧
    ∃ d text values,
      PublicStatement.read plan relation line.toUTF8 = some d ∧
      d.render = some text ∧
      PublicStatement.compile plan relation line.toUTF8 (some input) =
        .ok (.files text.toUTF8 (some values)) ∧
      GoldWriterInput.prepare hash fuel mode text.toUTF8 values = .ok job := by
  obtain ⟨pub,p,values,compiled,writer⟩ := prepare_iff.mp ready
  have disclosed : PublicDisclosure.disclose plan relation input = some line.toUTF8 :=
    Option.map_eq_some_iff.mpr ⟨_,pub,rfl⟩
  obtain ⟨_,_,satisfied,_⟩ := PublicDisclosure.checked disclosed
  obtain ⟨d,text,read,rendered,rfl,_⟩ := PublicStatement.files compiled
  exact ⟨disclosed,satisfied,d,text,values,read,rendered,compiled,writer⟩

-- The verifier receives neither the original private assignment nor
-- its projection. It reconstructs the specialized plan from the line.
theorem verified (law : NativeJoint.Xof hash)
    (ready : prepare hash fuel mode plan relation input = .ok (line,job))
    (issued : GoldWriterInput.run job tape = some proof) :
    PublicPublish.publish plan relation input = some line ∧
    PublicStatement.Satisfied plan relation line.toUTF8 ∧
    ∃ reader, PublicStatement.prepare hash fuel mode plan relation line.toUTF8 = .ok reader ∧
      reader.run proof = true := by
  obtain ⟨_,holds,d,text,_,read,sent,_,writer⟩ := prepared ready
  obtain ⟨_,_,_,_,_,_,utf,_,_,_,_,pass⟩ := GoldWriterInput.verified law writer issued
  cases Option.some.inj ((Utf8.roundtrip text).symm.trans utf)
  exact ⟨(prepare_iff.mp ready).1,holds,_,PublicStatement.ready read sent,
    (GoldVerifierInput.reader_eq ..).trans pass⟩

theorem accepted (law : NativeJoint.Xof hash)
    (sent : issue hash mode plan relation input tape = some proof) :
    ∃ line, PublicPublish.publish plan relation input = some line ∧
      PublicStatement.Satisfied plan relation line.toUTF8 ∧
      PublicGold.accepts plan relation line.toUTF8 mode hash proof = true := by
  unfold issue at sent
  cases ready : prepare hash 256 mode plan relation input with
  | error => rw [ready] at sent; contradiction
  | ok result =>
    obtain ⟨line,job⟩ := result
    rw [ready] at sent
    obtain ⟨published,satisfied,reader,prepared,passed⟩ := verified law ready (tape := tape) sent
    exact ⟨line,published,satisfied,by simpa [PublicGold.accepts,prepared] using passed⟩

-- No successful preparation or sampling hypothesis. The equality
-- accounts for early rejection, short tapes and ordinary refusal.
theorem padded (hash : Suite) (plan : ByteArray) (relation : Relation ByteArray)
    (input : ByteArray) (tape : Bytes) :
    issue hash .padded plan relation input tape =
      PublicDisclosure.issue plan relation input hash tape := by
  unfold issue prepare prepareWith PublicDisclosure.issue PublicDisclosure.disclose
  cases pub : PublicPublish.publish plan relation input with
  | none => rfl
  | some line =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases compiled : PublicStatement.compile plan relation line.toUTF8 (some input) with
    | error => rfl
    | ok out =>
      cases out with
      | direct => rfl
      | files p values =>
        cases values with
        | none => rfl
        | some record =>
          simp only [GoldProducer.issue,Except.toOption,Option.bind_some]
          cases GoldWriterInput.prepare hash 256 .padded p record <;> rfl

-- A batch fixes one disclosure before the requests. Every admissible
-- assignment at that case produces the same public line.
theorem batch (c : PublicBatch.Case) (pub : PublicBatch.Published c input)
    (ready : prepare hash 256 .padded c.plan c.relation input = .ok (line,job)) :
    line.toUTF8 = c.claims ∧
      ∀ bs, GoldWriterInput.run job bs = c.link.issue input hash bs := by
  refine ⟨Option.some.inj ((prepared ready).1.symm.trans pub),fun bs => ?_⟩
  have same := padded hash c.plan c.relation input bs
  rw [issue,ready] at same
  exact same

#print axioms prepared
#print axioms verified
#print axioms accepted
#print axioms padded
#print axioms batch
end No.PublicWriter

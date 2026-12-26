import GoldValues
import GoldEndToEnd

/- Execute the same preparation and read transitions as the writer
   on bytes. Equality includes ordinary refusals and all nonce tapes. -/
namespace No.GoldProducer
open Encoding (Bytes)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (planLimit parse prepare run)
open GoldValues (encode)
open GoldPlainRate (names)
open NativeWorld (Tape hashes)

def issue (hash : Suite) (mode : Mode) (plan values : ByteArray) (tape : Bytes) : Option Bytes :=
  (prepare hash 256 mode plan values).toOption.bind fun job => run job tape

variable {P : Record.Plan} {plan : ByteArray} {xs : List Nat}
    (hash : Suite) (fit : plan.size ≤ planLimit)

include fit in
theorem plain (src : GoldPlain.Source P)
    (text : String.fromUTF8? plan = some src.text) (valid : Record.check P xs = true)
    {bs : List Bytes} (mem : bs ∈ BatchNonce.draws (GoldTrial.cap P + 1)) :
    issue hash .plain plan (encode xs) bs.flatten =
      GoldPlainWriter.file hash 256 src xs (names bs) := by
  have seq : bs.flatten = GoldPlainReceipt.concat (names bs) := by
    have eq : (names bs).map Subtype.val = bs := by
      rw [names,List.map_map]
      conv => rhs; rw [← List.map_id bs]
      apply List.map_congr_left
      intro b h
      have width : b.length = 32 := LateMask.draw_length (BatchNonce.inside mem h)
      simp [NativeMerkle.pin,width]
    exact congrArg List.flatten eq.symm
  have len : (names bs).length = GoldTrial.cap P + 1 := by
    rw [names,List.length_map,BatchNonce.draws_length mem]
  have room : bs.flatten.length ≤ 32*(GoldTrial.cap P+1) := by
    rw [seq,GoldPlainReceipt.length,len]
    exact Nat.le_refl _
  have parsed := GoldValues.accepted fit text src.parsed valid
  have ready := (GoldWriterInput.plain_raw hash 256 src parsed _ room).1
  have record := (GoldValues.encoded src.parsed valid).2.2
  have receipt : GoldPlainReceipt.parse src.text (GoldValues.render xs) bs.flatten =
      some ⟨P,src,xs,names bs⟩ := GoldPlainReceipt.parse_iff.mpr ⟨rfl,record,len,seq⟩
  rw [issue,ready]
  change run (GoldWriterInput.plainJob hash 256 src xs) _ = _
  rw [GoldWriterInput.plain_eq _ _ _ record,List.take_of_length_le room,
    GoldPlainReceipt.receipt,receipt]
  rfl

include fit in
theorem padded (src : SingleRelease.Source P) (fuel : src.fuel = 256)
    (text : String.fromUTF8? plan = some src.text) (valid : Record.check P xs = true)
    {tape : Bytes} (room : tape.length ≤ GoldPaddedStream.limit P) :
    issue hash .padded plan (encode xs) tape =
      (GoldPaddedStream.replay (GoldPaddedStream.program hash src xs) tape).map Prod.fst := by
  obtain ⟨ready,done⟩ := GoldWriterInput.padded_stream hash src
    (GoldValues.accepted fit text src.parsed valid) tape room
  rw [issue,← fuel,ready]
  exact done

#print axioms plain
#print axioms padded
end No.GoldProducer

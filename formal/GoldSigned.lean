import GoldCRTReader
import SignedAir

/- Check only the public signed source and its plan before opening the
   unchanged proof stream. No proposed answer enters this verifier. -/
namespace No.GoldSigned
open GoldProtocol (Mode)
open SignedAir (Agrees)

def check (width source planText : String) := (SignedAir.read width source planText).isSome

def verify (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (width source planText : String) (proof : Encoding.Bytes) : Bool :=
  check width source planText && GoldCRTReader.verify hash fuel m planText proof

theorem verify_iff {hash fuel m width source planText proof} :
    verify hash fuel m width source planText proof = true ↔
      (∃ d, Agrees width source planText d) ∧
      GoldCRTReader.verify hash fuel m planText proof = true := by
  simp only [verify,check,Bool.and_eq_true,Option.isSome_iff_exists,SignedAir.read_iff]

#print axioms verify_iff
end No.GoldSigned

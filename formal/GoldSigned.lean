import GoldCRTReader
import SignedAir

/- A bare signed proof supplies no displayed values. An application
   with marked arguments must use the public statement reader. -/
namespace No.GoldSigned
open GoldProtocol (Mode)
open SignedAir (Agrees)

def Marked (source : String) : Prop :=
  ∃ app, SignedText.Application.parse source = some app ∧ app.publicPositions ≠ []

def check (width source planText : String) :=
  match SignedAir.read width source planText with
  | none => false
  | some d => d.call.publicPositions.isEmpty

def verify (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (width source planText : String) (proof : Encoding.Bytes) : Bool :=
  check width source planText && GoldCRTReader.verify hash fuel m planText proof

theorem check_iff {width source planText} :
    check width source planText = true ↔
      (∃ d, Agrees width source planText d) ∧ ¬Marked source := by
  unfold check
  cases found : SignedAir.read width source planText with
  | none =>
    simp only [← SignedAir.read_iff,found]
    simp
  | some d =>
    have link := SignedAir.read_iff.mp found
    have parsed := link.shape.1
    simp only [List.isEmpty_iff]
    constructor
    · intro empty
      refine ⟨⟨_,link⟩,?_⟩
      rintro ⟨app,got,nonempty⟩
      cases Option.some.inj (parsed.symm.trans got)
      contradiction
    · exact fun h => Classical.byContradiction fun ne => h.2 ⟨_,parsed,ne⟩

theorem unchanged {width source planText} (bare : ¬Marked source) :
    check width source planText = (SignedAir.read width source planText).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,and_iff_left bare,Option.isSome_iff_exists,SignedAir.read_iff]

theorem verify_iff {hash fuel m width source planText proof} :
    verify hash fuel m width source planText proof = true ↔
      ((∃ d, Agrees width source planText d) ∧ ¬Marked source) ∧
      GoldCRTReader.verify hash fuel m planText proof = true := by
  rw [verify,Bool.and_eq_true,check_iff]

theorem marked {hash fuel m width source planText proof} (hit : Marked source) :
    verify hash fuel m width source planText proof = false :=
  Bool.eq_false_iff.mpr fun pass => (verify_iff.mp pass).1.2 hit

#print axioms verify_iff
#print axioms marked
#print axioms unchanged
end No.GoldSigned

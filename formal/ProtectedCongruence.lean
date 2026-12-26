import GoldLateSuite
import ProtectedWeights

/- Changing only salted leaf lookups leaves the late challenges and
   their link to the early verifier unchanged. The statements cover
   failed draws, including a failed rejection loop. -/
namespace No.ProtectedSuite.Agrees
open Encoding
open LinkedComplete (Field)
open NativeProjection (Selection)
open ProtectedPrefix (Prefix)
open ScalarView.Script (Late Observation)
open SaltedBatch.Schedule (Roots)
variable {base full : NativeFri.Suite} (eq : Agrees base full)
include eq

theorem rotated {M : PrimeField.Modulus} (table : Bytes) (u r : PrimeField.Residue M)
    (claim : Air.Row (PrimeField.Residue M)) (values : PaddingMask.Column → PrimeField.Residue M)
    (suffix : Bytes) (n : Nat) :
    full.b3 (GoldRotatedLate.message table u r claim values ++ suffix) n =
      base.b3 (GoldRotatedLate.message table u r claim values ++ suffix) n := by
  simp only [GoldRotatedLate.message,List.append_assoc]
  exact eq.tagged "No/gold/rotated-columns/v3" (by unfold Reserved; decide) _ _

theorem rotated_digest {M : PrimeField.Modulus} (table : Bytes) (u r : PrimeField.Residue M)
    (claim : Air.Row (PrimeField.Residue M)) (values : PaddingMask.Column → PrimeField.Residue M) :
    full.b3 (GoldRotatedLate.message table u r claim values) 32 =
      base.b3 (GoldRotatedLate.message table u r claim values) 32 := by
  simpa only [List.append_nil] using eq.rotated table u r claim values [] 32

theorem extraWeights (fuel : Nat) (M : PrimeField.Modulus) (table : Bytes)
    (u r : PrimeField.Residue M) (claim : Air.Row (PrimeField.Residue M))
    (values : PaddingMask.Column → PrimeField.Residue M) :
    let msg := GoldRotatedLate.message table u r claim values
    GoldRotatedLate.extraWeights full fuel M msg =
      GoldRotatedLate.extraWeights base fuel M msg := by
  have one (i j : UInt8) :=
    NativeFri.challenge_eq (eq.rotated table u r claim values [i,j]) fuel M
  simp only [GoldRotatedLate.extraWeights,one]

theorem quotientWeight {M : PrimeField.Modulus} (fuel : Nat) (t : NativeFri.Transcript M) :
    GoldLate.quotientWeight full fuel t = GoldLate.quotientWeight base fuel t := by
  apply congrArg Except.toOption
  apply NativeFri.challenge_eq
  intro n
  simp only [List.append_assoc]
  exact eq.tagged "No/audit/masked-quotient/v1" (by unfold Reserved; decide) _ _

omit eq in
private theorem digest {m : Bytes} (same : full.b3 m 32 = base.b3 m 32) :
    (do guard ((full.b3 m 32).length = 32); pure (full.b3 m 32) : Option Bytes) =
    (do guard ((base.b3 m 32).length = 32); pure (base.b3 m 32) : Option Bytes) := by
  rw [same]

omit eq in
private theorem bind_digest {x y : Option Bytes} {f g : Bytes → Option Bytes}
    (same : x = y) (next : ∀ z, f z = g z) : (x >>= f) = (y >>= g) := by
  rw [same,funext next]

theorem late_context (pin : Bytes) (active h bytes earlyRows : Nat)
    (packet : GoldLate.Packet) (plan : Record.Plan) (sel : Selection)
    (t : NativeFri.Transcript sel.field) (values : PaddingMask.Column → Field sel) :
    GoldRotatedLate.context full pin active h bytes earlyRows packet plan sel t values =
      GoldRotatedLate.context base pin active h bytes earlyRows packet plan sel t values := by
  unfold GoldRotatedLate.context
  apply congrArg (fun f => (GoldRequest.deriveScalar plan h sel t values).bind f)
  funext request
  apply bind_digest
  · exact digest (eq.draw_message pin t (tag "No/gold/late-draw/v3") 32)
  · intro d
    dsimp only
    apply digest
    simp only [List.append_assoc]
    exact eq.tagged "No/gold/late-commitment/v3" (by unfold Reserved; decide) _ _

#print axioms rotated_digest
#print axioms extraWeights
#print axioms quotientWeight
#print axioms late_context
end No.ProtectedSuite.Agrees

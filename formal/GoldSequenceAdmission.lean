import LFSequenceDispatch
import ChoiceReady

/- A supported 256-bit plan already has space for the plain payload.
   Positive padded capacity additionally needs the checked limb image. -/
namespace No.LFSequencePlan.Dispatch
set_option autoImplicit false
open GoldProtocol (Mode)
open GoldAdmission (select_plain select_zero select_lowered)
variable {source path text : String} {p : Record.Plan}

theorem supported_iff (decoded : TextRecord.decodePlan text = some p) (width : p.width ≤ 256) :
    supported text p = true ↔ ∃ r, GoldAdmission.select .padded text = some r := by
  simp only [supported,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    Option.any_eq_true]
  change _ ∧ (GoldTrial.cap p = 0 ∨ _) ↔ _
  constructor
  · rintro ⟨⟨_,fit⟩,free|⟨t,lowered,read⟩⟩
    · obtain ⟨r,selected,_⟩ := select_zero decoded (GoldAdmission.fits_256 decoded fit width) free
      exact ⟨r,selected⟩
    by_cases zero : GoldTrial.cap p = 0
    · obtain ⟨r,selected,_⟩ := select_zero decoded (GoldAdmission.fits_256 decoded fit width) zero
      exact ⟨r,selected⟩
    rw [t.spelling] at read
    obtain ⟨r,selected,_⟩ := select_lowered decoded (Nat.pos_of_ne_zero zero) lowered read
    exact ⟨r,selected⟩
  rintro ⟨r,selected⟩
  unfold GoldAdmission.select at selected
  rw [Option.attach_eq_some_iff.mpr (show TextRecord.decodePlan text = some (⟨p,decoded⟩ :
    {p // TextRecord.decodePlan text = some p}).val from decoded)] at selected
  simp only [Option.bind_eq_bind,Option.bind_some] at selected
  split at selected <;> try contradiction
  rename_i fit
  refine ⟨⟨width,(Bool.and_eq_true_iff.mp fit).1⟩,?_⟩
  split at selected
  · exact .inl (by assumption)
  obtain ⟨t,built,done⟩ := Option.bind_eq_some_iff.mp selected
  split at done <;> try contradiction
  rename_i ready
  exact .inr ⟨t,built,ready.1⟩

theorem Comparison.admitted (c : Comparison source path) (mode : Mode) :
    ∃ r, GoldAdmission.select mode c.text = some r := by
  cases mode with
  | plain =>
    obtain ⟨_,yes,_⟩ := select_plain c.decoded
    exact ⟨_,yes⟩
  | padded =>
    have width := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c.fits).1).1
    exact (supported_iff c.decoded width).mp c.fits

theorem Comparison.available (c : Comparison source path) (mode : Mode) :
    GoldLFSearch.Available mode c.text := by
  cases mode with
  | plain =>
    have fit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c.fits).1)
    have limits := GoldAdmission.fits_256 c.decoded fit.2 (of_decide_eq_true fit.1)
    obtain ⟨rows,early⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp limits).2
    obtain ⟨_,ok⟩ := GoldLFSearch.plain_source c.decoded fit.2 ⟨rows,early⟩
    simp [GoldLFSearch.Available,ok]
  | padded => exact Option.isSome_iff_exists.mpr (c.admitted .padded)

#print axioms supported_iff
#print axioms Comparison.available
end No.LFSequencePlan.Dispatch

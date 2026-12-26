import EnumMotiveSignature
import EnumHandlers
import FoundationMotive

/- The caller supplies one computation per constructor in the original
   environment. Each branch may use either introduction of reflexivity. -/
namespace No.Foundation.Enum
set_option autoImplicit false
open EventText (DataBlock)
open EventText.Classes (Registration foundationKeys)
open EventText.Subject.Replay (Has enum_elim enum_payload)
open Eliminators (Forward apps)
open Explicit (Raw)
open Usage (run)

theorem Checked.fixed_point {r : Registration} {d : DataBlock} {f : Raw}
    (ok : Checked r d f) (choose : Nat → Intro)
    (step : ∀ c ∈ d.family.ctors,
      Forward (Foundation.signature r).env (.app f (.atom c.1)) (.atom c.1)) :
    ∃ flow, Has (signature r d f)
      (.lam (apps (.atom (operatorKey r)) [.atom (motiveKey r),.var 0,enum_payload d
        (fun k => (choose k).proof (foundationKeys r) d.head.dataRaw (.atom k))]))
      (.pi .one d.head.dataRaw (.app (.atom (motiveKey r)) (.var 0))) flow ∧
      ∀ rest, run flow rest = some rest := by
  refine enum_elim ok.params ok.nullary ok.carrier_global ok.ctors motive_global operator_global ?_
  intro c mem
  have ctor := ok.ctors c mem
  have body := motive_body (r := r) (d := d) (f := f)
  unfold motiveBody at body
  rw [d.checkedCase.1] at ctor body ⊢
  obtain ⟨typed,neutral⟩ := (choose c.1).motive_branch
    (σ := {signature r d f with locals := [(.one,.atom d.family.id)]})
    (keys := foundationKeys r) rfl ok.carrier_global ctor
    (keep_global (f := f) (foundation_global r .refl))
    (installed (r := r) (d := d) (f := f)) body ok.closed (forward (d := d) (f := f) (step c mem))
  exact ⟨_,typed,fun rest => neutral (false::rest)⟩

#print axioms Checked.fixed_point
end No.Foundation.Enum

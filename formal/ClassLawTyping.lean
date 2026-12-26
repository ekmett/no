import ClassEqualityTyping
import EnumFixedPoint

/- Check each source definition pair in a local extension of the
   registration. These slots are never visible to another pair or
   to the caller at the root of the supplied equality graph. -/
namespace No.ClassLaw
set_option autoImplicit false
open EventText
open EventText.Subject.Replay (Has enum_payload)
open ClassEqualitySource (Request)
open ModuleClassDeclarations (Certificate)
open Explicit (Raw)
open Eliminators (Ref refs apps)
open Usage (run)

variable {src : ModuleSource.Source} {q : Request src} {c : Certificate q.assembly.probe}
    {law : Law} (h : Checked q c law)

theorem Checked.enum : Foundation.Enum.Checked c.registration h.source.data h.fn.term := by
  apply Foundation.Enum.Checked.of_source c h.source.declared h.source.head h.source.named
    h.source.simple h.source.nullary h.fn.closed
  rw [h.source.head]
  obtain ⟨u,checked⟩ := h.fn.under
  exact ⟨u,.spine checked⟩

-- The function was checked before the extension. Even an erased
-- subterm cannot reference the motive or the dependent operator.
theorem Checked.earlier {j : Nat} (used : Ref.global j ∈ refs 0 h.fn.term) :
    j < Foundation.Enum.motiveKey c.registration ∧ j < Foundation.Enum.operatorKey c.registration := by
  have before := (h.fn.earlier j used).1
  unfold Classes.hiddenKey objectKey at before
  unfold Foundation.Enum.motiveKey Foundation.Enum.operatorKey objectKey
  omega

def Checked.Typed :=
  let r := c.registration
  let d := h.source.data
  let f := h.fn.term
  let σ := Foundation.signature r
  let m := Foundation.Enum.motiveKey r
  let op := Foundation.Enum.operatorKey r
  let intro := fun k => (h.source.intro k).proof (Classes.foundationKeys r) d.head.dataRaw (.atom k)
  Has σ f (Foundation.action d.head.dataRaw) h.fn.flow ∧ run h.fn.flow [] = some [] ∧
    (∀ j, Ref.global j ∈ refs 0 f → j < m ∧ j < op) ∧
    σ.formed (Foundation.Enum.motiveType d) = some .kind ∧
    (∃ v, Has σ (Foundation.Enum.motiveBody r d f) (Foundation.Enum.motiveType d) v ∧
      ∀ rest, run v rest = some rest) ∧
    (∃ v, Has (Foundation.Enum.signature r d f)
      (.lam (apps (.atom op) [.atom m,.var 0,enum_payload d intro]))
      (.pi .one d.head.dataRaw (.app (.atom m) (.var 0))) v ∧
      ∀ rest, run v rest = some rest)

theorem Checked.typed : h.Typed := by
  have ok := h.enum
  obtain ⟨formed,motive⟩ := ok.motive_formed
  refine ⟨?_,h.fn.used,fun _ => h.earlier,formed,motive,
    ok.fixed_point h.source.intro h.tested.fixed⟩
  rw [h.source.head]
  exact .spine h.fn.typed

def Typed (q : Request src) (c : Certificate q.assembly.probe) :=
  ∀ law ∈ q.claim.layout.laws, ∃ h : Checked q c law, h.Typed

theorem typed {dag : String} (r : ClassEqualityClosed.Reading q c dag) : Typed q c := by
  intro law member
  obtain ⟨valid⟩ := r.earlier.all law member
  exact ⟨valid,valid.typed⟩

#print axioms Checked.enum
#print axioms Checked.earlier
#print axioms Checked.typed
#print axioms typed
end No.ClassLaw

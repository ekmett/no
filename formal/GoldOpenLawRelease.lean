import GoldSpineDispatchSound
import GoldOpenLawAdmission
import GoldAdmissionStream

/- The source fixes one physical padded statement. Both request forms
   use the actual dispatched handle jobs. The witness record is only an
   index into the existing stream theorem. -/
namespace No.GoldOpenLaw
set_option autoImplicit false
noncomputable section
open Encoding (Bytes)
open EventText.ModuleSnapshot (Snapshot)
open NativeCalls (Program Entry)
open GoldAdmissionStream (Prepared)
open GoldSpineDispatch (choose picked)
open SimulationVerify (after)
variable {snap : Snapshot} (p : Plan snap)

def Plan.arithmetic : GoldAdmissionBatch.Case :=
  let r := (p.native .padded).choose
  ⟨p.target.text.toUTF8,none,p.target.text,none,r,(GoldWire.canonical p.target.decoded).1,
    trivial,(p.native .padded).choose_spec.1,.inr rfl,r.parsed⟩

abbrev Plan.link := p.arithmetic.source.link

def writer (snap : Snapshot) (request : Option ByteArray) :=
  fun h => (choose (.modules snap)).writer h .padded request

def reader (snap : Snapshot) :=
  fun h => ((choose (.modules snap)).prepare h .padded).map Prod.snd

theorem Plan.prepared {request : Option ByteArray} {ws : List Nat}
    (ok : p.assignment request = some ws) :
    Prepared p.link (GoldValues.encode ws) (GoldOpenLaw.writer snap request)
      (GoldOpenLaw.reader snap) := by
  let d := p.arithmetic
  have same : d.route.original = p.target.tape :=
    Option.some.inj (d.route.parsed.symm.trans p.target.decoded)
  have valid : Record.check d.route.original ws := by rw [same]; exact p.checked ok
  have eligible : d.source.ready (GoldValues.encode ws) :=
    ⟨ws,GoldValues.accepted d.bounded.1 d.bounded.2 d.route.parsed valid,valid⟩
  have prior := GoldAdmissionStream.arithmetic d eligible
  refine ⟨eligible,?_,?_⟩
  · intro h
    rw [GoldOpenLaw.writer,(picked h .padded p request).2,p.writer_eq ok]
    exact prior.write h
  · intro h
    have native : d.route.lowered = false := (p.native .padded).choose_spec.2
    change ((choose (.modules snap)).prepare h .padded).map Prod.snd =
      .ok (GoldVerifierInput.reader h 256 .padded d.route.text)
    rw [(picked h .padded p request).1,d.route.native native]
    exact congrArg Except.ok (GoldAdmission.reader_native d.selected native h 256)

variable {A B : Type} (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)

-- The simulator is chosen before a request and before either handle's
-- fragmentation. Failed graph checks are not sampling refusals.
theorem Plan.release (history : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    let c := p.link
    let f := SimulationVerify.profile c.src.val before probe early later
    GoldShared.Eventually fun support horizon =>
      ∃ s : SingleRelease.Space c.P, s.support = support ∧ s.blocks = horizon ∧
        GoldAdmissionBytes.Bound c before probe f history s ∧
        ∀ request, (p.assignment request).isSome → ∀ entropy file tail,
          let showAll := GoldAdmissionBytes.visible (A:=A) (B:=B) c
          let sim := SimulationBytes.distribution c.src.val s f.N 256 before (after c.src.val probe)
          let out := GoldAdmissionStream.observations entropy file before probe c
            (GoldOpenLaw.writer snap request) (GoldOpenLaw.reader snap) s tail
          LateMask.Close 1 (SimulationBytes.error history f 256)
            (out.map (Option.map showAll)) ((sim.map showAll).map some) := by
  obtain ⟨base,n,enough⟩ := GoldAdmissionStream.release before probe p.link history early later
  refine ⟨base,n,?_⟩
  intro support horizon sub room
  obtain ⟨space,a,b,bound,uniform⟩ := enough sub room
  refine ⟨space,a,b,bound,?_⟩
  intro request eligible
  obtain ⟨ws,ok⟩ := Option.isSome_iff_exists.mp eligible
  exact uniform _ _ _ (p.prepared ok)

#print axioms Plan.prepared
#print axioms Plan.release
end
end No.GoldOpenLaw

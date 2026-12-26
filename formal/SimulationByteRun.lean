import SimulationBytes
import SimulationVerify

/- Pointwise behavior for arbitrary tape contents. Indexed salts
   outside the disclosed rows never affect the answer. The background
   word prefix is determined by the distinct keys actually reached. -/
namespace No.SimulationBytes
open Encoding (Bytes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open SingleRelease (Source Observation)
open SimulationWords (labels stream)
open SimulationStep (reductions sites)
open SimulationIndexed (setup)
open SaltedBatch (Schedule)
open ProtectedOracle (parents)
open ProtectedPrefix (field outside)

variable {P : Record.Plan} {A B : Type} (c : Source P) (hash : Suite)
    (budget : Nat) (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (nonce : Bytes) (prior : ByteArray) (fields : Bytes)

private def Resolves (P : Record.Plan) {budget : Nat} (first : List Entry × B)
    (observe : ProtectedPrivacy.Observer (RawPrivacy.Result A) budget)
    (value : ByteArray → ByteArray → Observation B A) :=
    ∃ js : List Nat, js.length ≤ 7168 ∧ (∀ j ∈ js, j < sites P) ∧
      ∀ salt : ByteArray, ∃ q : Schedule.Reads (RawPrivacy.Result A) budget,
        (∀ other bg, (∀ j ∈ js, stream salt j = stream other j) →
          value bg other =
            (first,SimulationBackground.run q (stream bg))) ∧
        ∀ o, ∃ v oracle, (∀ b, v = some b → b.length ≤ 8*2^20) ∧
          q.run o = (observe v).run oracle

-- The choice of salt positions does not depend on the salts or the
-- answers that the continuation will encounter.
private theorem residual :
    let p := setup c hash nonce
    let first := before.run hash
    let observe := RawPrivacy.compile p P (after first) budget
    Resolves P first observe (fun bg salt => run c hash budget before after nonce prior bg salt fields) := by
  intro p first observe
  have stop : Resolves P first observe (fun bg _ =>
      (first,SimulationBackground.run (observe none) (stream bg))) := by
    exact ⟨[],by decide,by simp,fun _ =>
      ⟨observe none,fun _ _ _ => rfl,fun o => ⟨none,o,by simp,rfl⟩⟩⟩
  let ls := labels P prior
  let rs := (reductions (parents p) ls P).map Prod.fst
  let bits := rs[0]?.getD 0
  simp only [run,SimulationIndexed.run]
  cases field p P bits with
  | none => exact stop
  | some sel =>
    dsimp only
    split
    · exact stop
    · rename_i u hit
      let ok := ProtectedSetup.accepted p hit
      dsimp only [finish]
      cases SimulationFields.run c.limits ok fields with
      | none => exact stop
      | some t =>
        obtain ⟨js,count,live,same⟩ := SimulationWords.salts p
          (NativeMerkle.pin nonce).property c.limits observe ls ok rs t
        refine ⟨js,count,live,fun salt => ⟨_,?_,SimulationBranch.requestsAt_observed p
          (NativeMerkle.pin nonce).property c.limits observe ls ok rs (labels P salt) t⟩⟩
        intro other bg eq
        exact congrArg (fun q => (first,SimulationBackground.run q (stream bg)))
          (same salt other eq).symm

theorem access :
    ∃ js : List Nat, js.length ≤ 7168 ∧ (∀ j ∈ js, j < sites P) ∧
      ∀ salt bg : ByteArray, ∃ k ≤ budget, ∀ other later,
        (∀ j ∈ js, stream salt j = stream other j) →
        (∀ j < k, stream bg j = stream later j) →
        run c hash budget before after nonce prior bg salt fields =
          run c hash budget before after nonce prior later other fields := by
  obtain ⟨js,count,live,step⟩ := residual c hash budget before after nonce prior fields
  refine ⟨js,count,live,?_⟩
  intro salt bg
  obtain ⟨q,eq,_⟩ := step salt
  dsimp only at eq
  obtain ⟨a,b⟩ := SimulationBackground.work q (stream bg)
  refine ⟨_,Nat.le_trans a b,?_⟩
  intro other later same agree
  rw [eq salt bg (fun _ _ => rfl),eq other later same,SimulationBackground.run,
    SimulationBackground.run,SimulationBackground.prefix_eq _ _ _ agree]

variable {hash before after}

theorem observed (f : RawManifest.Profile before after) (xof : NativeJoint.Xof hash)
    (bg salt : ByteArray) :
    let out := run c hash f.N before after nonce prior bg salt fields
    out.1 = before.run hash ∧ (∀ b, out.2.1 = some b → b.length ≤ 8*2^20) ∧
      ∃ h, NativeJoint.Xof h ∧ out.2.2 = (after out.1 out.2.1).run h := by
  obtain ⟨_,_,_,step⟩ := residual c hash f.N before after nonce prior fields
  obtain ⟨q,eq,seen⟩ := step salt
  dsimp only at eq
  obtain ⟨o,realized⟩ := SimulationBackground.realized q (stream bg)
  obtain ⟨v,oracle,short,reply⟩ := seen o
  let p := setup c hash nonce
  have bounded := f.bounded xof p P xof
  rw [eq salt bg (fun _ _ => rfl),realized,reply,
    RawPrivacy.compiled p P _ _ xof bounded short]
  exact ⟨rfl,short,_,ProtectedOverlay.xof _ _ _ _ oracle xof,rfl⟩

variable (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)

-- On the continuation's suite, acceptance is the reader's actual
-- verdict, including the false result on a refusal.
theorem verdict (f : RawManifest.Profile before (SimulationVerify.after c probe))
    (xof : NativeJoint.Xof hash) (bg salt : ByteArray) :
    let out := run c hash f.N before (SimulationVerify.after c probe) nonce prior bg salt fields
    ∃ h, NativeJoint.Xof h ∧ out.2.2 = (SimulationVerify.after c probe out.1 out.2.1).run h ∧
      SimulationVerify.accepted out =
        (out.2.1.map (GoldCRTReader.verify h c.fuel .padded c.text)).getD false := by
  intro out
  obtain ⟨_,_,h,ok,same⟩ := observed c nonce prior fields f xof bg salt
  refine ⟨h,ok,same,?_⟩
  change out.2.2.2.2 = _
  rw [show out.2.2 = _ from same]
  exact congrArg Prod.snd (SimulationVerify.verdict c probe ok out.1 out.2.1)

#print axioms access
#print axioms observed
#print axioms verdict
end No.SimulationBytes

import SimulationDemand

/- Public execution needs a source, a suite, one nonce and accessors
   for independent words. The XOF law appears only when comparing the
   resulting action with the proof-indexed demand model. The caller
   supplies a 32-byte nonce and a budget for protected observer reads.
   The model assumes uniform draws separately. These equalities do
   not certify the linked BLAKE3 and SHAKE256 implementations. -/
namespace No.SimulationIndexed
open NativeCalls (Program Entry)
open NativeFri (Suite)
open Encoding (Bytes)
open SingleRelease (Source Observation Index)
open SimulationRelease (Selected)
open SimulationStep (reductions table words)
open SaltedBatch (Word Salts)
open ProtectedPrefix (Prefix field outside)
open ProtectedSetup (script)
open ProtectedOracle (parents)

variable {P : Record.Plan} {A B : Type}

inductive Request (I : Type) (input : I → Type) (A : Type) where
  | done (result : A)
  | draw (s : I) (fallback : Unit → A) (send : Salts → input s → A)

abbrev Action (c : Source P) (A : Type) := Request (Selected P)
  (fun s => SimulationTape.Tape (script c.limits s.2.property)) A

noncomputable def Action.law {c : Source P} : Action c A → List A
  | .done result => [result]
  | .draw s _ send => (words P).flatMap fun salt =>
    (SimulationTape.population (script c.limits s.2.property)).map (send (table P salt))

def setup (c : Source P) (h : Suite) (b : Bytes) : Prefix :=
  ⟨h,c.fuel,c.text,(NativeMerkle.pin b).val⟩

variable (c : Source P) (h : Suite) (b : Bytes)

def run (budget : Nat) (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (labels : Salts) (bg : Nat → Word) : Action c (Observation B A) :=
  let p := setup c h b
  let first := before.run h
  let observe := RawPrivacy.compile p P (after first) budget
  let reply := fun reads => (first,SimulationBackground.run reads bg)
  let fallback := fun _ : Unit => reply (observe none)
  let roots := (reductions (parents p) labels P).map Prod.fst
  let bits := roots[0]?.getD 0
  match field p P bits with
  | none => .done (fallback ())
  | some sel =>
    match hit : outside p P sel bits (roots[1]?.getD 0) (roots[2]?.getD 0) with
    | none => .done (fallback ())
    | some _ =>
      let ok := ProtectedSetup.accepted p hit
      .draw ⟨_,_,ok⟩ fallback fun salt t =>
        reply (SimulationBranch.requestsAt p (NativeMerkle.pin b).property c.limits
          observe labels ok roots salt t)

-- A complete conditional tape uses the indexed accessors. The fallback
-- is needed only for a shortage in the byte-driven sampler.
def Action.onTape {c : Source P} {p : Prefix} (d : OrdinaryPrivacy.Setup p P) :
    Action c A → SimulationRelease.Action d A
  | .done x => .done x
  | .draw s _ send => .draw s fun salt => send (table P salt)

theorem Action.onTape_law {c : Source P} {p : Prefix} (d : OrdinaryPrivacy.Setup p P)
    (a : Action c A) : (a.onTape d).law = a.law := by
  cases a <;> rfl

-- Prove the comparison for every suite satisfying the law, before
-- specializing to the finite tape experiment.
theorem run_onTape (law : NativeJoint.Xof h) (budget : Nat)
    (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (labels : List Word) (bg : Nat → Word) :
    let d : OrdinaryPrivacy.Setup (setup c h b) P :=
      ⟨⟨c.parsed,c.supported,c.zero,c.limits⟩,(NativeMerkle.pin b).property,law⟩
    (run c h b budget before after (table P labels) bg).onTape d =
      SimulationDemand.run d budget before after (labels,bg) := by
  intro d
  let p := setup c h b
  let rs := (reductions (parents p) (table P labels) P).map Prod.fst
  simp only [run,SimulationDemand.run,SimulationDemand.prepare,
    SimulationDemand.requests,SimulationDemand.branch]
  cases field p P (rs[0]?.getD 0) with
  | none => rfl
  | some sel =>
    dsimp only
    split <;> split
    · rfl
    · rename_i miss _ hit
      cases miss.symm.trans hit
    · rename_i _ hit miss
      cases hit.symm.trans miss
    · rename_i _ hit _ also
      cases Option.some.inj (hit.symm.trans also)
      rfl

theorem run_fixed (law : NativeJoint.Xof h) (budget : Nat)
    (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (labels : List Word) (bg : Nat → Word) :
    let d : OrdinaryPrivacy.Setup (setup c h b) P :=
      ⟨⟨c.parsed,c.supported,c.zero,c.limits⟩,(NativeMerkle.pin b).property,law⟩
    (run c h b budget before after (table P labels) bg).law =
      (SimulationDemand.run d budget before after (labels,bg)).law := by
  intro d
  rw [← Action.onTape_law d,run_onTape c h b law]

theorem run_eq (c : Source P) (i : Index) (budget : Nat)
    (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (labels : List Word) (bg : Nat → Word) :
    (run c (NativeWorld.hashes i.1) i.2 budget before after (table P labels) bg).law =
      (SimulationDemand.run (c.setup i) budget before after (labels,bg)).law :=
  run_fixed c _ i.2 (NativeWorld.xof i.1) budget before after labels bg

#print axioms run_onTape
#print axioms run_fixed
#print axioms run_eq
end No.SimulationIndexed

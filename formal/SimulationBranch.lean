import SimulationStep
import OrdinaryPrivacy
import SimulationMasks

/- A public per-tape continuation. Both Merkle rows and the adaptive
   leaf oracle use the exact addresses chosen by the vector folds. An
   empty frame still runs the observer. Only laws enumerate tapes. -/
namespace No.SimulationBranch
open ProtectedPrefix ProtectedSetup
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch (Salts Word)
open SaltedBatch.Schedule (Roots)
open SimulationStep (trees table packets words)
open ProtectedOracle (parents)

variable {P : Record.Plan} {p : Prefix} (d : OrdinaryPrivacy.Setup p P)
  {A : Type} {n : Nat} (observe : ProtectedPrivacy.Observer A n)
  (labels : Salts) (bg : SaltedOracle.Oracle) {sel : Selection}
  {u : Field sel} (ok : Chosen P sel u)

private def discloseWith (roots : Roots) (salt : Salts)
    (x : AdaptiveMerkle.Reference (script d.plan.limits ok)) (i : FriEnvelope.Input sel) : A :=
  let pass := SimulationVector.drive p P sel u roots i
  let o := SimulationDrive.sample d.plan.limits ok x pass
  let ids := pass.ids P sel
  let batch := (trees P).select (ProtectedBatch.choice (height P) (gold P) ids.1 ids.2)
  let codec := ProtectedBatch.codec sel ((layout P).latePoint sel) (layout P).earlyPoint
  let read := ScalarView.Script.readWith codec o
  let parts := packets (parents p) labels batch roots salt read
  let frame := pass.emit p P sel roots parts
  let shape := OrdinaryPrivacy.shape d sel
  let oracle := batch.ideal ⟨salt,labels,FramedReads.shift shape bg,parents p⟩ read
  (FramedReads.wrap shape bg observe frame).run oracle

def disclose (roots : Roots) (salt : Salts)
    (x : AdaptiveMerkle.Reference (script d.plan.limits ok)) : A :=
  discloseWith d observe labels bg ok roots salt x (SimulationDrive.inputs d.plan.limits ok x)

def one (roots : Roots) (salt : List Word)
    (t : SimulationTape.Tape (script d.plan.limits ok)) : A :=
  let (x,i) := SimulationMasks.prepare p d.plan.limits ok t
  discloseWith d observe labels bg ok roots (table P salt) x i

theorem one_eq (roots : Roots) (salt : List Word)
    (t : SimulationTape.Tape (script d.plan.limits ok)) :
    one d observe labels bg ok roots salt t =
      disclose d observe labels bg ok roots (table P salt)
        (SimulationTape.decode (script d.plan.limits ok) t) := by
  rw [one,SimulationMasks.prepare_eq]
  rfl

noncomputable def law := (words P).flatMap fun salt =>
  (SimulationTape.population (script d.plan.limits ok)).map
    (one d observe labels bg ok ((trees P).roots labels (parents p)) salt)

theorem disclose_eq (salt : Salts) (x : AdaptiveMerkle.Reference (script d.plan.limits ok)) :
    let shape := OrdinaryPrivacy.shape d sel
    let obs := FramedReads.wrap shape bg observe
    let c := (ProtectedPrivacy.runWith p d.plan.limits ok obs).c
    let roots := (trees P).roots labels (parents p)
    let o := AdaptiveMerkle.simulate c.p c.policy c.early c.ask roots x
    disclose d observe labels bg ok roots salt x =
      ((trees P).select (c.openings.pick roots o)).simulator
        ⟨salt,labels,FramedReads.shift shape bg,parents p⟩
        (ScalarView.Script.read c.codec o) (c.see roots) o := by
  dsimp only
  rw [ProtectedPrivacy.simulatedWith p d.plan.limits ok]
  unfold disclose discloseWith
  dsimp only
  simp only [SimulationDrive.emit_eq,SimulationDrive.ids_eq,SimulationDrive.sample_eq,
    ScalarView.Script.readWith_eq]
  let roots := (trees P).roots labels (parents p)
  let o := SimulationStep.observation p d.plan.limits ok roots x
  let ids := (ProtectedWeights.streams p P sel u).ids roots o
  let batch := (trees P).select (ProtectedBatch.choice (height P) (gold P) ids.1 ids.2)
  let codec := ProtectedBatch.codec sel ((layout P).latePoint sel) (layout P).earlyPoint
  let read := ScalarView.Script.read codec o
  have eq := SimulationStep.packets_eq (parents p) labels batch salt read
    (FramedReads.shift (OrdinaryPrivacy.shape d sel) bg)
  let shape := OrdinaryPrivacy.shape d sel
  let oracle := batch.ideal ⟨salt,labels,FramedReads.shift shape bg,parents p⟩ read
  exact congrArg (fun parts =>
    (FramedReads.wrap shape bg observe (ProtectedWeights.bytes p P sel u roots o parts)).run oracle) eq

theorem branch_perm :
    (law d observe labels bg ok).Perm (OrdinaryPrivacy.branchModel d observe labels bg ok) := by
  let a := script d.plan.limits ok
  have perm := SimulationTape.exact a
  simp only [law,OrdinaryPrivacy.branchModel,ProtectedBranch.Config.model,
    SaltedBatch.Schedule.branchModel,SaltedBatch.Schedule.adaptive_model,
    SaltedBatch.Schedule.branchCoins,FrameView.withMask]
  rw [← SimulationStep.tables]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply GoldView.Script.groups
  intro salt _
  apply List.Perm.trans _ (perm.map _)
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro t _
  rw [one_eq]
  exact disclose_eq d observe labels bg ok (table P salt) (SimulationTape.decode a t)

#print axioms one_eq
#print axioms disclose_eq
#print axioms branch_perm
end No.SimulationBranch

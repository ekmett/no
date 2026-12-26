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
open SaltedBatch (Salts Word Schedule Parents)
open OrdinaryPrivacy (queries)
open SaltedBatch.Schedule (Roots)
open SimulationStep (trees table packets words)
open ProtectedOracle (parents)

variable {P : Record.Plan} {p : Prefix} (d : OrdinaryPrivacy.Setup p P)
  {A : Type} {n : Nat} (observe : ProtectedPrivacy.Observer A n)
  (labels : Salts) (bg : SaltedOracle.Oracle) {sel : Selection}
  {u : Field sel} (ok : Chosen P sel u)

-- Resolve disclosed leaf cells immediately. Every remaining request
-- keeps its original key and branches on the background reply.
private def localize (s : Schedule) (salts labels : Salts) (row : SaltedBatch.Rows) :
    {i j : Nat} → Schedule.Reads A i → i ≤ j → Schedule.Reads A j
  | _, _, .done x, _ => .done x
  | _+1, _+1, .ask k next, le =>
    if s.live k.site ∧ s.shown k.site ∧ k.salt = salts k.site ∧ k.row = row k.site then
      localize s salts labels row (next (labels k.site)) (Nat.le_trans (Nat.le_succ _) le)
    else .ask k fun w => localize s salts labels row (next w) (Nat.le_of_succ_le_succ le)

private theorem localize_run (s : Schedule) (salts labels : Salts) (node : Parents)
    (row : SaltedBatch.Rows) {i j : Nat} (q : Schedule.Reads A i) (le : i ≤ j) :
    (localize s salts labels row q le).run bg =
      q.run (s.ideal ⟨salts,labels,bg,node⟩ row) := by
  induction q generalizing j with
  | done => rw [localize,Schedule.Reads.run,Schedule.Reads.run]
  | ask k next ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [localize,Schedule.Reads.run]
      split
      · rename_i hit
        rw [Schedule.ideal,if_pos hit]
        exact ih _ _
      · rename_i miss
        rw [Schedule.Reads.run,Schedule.ideal,if_neg miss]
        exact ih _ _

private theorem localize_subset (s : Schedule) (salts labels : Salts)
    (row : SaltedBatch.Rows) {i j : Nat} (q : Schedule.Reads A i) (le : i ≤ j) :
    queries (localize s salts labels row q le) ⊆ queries q := by
  induction q generalizing j with
  | done => simp [localize,queries]
  | ask k next ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [localize,queries]
      split
      · intro a mem
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨_,List.mem_ofFn.mpr ⟨labels k.site,rfl⟩,ih _ _ mem⟩)
      · rw [queries]
        apply List.cons_subset_cons
        intro a mem
        obtain ⟨w,h,m⟩ := List.mem_flatMap.mp mem
        exact List.mem_flatMap.mpr ⟨w,h,ih _ _ m⟩

private def disclosure (roots : Roots) (salt : Salts)
    (x : AdaptiveMerkle.Reference (script d.plan.limits ok)) (i : FriEnvelope.Input sel) :
    Schedule × SaltedBatch.Rows × Option Encoding.Bytes :=
  let pass := SimulationVector.drive p P sel u roots i
  let o := SimulationDrive.sample d.plan.limits ok x pass
  let ids := pass.ids P sel
  let batch := (trees P).select (ProtectedBatch.choice (height P) (gold P) ids.1 ids.2)
  let codec := ProtectedBatch.codec sel ((layout P).latePoint sel) (layout P).earlyPoint
  let read := ScalarView.Script.readWith codec o
  let parts := packets (parents p) labels batch roots salt read
  let frame := pass.emit p P sel roots parts
  (batch,read,frame)

private def discloseWith (roots : Roots) (salt : Salts)
    (x : AdaptiveMerkle.Reference (script d.plan.limits ok)) (i : FriEnvelope.Input sel) : A :=
  let (batch,read,frame) := disclosure d labels ok roots salt x i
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

-- The background oracle is absent here. Local answers depend only on
-- the sampled tape, the opened salts and the fixed labels.
def requests (roots : Roots) (salt : List Word)
    (t : SimulationTape.Tape (script d.plan.limits ok)) : Schedule.Reads A n :=
  let (x,i) := SimulationMasks.prepare p d.plan.limits ok t
  let salts := table P salt
  let (batch,read,frame) := disclosure d labels ok roots salts x i
  localize batch salts labels (FramedReads.frame (OrdinaryPrivacy.shape d sel) read)
    (observe frame) (Nat.le_refl _)

theorem requests_run (roots : Roots) (salt : List Word)
    (t : SimulationTape.Tape (script d.plan.limits ok)) :
    (requests d observe labels ok roots salt t).run bg = one d observe labels bg ok roots salt t := by
  simp only [requests,one,discloseWith,FramedReads.wrap_run,FramedReads.ideal]
  exact localize_run bg _ _ _ (parents p) _ _ _

theorem requests_subset (roots : Roots) (salt : List Word)
    (t : SimulationTape.Tape (script d.plan.limits ok)) :
    ∃ v : Option Encoding.Bytes, (∀ b, v = some b → b.length ≤ 8*2^20) ∧
      queries (requests d observe labels ok roots salt t) ⊆ queries (observe v) := by
  simp only [requests,SimulationMasks.prepare_eq]
  refine ⟨_,?_,localize_subset _ _ _ _ _ _⟩
  intro b issued
  simp only [disclosure,SimulationDrive.emit_eq] at issued
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,parsed⟩ := ProtectedWeights.revealed _ _ _ _ _ _ issued
  exact (GoldProtocol.canonical parsed).2.1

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
  unfold disclose discloseWith disclosure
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

#print axioms requests_run
#print axioms requests_subset
#print axioms one_eq
#print axioms disclose_eq
#print axioms branch_perm
end No.SimulationBranch

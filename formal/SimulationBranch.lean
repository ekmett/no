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

-- Both renderers use the same row addresses, packets and framing.
private def disclosure (p : Prefix) (labels : Salts)
    {sel : Selection} (roots : Roots) (salt : Salts)
    (pass : SimulationVector.Pass P sel)
    (o : ScalarView.Script.Observation sel Goldilocks.F GoldCubic.E) :
    Schedule × SaltedBatch.Rows × Option Encoding.Bytes :=
  let ids := pass.ids P sel
  let batch := (trees P).select (ProtectedBatch.choice (height P) (gold P) ids.1 ids.2)
  let codec := ProtectedBatch.codec sel ((layout P).latePoint sel) (layout P).earlyPoint
  let read := ScalarView.Script.readWith codec o
  let parts := packets (parents p) labels batch roots salt read
  let frame := pass.emit p P sel roots parts
  (batch,read,frame)

private def discloseWith (roots : Roots) (salt : Salts)
    (x : AdaptiveMerkle.Reference (script d.plan.limits ok)) (i : FriEnvelope.Input sel) : A :=
  let pass := SimulationVector.drive p P sel u roots i
  let o := SimulationDrive.sample d.plan.limits ok x pass
  let (batch,read,frame) := disclosure p labels roots salt pass o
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

-- Render the rows and observer requests from one completed pass.
-- The ordinary and metered interpreters share this continuation.
def renderRows (p : Prefix) (nonce : p.nonce.length = 32) (lim : Limits P)
    (observe : ProtectedPrivacy.Observer A n) (labels : Salts)
    {sel : Selection} (roots : Roots) (salt : Salts)
    (pass : SimulationVector.Pass P sel)
    (o : ScalarView.Script.Observation sel Goldilocks.F GoldCubic.E) : Schedule.Reads A n :=
  let (batch,read,frame) := disclosure p labels roots salt pass o
  localize batch salt labels (FramedReads.frame (GoldEnvelope.geometry p sel nonce lim) read)
    (observe frame) (Nat.le_refl _)

def render (p : Prefix) (nonce : p.nonce.length = 32) (lim : Limits P)
    (observe : ProtectedPrivacy.Observer A n) (labels : Salts)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u) (roots : Roots) (salt : Salts)
    (x : AdaptiveMerkle.Reference (script lim ok)) (pass : SimulationVector.Pass P sel) :
    Schedule.Reads A n :=
  renderRows p nonce lim observe labels roots salt pass (SimulationDrive.sample lim ok x pass)

theorem renderRows_eq (p : Prefix) (nonce : p.nonce.length = 32) (lim : Limits P)
    (observe : ProtectedPrivacy.Observer A n) (labels : Salts)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u) (roots : Roots) (salt : Salts)
    (x : AdaptiveMerkle.Reference (script lim ok)) (pass : SimulationVector.Pass P sel) :
    renderRows p nonce lim observe labels roots salt pass (SimulationDrive.sample lim ok x pass) =
      render p nonce lim observe labels ok roots salt x pass := rfl

-- The background oracle is absent here. Local answers depend only on
-- the sampled tape, the opened salts and the fixed labels.
def requestsAt (p : Prefix) (nonce : p.nonce.length = 32) (lim : Limits P)
    (observe : ProtectedPrivacy.Observer A n) (labels : Salts)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u) (roots : Roots) (salt : Salts)
    (t : SimulationTape.Tape (script lim ok)) : Schedule.Reads A n :=
  let (x,i) := SimulationMasks.prepare p lim ok t
  render p nonce lim observe labels ok roots salt x (SimulationVector.drive p P sel u roots i)

def requests (roots : Roots) (salt : List Word)
    (t : SimulationTape.Tape (script d.plan.limits ok)) : Schedule.Reads A n :=
  requestsAt p d.nonce d.plan.limits observe labels ok roots (table P salt) t

-- The salt used to resolve a later query is the same one used for
-- that row's packet. Neither path needs salts at any other site.
private theorem localize_congr (s : Schedule) {left right : Salts} (row : SaltedBatch.Rows)
    (same : ∀ a, s.live a → s.shown a → left a = right a)
    {i j : Nat} (q : Schedule.Reads A i) (le : i ≤ j) :
    localize s left labels row q le = localize s right labels row q le := by
  induction q generalizing j with
  | done => rw [localize,localize]
  | ask k next ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [localize,localize]
      split <;> split
      · exact ih _ _
      · rename_i hit miss
        obtain ⟨live,shown,salt,value⟩ := hit
        exact (miss ⟨live,shown,salt.trans (same _ live shown),value⟩).elim
      · rename_i miss hit
        obtain ⟨live,shown,salt,value⟩ := hit
        exact (miss ⟨live,shown,salt.trans (same _ live shown).symm,value⟩).elim
      · apply congrArg (Schedule.Reads.ask k)
        funext w
        exact ih w _

private theorem packets_congr (s : Schedule) (node : Parents) (roots : Roots)
    {left right : Salts} (row : SaltedBatch.Rows)
    (same : ∀ a, s.live a → s.shown a → left a = right a) :
    packets node labels s roots left row = packets node labels s roots right row := by
  unfold packets
  apply List.map_congr_left
  rintro ⟨tag,digest⟩ pair
  have active := (List.of_mem_zip pair).1
  have payload : ((Merkle.Batch.ordered (s.ids tag)).flatMap fun i =>
      word (left (tag,i)) ++ row (tag,i)) =
      ((Merkle.Batch.ordered (s.ids tag)).flatMap fun i =>
      word (right (tag,i)) ++ row (tag,i)) := by
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    have shown := Merkle.Batch.mem_ordered.mp hi
    rw [same (tag,i) ⟨active,s.bounded tag active i shown⟩ shown]
  simp only [payload]

theorem requestsAt_congr (p : Prefix) (nonce : p.nonce.length = 32) (lim : Limits P)
    (observe : ProtectedPrivacy.Observer A n) (labels : Salts)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u) (roots : Roots)
    (t : SimulationTape.Tape (script lim ok)) {left right : Salts}
    (same : let i := (SimulationMasks.prepare p lim ok t).2
            let ids := (SimulationVector.drive p P sel u roots i).ids P sel
            let batch := (trees P).select (ProtectedBatch.choice (height P) (gold P) ids.1 ids.2)
            ∀ a, batch.live a → batch.shown a → left a = right a) :
    requestsAt p nonce lim observe labels ok roots left t =
      requestsAt p nonce lim observe labels ok roots right t := by
  unfold requestsAt render renderRows disclosure
  dsimp only at same ⊢
  rw [packets_congr labels _ _ _ _ same]
  exact localize_congr labels _ _ same _ _

theorem requests_run (roots : Roots) (salt : List Word)
    (t : SimulationTape.Tape (script d.plan.limits ok)) :
    (requests d observe labels ok roots salt t).run bg = one d observe labels bg ok roots salt t := by
  simp only [requests,requestsAt,render,renderRows,one,discloseWith,FramedReads.wrap_run,FramedReads.ideal]
  exact localize_run bg _ _ _ (parents p) _ _ _

private theorem requestsAt_facts (p : Prefix) (nonce : p.nonce.length = 32) (lim : Limits P)
    (observe : ProtectedPrivacy.Observer A n) (labels : Salts)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u) (roots : Roots) (salt : Salts)
    (t : SimulationTape.Tape (script lim ok)) :
    let q := requestsAt p nonce lim observe labels ok roots salt t
    ∃ v : Option Encoding.Bytes, (∀ b, v = some b → b.length ≤ 8*2^20) ∧
      queries q ⊆ queries (observe v) ∧ ∀ bg, ∃ o, q.run bg = (observe v).run o := by
  simp only [requestsAt,render,renderRows,SimulationMasks.prepare_eq]
  refine ⟨_,?_,localize_subset _ _ _ _ _ _,fun bg => ⟨_,localize_run bg _ _ _ (parents p) _ _ _⟩⟩
  intro b issued
  simp only [disclosure,SimulationDrive.emit_eq] at issued
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,parsed⟩ := ProtectedWeights.revealed _ _ _ _ _ _ issued
  exact (GoldProtocol.canonical parsed).2.1

theorem requestsAt_observed (p : Prefix) (nonce : p.nonce.length = 32) (lim : Limits P)
    (observe : ProtectedPrivacy.Observer A n) (labels : Salts)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u) (roots : Roots) (salt : Salts)
    (t : SimulationTape.Tape (script lim ok)) (bg : SaltedOracle.Oracle) :
    ∃ v o, (∀ b, v = some b → b.length ≤ 8*2^20) ∧
      (requestsAt p nonce lim observe labels ok roots salt t).run bg = (observe v).run o := by
  obtain ⟨v,len,_,all⟩ := requestsAt_facts p nonce lim observe labels ok roots salt t
  obtain ⟨o,eq⟩ := all bg
  exact ⟨v,o,len,eq⟩

theorem requests_subset (roots : Roots) (salt : List Word)
    (t : SimulationTape.Tape (script d.plan.limits ok)) :
    ∃ v : Option Encoding.Bytes, (∀ b, v = some b → b.length ≤ 8*2^20) ∧
      queries (requests d observe labels ok roots salt t) ⊆ queries (observe v) := by
  obtain ⟨v,len,sub,_⟩ :=
    requestsAt_facts p d.nonce d.plan.limits observe labels ok roots (table P salt) t
  exact ⟨v,len,sub⟩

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

#print axioms requestsAt_congr
#print axioms requests_run
#print axioms requestsAt_observed
#print axioms requests_subset
#print axioms one_eq
#print axioms disclose_eq
#print axioms branch_perm
#print axioms renderRows_eq
end No.SimulationBranch

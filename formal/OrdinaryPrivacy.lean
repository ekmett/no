import ProtectedTapes
import FramedReads
import ProtectedCounts
import ProtectedOrdinary
import ProtectedAbort
import ProverBytes

/- Fix a public plan and nonce. The witness is checked on the compiled
   plan. The common tape is sampled before the independent salt tape or
   the finite leaf oracle. No outcome, including failure, is discarded. -/
namespace No.OrdinaryPrivacy
open ProtectedPrefix Encoding
open ProtectedCausal (base Tape)
open ProtectedOracle (parents Instance)
open SaltedBatch (Salts Key Coins)
open SaltedOracle (Oracle)
open ProtectedPrivacy (Observer)
open ProtectedSetup (Limits Chosen)
open GoldView.Script (groups)
open ProverBytes.Draw (copiesOf)
noncomputable section
set_option exponentiation.threshold 520

structure Setup (p : Prefix) (P : Record.Plan) where
  plan : GoldEnvelope.Public p P
  nonce : p.nonce.length = 32
  xof : NativeJoint.Xof p.hash

structure RecordInput (P : Record.Plan) where
  r : Rows.Witness (MaskedSound.layout P)
  checked : Record.check (Compare.compile P) r.inputs = true

variable {P : Record.Plan} {p : Prefix} (d : Setup p P) (w : RecordInput P)
    {A : Type} {n : Nat} (observe : Observer A n) (ts : List (Tape P)) (ks : List Key)

def prior (t : Tape P) (u : Salts) : Instance p P :=
  ⟨d.plan,d.nonce,d.xof,w.r,w.checked,t,u⟩

def event (v : Option Bytes × Oracle) := (observe v.1).run v.2

-- The ordinary oracle is the second component. The first component of
-- its finite pool is an unused independent copy of the leaf labels.
def ordinary :=
  ts.flatMap fun t => (base P).independent.flatMap fun salts =>
    (SaltedOracle.population (base P) ks).map fun world =>
      event observe ((prior d w t salts).direct world)

def fiber (world : SaltedOracle.Tape) :=
  ts.flatMap fun t => (base P).independent.map fun salts =>
    event observe ((prior d w t salts).publish world)

def Covers :=
  ∀ t ∈ ts, ∀ u ∈ (base P).independent,
    SaltedOracle.Covers (base P) ks u (prior d w t u).rows

private theorem swap {U V : Type} (us : List U) (vs : List V) (f : U → V → List A) :
    (us.flatMap fun u => vs.flatMap (f u)).Perm
      (vs.flatMap fun v => us.flatMap (fun u => f u v)) := by
  have h := (MaskedView.swap us vs f).flatten
  simpa only [List.flatMap_def,List.flatten_flatten,List.map_map,Function.comp_def] using h

theorem reorder (nd : ks.Nodup) (covers : Covers d w ts ks) :
    (ordinary d w observe ts ks).Perm
      ((SaltedOracle.population (base P) ks).flatMap (fiber d w observe ts)) := by
  let pool := SaltedOracle.population (base P) ks
  let run := fun t u world => event observe ((prior d w t u).publish world)
  apply List.Perm.trans _ (swap ts pool (fun t a => (base P).independent.map fun u => run t u a))
  apply groups
  intro t ht
  apply List.Perm.trans _ (MaskedView.swap (base P).independent pool (run t))
  apply groups
  intro u hu
  have eq := (prior d w t u).joint nd (covers t ht u hu)
  simpa only [List.map_map,Function.comp_def] using (eq.symm.map (event observe))

theorem fiber_length (world : SaltedOracle.Tape) :
    (fiber d w observe ts world).length = ts.length * (base P).independent.length := by
  simp [fiber,List.length_flatMap,List.map_const',List.sum_replicate_nat]

-- The existing branch argument uses a second unused salt tape to
-- justify deferred choices. Factor out exactly this many copies.
variable {X V : Type} (s : SaltedBatch.Schedule)
  (labels : Salts) (bg : Oracle) (node : SaltedBatch.Parents)
  (rows : X → SaltedBatch.Rows) (view : SaltedBatch.Schedule.Roots → X → V)
  (see : SaltedBatch.Schedule.Roots → SaltedBatch.Schedule.Observer V A n)
  (pick : SaltedBatch.Schedule.Roots → V → s.Choice)

private def once (x : X) (u : Salts) :=
  let c := Coins.mk u labels bg node
  let rs := s.roots labels node
  let v := view rs x
  let t := s.select (pick rs v)
  t.actual c (rows x) u (see rs) v

private theorem branch_perm (xs : List X) :
    (s.branchReal labels bg node xs rows view see pick).Perm
      (copiesOf s.independent.length (xs.flatMap fun x =>
        s.independent.map (once s labels bg node rows view see pick x))) := by
  let grid := xs.flatMap fun x => s.independent.map (x,·)
  have perm := MaskedView.swap grid s.independent
    (fun x _ => once s labels bg node rows view see pick x.1 x.2)
  rw [show ∀ ys : List A, (s.independent.flatMap fun _ => ys) =
      copiesOf s.independent.length ys by intro; simp [copiesOf,List.flatMap_def,List.map_const']]
    at perm
  simp only [grid,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def] at perm
  simp only [SaltedBatch.Schedule.branchReal,SaltedBatch.Schedule.commit_eq]
  exact perm

private theorem packets {s : SaltedBatch.Schedule}
    (c : Coins) (row : SaltedBatch.Rows) (salt : Salts) (other : Oracle) :
    s.packets c row salt = s.packets {c with background := other} row salt := by
  rw [s.packets_eq _ _ row _ (fun _ _ _ => rfl),s.packets_eq _ _ row _ (fun _ _ _ => rfl)]
  rfl

open ProtectedPrivacy (runWith run)
open ProtectedCounts (lift_copies diagonal close_copies)
open NativeProjection (Selection)
open LinkedComplete (Field)

abbrev atRoots (p : Prefix) (P : Record.Plan) (labels : Salts) :=
  (base P).roots labels (parents p)

def select (p : Prefix) (P : Record.Plan) (labels : Salts) :=
  field p P ((atRoots p P labels)[0]?.getD 0)

def point (p : Prefix) (P : Record.Plan) (labels : Salts) (sel : Selection) :=
  let rs := atRoots p P labels
  outside p P sel (rs[0]?.getD 0) (rs[1]?.getD 0) (rs[2]?.getD 0)

variable {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

abbrev shape (sel : Selection) := GoldEnvelope.geometry p sel d.nonce d.plan.limits

def branch (x : (ProtectedSetup.script d.plan.limits ok).Input) (salt : Salts) :=
  let a := (runWith p d.plan.limits ok (FramedReads.wrap (shape d sel) bg observe)).c
  let valid := RetainedRecord.valid d.plan.parsed
  once (base P) labels (FramedReads.shift (shape d sel) bg) (parents p)
    (a.p.committed (a.witness w.r valid) (a.data w.r) a.codec)
    (AdaptiveMerkle.emit a.p a.policy a.early a.ask (a.witness w.r valid) (a.data w.r))
    a.see a.openings.pick x salt

private theorem covered (choose : select p P labels = some sel)
    (outside : point p P labels sel = some u) (tape : Tape P) (salt : Salts) :
    let a := run p d.plan.limits ok
    let valid := RetainedRecord.valid d.plan.parsed
    let row := a.rows w.r valid (tape.input d.plan.limits ok)
    ∀ i, (base P).live i → (prior d w tape salt).rows labels i =
      FramedReads.frame (shape d sel) row i := by
  intro a valid row
  rintro ⟨tag,i⟩ live
  have tagOk : tag ∈ ProtectedBatch.tags := live.1
  obtain ⟨tree,_,rfl⟩ := List.mem_map.mp (ProtectedWire.tags.symm ▸ tagOk :
    tag ∈ ProtectedWire.order.map SaltedMerkle.Tree.tag)
  rw [FramedReads.frame_at]
  exact ProtectedCausal.selected p d.plan.limits d.nonce w.r valid tape (parents p)
    labels ok choose outside tree i

-- In a successful selector branch the native header is now fixed.
-- Adapt external queries to the row codec before using its privacy law.
theorem active (choose : select p P labels = some sel)
    (outside : point p P labels sel = some u) (tape : Tape P) (salt : Salts) :
    event observe ((prior d w tape salt).publish (labels,bg)) =
      branch d w observe labels bg ok (tape.input d.plan.limits ok) salt := by
  let i := prior d w tape salt
  let a := run p d.plan.limits ok
  let x := tape.input d.plan.limits ok
  let rs := atRoots p P labels
  let oracle := (base P).real ⟨salt,labels,bg,parents p⟩ (i.rows labels) salt
  let z := a.c.witness w.r i.valid
  let data := a.c.data w.r
  let output := GoldHonest.output p d.plan.limits ok z data rs x
    ⟨salt,labels,oracle,parents p⟩
  have issue : i.issue labels oracle = output := by
    unfold Instance.issue
    unfold select at choose
    unfold point at outside
    unfold atRoots at choose outside
    simp only [choose,outside,Option.bind_eq_bind,Option.bind_some,dif_pos ok]
    rfl
  let v := AdaptiveMerkle.emit a.c.p a.c.policy a.c.early a.c.ask z data rs x
  let which := a.c.openings.pick rs v
  let row := a.rows w.r i.valid x
  change (observe (i.issue labels oracle)).run oracle = _
  rw [issue]
  refine Eq.trans (FramedReads.real (shape d sel) bg observe which salt labels
    (parents p) output row (i.rows labels)
    (covered d w labels ok choose outside tape salt)) ?_
  unfold output GoldHonest.output GoldHonest.packets
  simp only
  rw [packets _ _ _ (FramedReads.shift (shape d sel) bg)]
  rfl


def branchModel :=
  let a := (runWith p d.plan.limits ok (FramedReads.wrap (shape d sel) bg observe)).c
  a.model labels (FramedReads.shift (shape d sel) bg) (parents p)

private def source :=
  let a := (run p d.plan.limits ok).c
  a.p.inputs a.rand (LateMask.raw 3)

def Uniform :=
  0 < ts.length ∧ ∀ labels ∈ (base P).independent, ∀ sel, select p P labels = some sel →
    ∀ u : Field sel, ∀ ok : Chosen P sel u, ∃ m, 0 < m ∧
      (ts.map fun t => t.input d.plan.limits ok).Perm (copiesOf m (source d ok))

theorem active_close (balance : Uniform d ts) (mem : labels ∈ (base P).independent)
    (choose : select p P labels = some sel) (outside : point p P labels sel = some u) :
    LateMask.Close 1 (3*sel.field.q + 2^256*n) (fiber d w observe ts (labels,bg))
      (branchModel d observe labels bg ok) := by
  let a := (runWith p d.plan.limits ok (FramedReads.wrap (shape d sel) bg observe)).c
  let valid := RetainedRecord.valid d.plan.parsed
  let shifted := FramedReads.shift (shape d sel) bg
  let xs := source d ok
  let f := fun x => (base P).independent.map (branch d w observe labels bg ok x)
  have eq : (a.real w.r valid labels shifted (parents p)).Perm
      (copiesOf (base P).independent.length (xs.flatMap f)) :=
    branch_perm (base P) labels shifted (parents p)
      (a.p.committed (a.witness w.r valid) (a.data w.r) a.codec)
      (AdaptiveMerkle.emit a.p a.policy a.early a.ask (a.witness w.r valid) (a.data w.r))
      a.see a.openings.pick xs
  have near := (FrameView.permute
    (a.law w.r valid labels shifted (parents p) w.checked).symm eq).symm
  obtain ⟨_,pos,same⟩ := balance.2 labels mem sel choose u ok
  have proj := lift_copies f same
  rw [List.flatMap_map] at proj
  apply close_copies (diagonal near (base P).live_salts) pos
  apply List.Perm.trans _ proj
  apply groups
  intro t _
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro salt _
  exact active d w observe labels bg ok choose outside t salt


-- A failure to choose a field or point discloses no paths. The staged
-- oracle uses dummy rows for unreached sites, so include every site in
-- the hidden population. External reads still receive actual replies.
private theorem inactive (stop : ∀ tape salts oracle,
    (prior d w tape salts).issue labels oracle = none) :
    LateMask.Close 1 (2^256*n) (fiber d w observe ts (labels,bg))
      [(observe none).run bg] := by
  let ws := ts.map fun t => (prior d w t (fun _ => 0)).rows labels
  have same : fiber d w observe ts (labels,bg) =
      ProtectedPrivacy.interrupted observe bg (parents p) (height P) (gold P) labels 5 ws := by
    simp only [fiber,event,Instance.publish,stop,ProtectedPrivacy.interrupted,
      ws,List.flatMap_map]
    rfl
  rw [same]
  exact ProtectedPrivacy.interrupted_close observe bg (parents p) (height P) (gold P) labels 5 ws

-- All rows in the simulator depend only on the public view. In
-- particular, neither a record nor the field-indexed tape is an input.
def modelAt (world : SaltedOracle.Tape) : List A :=
  let failed := [(observe none).run world.2]
  match select p P world.1 with
  | none => failed
  | some sel =>
    match h : point p P world.1 sel with
    | none => failed
    | some _ => branchModel d observe world.1 world.2 (ProtectedSetup.accepted p h)

private theorem widen {a b : Nat} {us vs : List A} (le : a ≤ b)
    (h : LateMask.Close 1 a us vs) : LateMask.Close 1 b us vs := by
  intro event
  apply Nat.le_trans (h event)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 1 le))) _

open ProtectedSelection.Protocol (cost)

theorem conditional (balance : Uniform d ts) (mem : labels ∈ (base P).independent) :
    0 < (modelAt d observe (labels,bg)).length ∧
    LateMask.Close 1 (cost n) (fiber d w observe ts (labels,bg))
      (modelAt d observe (labels,bg)) := by
  unfold modelAt
  dsimp only
  split
  · rename_i failed
    refine ⟨Nat.zero_lt_succ _,widen (Nat.le_add_left ..) ?_⟩
    apply inactive
    intro tape salts oracle
    unfold select at failed
    unfold Instance.issue
    simp only [atRoots] at failed
    simp [failed]
  rename_i sel choose
  split
  · rename_i failed
    refine ⟨Nat.zero_lt_succ _,widen (Nat.le_add_left ..) ?_⟩
    apply inactive
    intro tape salts oracle
    unfold Instance.issue
    simp only [point,select,atRoots] at failed choose
    simp [choose,failed]
  rename_i u outside
  let selected := ProtectedSetup.accepted p outside
  let a := (runWith p d.plan.limits selected (FramedReads.wrap (shape d sel) bg observe)).c
  have bound : sel.field.q ≤ 2^254 :=
    Nat.le_of_lt (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  exact ⟨(a.live w.r (RetainedRecord.valid d.plan.parsed) labels
    (FramedReads.shift (shape d sel) bg) (parents p)).2,
    widen (Nat.add_le_add_right (Nat.mul_le_mul_left 3 bound) _)
      (active_close d w observe ts labels bg selected balance mem choose outside)⟩

def model :=
  DependentMixture.mix (SaltedOracle.population (base P) ks) (modelAt d observe)

-- The population on the left is a product over the original oracle and
-- a common prover tape. Only the simulator needs equal-mass mixing, as
-- its per-label population can have a different length in each field.
theorem bound (balance : Uniform d ts) (nd : ks.Nodup) (covers : Covers d w ts ks) :
    0 < (ordinary d w observe ts ks).length ∧ 0 < (model d observe ks).length ∧
    LateMask.Close 1 (cost n) (ordinary d w observe ts ks) (model d observe ks) := by
  let pool := SaltedOracle.population (base P) ks
  have nonempty : 0 < pool.length := by
    unfold pool
    rw [SaltedOracle.size]
    exact Nat.pow_pos (Nat.two_pow_pos _)
  let real := fiber d w observe ts
  let sim := modelAt d observe
  have each (t : SaltedOracle.Tape) (ht : t ∈ pool) :
      0 < (sim t).length ∧ LateMask.Close 1 (cost n) (real t) (sim t) := by
    obtain ⟨l,hl,inRow⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp inRow
    exact conditional d w observe ts l b balance hl
  have live (t : SaltedOracle.Tape) : 0 < (real t).length := by
    unfold real
    rw [fiber_length]
    exact Nat.mul_pos balance.1 (base P).live_salts
  have link := reorder d w observe ts ks nd covers
  have near := ProtectedCounts.uniform_mix pool real sim
    (fun t mem => ⟨live t,(each t mem).1⟩)
    (fun t _ => fiber_length d w observe ts t) (fun t mem => (each t mem).2)
  rw [link.length_eq]
  exact ⟨SaltedBatch.Schedule.positive_flat nonempty live,
    DependentMixture.positive nonempty (fun t mem => (each t mem).1),
    (FrameView.permute near.symm link.symm).symm⟩

theorem common : ∃ tapes, Uniform d tapes := by
  let fields := (base P).independent.filterMap (select p P)
  obtain ⟨all,pos,project⟩ := ProtectedTapes.exists_tapes p d.plan.limits fields
  refine ⟨all,pos,?_⟩
  intro labels mem sel hit u ok
  exact project sel (List.mem_filterMap.mpr ⟨labels,mem,hit⟩) u ok

/-- A finite ideal experiment for one fresh nonce. Both supports are
    fixed before the checked witness, with all branches retained.
    An observer receives the optional frame and may choose its next
    protected-leaf query from all its previous replies. The same event
    bound covers accepted bytes and every public refusal. -/
theorem experiment (history : List Bytes) (fresh : p.nonce ∉ history) (extra : List Key) :
    ∃ tapes keys, Uniform d tapes ∧ keys.Nodup ∧ extra ⊆ keys ∧
      ∀ r : RecordInput P,
        (∀ (A : Type) (n : Nat) (ask : Observer A n),
          0 < (ordinary d r ask tapes keys).length ∧ 0 < (model d ask keys).length ∧
          LateMask.Close 1 (3*2^254 + 2^256*n)
            (ordinary d r ask tapes keys) (model d ask keys)) ∧
        ∀ t ∈ tapes, ∀ salt ∈ (base P).independent,
          ∀ world ∈ SaltedOracle.population (base P) keys,
            let q := Instance.install p P world.2
            NativeJoint.Xof q.hash ∧ ProtectedSuite.Agrees p.hash q.hash ∧
            (∀ old ∈ history, ∀ l g m k, ProtectedOverlay.Names old l g m k →
              ∀ j, q.hash.b3 m j = p.hash.b3 m j) ∧
            ∀ b, (prior d r t salt).ordinary world.2 = some b →
              GoldVerifier.verify q.hash q.fuel .padded q.source b = true := by
  obtain ⟨tapes,balance⟩ := common d
  obtain ⟨keys,nd,more,all⟩ := ProtectedCausal.manifest P extra
  refine ⟨tapes,keys,balance,nd,more,?_⟩
  intro r
  have inside : Covers d r tapes keys := fun t _ salt _ =>
    all p d.plan.limits d.nonce r.r _ t (parents p) salt
  refine ⟨fun _ _ ask => bound d r ask tapes keys balance nd inside,?_⟩
  intro t _ salt _ world _ q
  let instanceData := prior d r t salt
  exact ⟨instanceData.xof_installed _,Instance.unchanged ..,
    fun _ seen _ _ _ _ old => Instance.previous _ fresh seen old,fun _ => instanceData.verifies _⟩

#print axioms reorder
#print axioms active_close
#print axioms conditional
#print axioms bound
#print axioms common
#print axioms experiment

open SaltedBatch (Word)
open SaltedBatch (Schedule)

-- Collect every possible continuation, not just the path produced by
-- one default answer. These finite lists need never be constructed.
noncomputable def queries : {j : Nat} → Schedule.Reads A j → List Key
  | _, .done _ => []
  | _, .ask k next => k :: (List.ofFn (fun i : Word => i)).flatMap fun i => queries (next i)

theorem extensional {q : Schedule.Reads A n} {a b : Oracle}
    (same : ∀ k ∈ queries q, a k = b k) : q.run a = q.run b := by
  induction q with
  | done => rfl
  | ask k next ih =>
    rw [queries] at same
    rw [Schedule.Reads.run,Schedule.Reads.run,same k List.mem_cons_self]
    apply ih
    intro j hj
    apply same
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_,List.mem_ofFn.mpr ⟨b k,rfl⟩,hj⟩)

noncomputable def support :=
  queries (observe none) ++ (List.range (8*2^20+1)).flatMap fun len =>
    (ProverBytes.tape len).flatMap fun b => queries (observe (some b))

def Supported :=
  ∀ v, (∀ b : Bytes, v = some b → b.length ≤ 8*2^20) → queries (observe v) ⊆ ks

theorem supported (incl : support observe ⊆ ks) : Supported observe ks := by
  intro v short k mem
  apply incl
  cases v with
  | none => exact List.mem_append_left _ mem
  | some b =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨b.length,List.mem_range.mpr (Nat.lt_succ_of_le (short b rfl)),
        List.mem_flatMap.mpr ⟨b,ProverBytes.all b,mem⟩⟩)

theorem ordinary_queries (h : Supported observe ks) (i : Instance p P) (o : Oracle) :
    queries (observe (i.ordinary o)) ⊆ ks := by
  apply h
  intro b issued
  obtain ⟨_,_,_,_,read,_⟩ := GoldVerifier.verify_iff.mp (i.verifies o issued)
  obtain ⟨_,_,_,_,_,_,_,parsed,_⟩ := GoldProtocol.linked read
  exact (GoldProtocol.canonical parsed).2.1

theorem rendered_queries (h : Supported observe ks)
    (rs : SaltedBatch.Schedule.Roots) (v : ScalarView.Script.Observation sel Goldilocks.F GoldCubic.E)
    (packets : SaltedBatch.Schedule.View) :
    queries (observe (ProtectedWeights.bytes p P sel u rs v packets)) ⊆ ks := by
  apply h
  intro b issued
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,parsed⟩ := ProtectedWeights.revealed _ _ _ _ _ _ issued
  exact (GoldProtocol.canonical parsed).2.1

/-- One finite support covers the selected observer even if it makes
    arbitrary queries after a refusal. No key list is a premise. -/
theorem observed (history : List Bytes) (fresh : p.nonce ∉ history) :
    ∃ tapes keys, Uniform d tapes ∧ keys.Nodup ∧ Supported observe keys ∧
      ∀ r : RecordInput P,
        0 < (ordinary d r observe tapes keys).length ∧ 0 < (model d observe keys).length ∧
        LateMask.Close 1 (3*2^254 + 2^256*n)
          (ordinary d r observe tapes keys) (model d observe keys) := by
  obtain ⟨tapes,keys,balance,nd,more,law⟩ := experiment d history fresh (support observe)
  exact ⟨tapes,keys,balance,nd,supported observe keys more,fun r => (law r).1 _ _ observe⟩

#print axioms extensional
#print axioms ordinary_queries
#print axioms rendered_queries
#print axioms observed
end
end No.OrdinaryPrivacy

import SimulationLateWork
import SimulationEarly
import SimulationByteLaw
import SimulationResources
import SimulationObserver
import SimulationTransform
import SimulationWork

/- Resource accounting for one actual byte continuation. Counters
   are proof instrumentation and never appear in the public transcript.
   Distinguish setup refusal, exhaustion while reading fields, and a
   completed row computation whose frame may itself be absent. -/
namespace No.SimulationRun
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open SingleRelease (Source Observation)
open ProtectedPrefix (Prefix height gold layout)
open ProtectedSetup (Limits Chosen script)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open SaltedBatch (Salts Schedule)
open SaltedBatch.Schedule (Roots)
open SimulationIndexed (setup)
open SimulationWords (labels stream)
open SimulationTraffic (Usage)
open SimulationWork (nativePlay earlyPlay replayPairs opening)
open SimulationStep (L N)

variable {P : Record.Plan} {n : Nat} {A B : Type}

-- Both mixed masks. These are the butterfly and twiddle counts of
-- the two transforms that produce the arrays supplied to the pass.
section Branch
variable (p : Prefix) (lim : Limits P) {sel : Selection} {u : Field sel}
  (ok : Chosen P sel u) (rs : Roots) (t : SimulationTape.Tape (script lim ok))

def masks (i : FriEnvelope.Input sel) : SimulationTransform.Work :=
  let l := height P
  let k := EarlyGeometry.depth (script lim ok).w
  let g := generator sel (GoldRequest.active P+2049)
  let v := FastMask.twisted l ((layout P).shift sel) t.native.val
  let cs := (ProtectedTape.inputs (script lim ok) t.early).2
  let w := FastMask.twisted k GoldFri.shift cs.val
  let plan := GoldExtend.plan (k+2) (Goldilocks.radix (k+1))
  let a := SimulationWork.native (l+2) g v.read
  let b := SimulationWork.cubic w.read plan 0 1
  ⟨i.late.size+i.early.size,a.2+b.2,a.1+b.1,
    SimulationWork.twiddles (FastExtend.plan (l+2) g)+SimulationWork.twiddles plan⟩

theorem masks_eq : masks lim ok t (SimulationMasks.prepare p lim ok t).2 =
    SimulationTransform.profile (height P+2) + SimulationTransform.profile (gold P+2) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := SimulationWork.masks p lim ok t
  have l : 2^(height P+2) = 4*L P := by
    rw [Nat.pow_add,GoldLateAccept.rows_eq lim.native,Nat.mul_comm]
  have k : 2^(gold P+2) = 4*N P := by rw [Nat.pow_add,Nat.mul_comm]
  have plus (x y : SimulationTransform.Work) : x+y =
      ⟨x.leaves+y.leaves,x.scaled+y.scaled,x.outputs+y.outputs,x.twiddles+y.twiddles⟩ := rfl
  simp only [masks,SimulationTransform.profile,plus,
    SimulationTransform.Work.mk.injEq,l,k,← a,← b]
  rw [c,e,← d,← f]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2),true_and]
  omega

structure Folds where
  attempts : Nat
  leaves : Nat
  parents : Nat
  pairs : Nat
  sites : Nat
  nativeOpening : Nat × Nat
  cubicOpening : Nat × Nat

-- Count attempted plays even when a later check refuses. Charge
-- replay of a native packet and one scalar opening of each present
-- layer stack. These opening bounds also cover the retained cells.
def folds (i : FriEnvelope.Input sel) (pass : SimulationVector.Pass P sel) : Folds :=
  let late := nativePlay p P sel u rs i
  let early := earlyPlay p P sel u rs i
  let g := generator sel (GoldRequest.active P+2049)
  let z := (layout P).shift sel
  let ids := pass.ids P sel
  let again := if pass.packet.isSome then replayPairs g z i.late pass.late.betas else 0
  ⟨late.draws+early.draws, late.leaves+early.leaves, late.parents+early.parents,
    late.pairs+early.pairs+again, SimulationStep.requested (height P) (gold P) ids.1 ids.2,
    if pass.packet.isSome then opening ids.1 (FriVector.replay g z i.late pass.late.betas)
    else (0,0),
    match pass.folds with
    | some out => opening out.ids out.layers
    | none => (0,0)⟩

def Folds.Within (P : Record.Plan) (w : Folds) :=
  w.attempts ≤ 35 ∧ w.leaves ≤ 2359288 ∧ w.parents+w.attempts = w.leaves ∧
  w.pairs ≤ 1310714 ∧ w.sites ≤ 7168 ∧
  w.nativeOpening.2 ≤ w.nativeOpening.1 ∧ w.nativeOpening.1 ≤ 8*L P ∧
  w.cubicOpening.2 ≤ w.cubicOpening.1 ∧ w.cubicOpening.1 ≤ 8*N P

theorem folds_bound :
    let i := (SimulationMasks.prepare p lim ok t).2
    let pass := (SimulationChallenges.drive p P sel u rs i).2
    Folds.Within P (folds p (u:=u) rs i pass) := by
  simp only [SimulationChallenges.drive_eq]
  obtain ⟨_,_,a,b,c,d⟩ := SimulationWork.branch p lim ok rs t
  obtain ⟨e,_,⟨_,f,g,h⟩,j⟩ := SimulationWork.vectors p lim ok rs t
  simp only [Folds.Within,folds]
  refine ⟨a,b,by rw [← Nat.add_assoc]; exact c,d,e,?_⟩
  constructor
  · split
    · exact Nat.le_trans h (Nat.le_of_eq g.symm)
    · exact Nat.le_refl _
  refine ⟨?_,?_⟩
  · split
    · rw [g]; exact Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_of_eq f)
    · exact Nat.zero_le _
  split
  · rename_i out hit
    obtain ⟨_,x,y,z⟩ := j out hit
    exact ⟨Nat.le_trans z (Nat.le_of_eq y.symm), by
      rw [y]
      exact Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_of_eq x)⟩
  · exact ⟨Nat.le_refl _,Nat.zero_le _⟩

structure Rows where
  grid : SimulationLateWork.Cost
  weighted : Nat
  reserve : Nat
  early : SimulationEarly.Cost

def Rows.Within (P : Record.Plan) (c : Rows) : Prop :=
  c.grid = SimulationLateWork.gridWork P 512 ∧ SimulationLateWork.Within P c.grid ∧
  c.weighted = 25600 ∧
  c.reserve = 1024 * GoldRequest.spares P ∧ c.reserve ≤ 1024 * 2^15 ∧
  c.early = SimulationEarly.profile (gold P)

variable (x : AdaptiveMerkle.Reference (script lim ok)) (pass : SimulationVector.Pass P sel)

-- Both fallback streams have the same fixed count as full streams.
-- Feed their measured values to the actual disclosure machinery.
def rows : ScalarView.Script.Observation sel Goldilocks.F GoldCubic.E × Rows :=
  let a := script lim ok
  let (V,k,d,m,c) := x
  let grid := SimulationLateWork.observe lim ok k d pass.late.ids
  let ws := pass.nativeWeights.getD ⟨List.replicate 25 0,List.length_replicate⟩
  let batch := {a.late with weights := ws.val, width := ws.property}
  let mixed := SimulationLateWork.releaseWork batch grid.1 V.val
  let early := SimulationEarly.early lim ok (a.recover mixed.1)
    (pass.goldWeights.getD []) pass.early.ids m c
  (a.attach mixed.1 early.1,⟨grid.2,mixed.2.1,mixed.2.2,early.2⟩)

theorem rows_profile : rows lim ok x pass =
    (SimulationDrive.sample lim ok x pass,
      ⟨SimulationLateWork.gridWork P 512, 25600, 1024 * GoldRequest.spares P,
       SimulationEarly.profile (gold P)⟩) := by
  have length : (script lim ok).late.s.reserve.length = GoldRequest.spares P :=
    (GoldRequest.lengths P (GoldRequest.spares P) sel
      (Nat.le_of_eq (GoldRequest.spares_spec P).2.symm)).2
  rcases x with ⟨V,k,d,m,c⟩
  simp only [rows,SimulationLateWork.observe_profile,SimulationLateWork.release_work,length,
    SimulationEarly.early_exact,SimulationLateWork.samples_length,pass.late.count]
  rfl

theorem rows_bound : Rows.Within P (rows lim ok x pass).2 := by
  let k := x.2.1
  let d := x.2.2.1
  have grid := SimulationLateWork.observe_bound lim ok k d pass.late.ids pass.late.count
  rw [SimulationLateWork.observe_profile,pass.late.count] at grid
  rw [rows_profile]
  have := lim.native
  have := ProtectedSetup.size_eq P
  exact ⟨rfl,grid,rfl,rfl,Nat.mul_le_mul_left _ (by omega),rfl⟩

structure Charge where
  mask : SimulationTransform.Work
  head : SimulationLateWork.Cost
  body : Rows
  fri : Folds

def Charge.Within (P : Record.Plan) (c : Charge) :=
  c.mask = SimulationTransform.profile (height P+2) + SimulationTransform.profile (gold P+2) ∧
  c.mask.leaves ≤ 1179648 ∧ c.mask.outputs ≤ 23199744 ∧
  c.head = SimulationLateWork.headWork P ∧ SimulationLateWork.Within P c.head ∧
  Rows.Within P c.body ∧ Folds.Within P c.fri

-- Charge the claim built in SimulationMasks.prepare separately from
-- the later grid. The same claim heads the input to the challenge pass.
def claim :=
  SimulationLateWork.claims lim ok x.2.1 x.2.2.1

theorem claim_eq : AdaptiveScaled.head (claim lim ok (SimulationMasks.prepare p lim ok t).1).1 =
    (SimulationMasks.prepare p lim ok t).2.claim := by
  rw [claim,SimulationLateWork.claims_eq]
  rfl

variable (nonce : p.nonce.length = 32) (observe : ProtectedPrivacy.Observer A n)
  (ls salts : Salts)

def requests : Charge × Usage × Schedule.Reads A n :=
  let pair := SimulationMasks.prepare p lim ok t
  let pass := SimulationChallenges.drive p P sel u rs pair.2
  let result := rows lim ok pair.1 pass.2
  (⟨masks lim ok t pair.2,(claim lim ok pair.1).2,result.2,
    folds p (u:=u) rs pair.2 pass.2⟩,pass.1,
    SimulationBranch.renderRows p nonce lim observe ls rs salts pass.2 result.1)

theorem requests_eq :
    (requests p lim ok rs t nonce observe ls salts).2 =
      SimulationContinuation.requests p nonce lim observe ls ok rs salts t := by
  simp only [requests,SimulationContinuation.requests,rows_profile,SimulationBranch.renderRows_eq]

theorem requests_bound : Charge.Within P (requests p lim ok rs t nonce observe ls salts).1 := by
  simp only [requests,Charge.Within,claim,SimulationLateWork.claims_profile,rows_profile]
  let q := SimulationMasks.prepare p lim ok t
  let v := (SimulationChallenges.drive p P sel u rs q.2).2
  have head := SimulationLateWork.claims_bound lim ok q.1.2.1 q.1.2.2.1
  rw [SimulationLateWork.claims_profile] at head
  have fees := rows_bound lim ok q.1 v
  rw [rows_profile] at fees
  obtain ⟨leaves,outs,_⟩ := SimulationWork.branch p lim ok rs t
  obtain ⟨_,_,a,_,b,_⟩ := SimulationWork.masks p lim ok t
  refine ⟨masks_eq p lim ok t,leaves,?_,trivial,head,fees,folds_bound p lim ok rs t⟩
  dsimp only [masks]
  rw [a,b]
  exact outs
end Branch

open SimulationResources (FieldCost FieldWithin FieldOutcome)

structure Reply (B A : Type) where
  fields : Option FieldCost
  branch : Option Charge
  challenges : Usage
  reads : Nat
  draws : Nat
  observation : Observation B A

abbrev Result (B A : Type) := Usage × Reply B A

def erase (r : Result B A) : Usage × Usage × Observation B A :=
  (r.1,r.2.challenges,r.2.observation)

def Scanned (P : Record.Plan) (available : Nat) (w : Option Charge) : Option FieldCost → Prop
  | none => w = none
  | some f => FieldWithin P f ∧ f.bytes ≤ available ∧ FieldOutcome P available w.isSome f

def Reply.Within (P : Record.Plan) (budget available : Nat) (r : Reply B A) :=
  Scanned P available r.branch r.fields ∧
    (∀ c, r.branch = some c → Charge.Within P c) ∧
    r.draws ≤ r.reads ∧ r.reads ≤ budget

private def reply (back : ByteArray) (first : List Entry × B) (fields : Option FieldCost)
    (branch : Option Charge) (cost : Usage)
    (q : Schedule.Reads (RawPrivacy.Result A) n) : Reply B A :=
  let out := SimulationBackground.measure q (stream back)
  ⟨fields,branch,cost,out.reads,out.draws,first,out.value⟩

private theorem reply_bound {k : Nat} {f : Option FieldCost} {w : Option Charge}
    (ok : Scanned P k w f) (charge : ∀ c, w = some c → Charge.Within P c)
    (back : ByteArray) (first : List Entry × B) (usage : Usage)
    (q : Schedule.Reads (RawPrivacy.Result A) n) :
    Reply.Within P n k (reply back first f w usage q) :=
  ⟨ok,charge,SimulationBackground.work q (stream back)⟩

variable (c : Source P) (h : Suite) (nonce : Bytes) (budget : Nat)
    (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (prior back salt : ByteArray) (fields : Bytes)

-- No field scan on setup failure. On a short or rejected tape keep
-- the partial scan. In both cases run the observer on none. A failure
-- to emit a packet later does not discard the charge for that pass.
def run : Result B A :=
  let p := setup c h nonce
  let ls := labels P prior
  let first := before.run h
  let observe := RawPrivacy.compile p P (after first) budget
  let stop := fun f => reply back first f none ⟨0,0⟩ (observe none)
  SimulationSetup.withSetup p P ls (fun _ => stop none) fun rs _ _ ok =>
    let scan := SimulationResources.fields c.limits ok fields
    match scan.1 with
    | none => stop (some scan.2)
    | some t =>
      let stage := requests p c.limits ok rs t (NativeMerkle.pin nonce).property
        observe ls (labels P salt)
      reply back first (some scan.2) (some stage.1) stage.2.1 stage.2.2

private theorem measured :
    let r := run c h nonce budget before after prior back salt fields
    erase r = SimulationContinuation.run c h nonce budget before after prior back salt fields ∧
      Reply.Within P budget fields.length r.2 := by
  unfold run SimulationContinuation.run SimulationSetup.withSetup
  dsimp only
  split
  · refine ⟨rfl,?_⟩
    apply reply_bound
    · rfl
    · simp
  · rename_i s u eq
    have fit (ok : Chosen P s u) := SimulationResources.fields_bound c.limits ok fields
    have room (ok : Chosen P s u) := SimulationResources.fields_read c.limits ok fields
    have done (ok : Chosen P s u) := SimulationResources.fields_outcome c.limits ok fields
    rw [← SimulationResources.fields_eq c.limits _]
    split
    · rename_i cut
      rw [cut]
      refine ⟨rfl,?_⟩
      apply reply_bound
      · refine ⟨fit _,room _,?_⟩
        change FieldOutcome P fields.length false _
        rw [← (congrArg Option.isSome cut).trans Option.isSome_none]
        exact done _
      · simp
    · rename_i t cut
      rw [cut]
      constructor
      · simp only [erase,reply,requests_eq]
        rfl
      · apply reply_bound
        · refine ⟨fit _,room _,?_⟩
          change FieldOutcome P fields.length true _
          rw [← (congrArg Option.isSome cut).trans Option.isSome_some]
          exact done _
        · intro a hit
          cases Option.some.inj hit
          exact requests_bound ..

theorem run_eq :
    erase (run c h nonce budget before after prior back salt fields) =
      SimulationContinuation.run c h nonce budget before after prior back salt fields :=
  (measured ..).1

theorem observation :
    (run c h nonce budget before after prior back salt fields).2.observation =
      SimulationBytes.run c h budget before after nonce prior back salt fields :=
  (congrArg (fun v => v.2.2) (run_eq c h nonce budget before after prior back salt fields)).trans
    (SimulationContinuation.run_eq ..)

def Within (P : Record.Plan) (fuel budget available : Nat) (r : Result B A) :=
  Reply.Within P budget available r.2 ∧
  r.1.calls ≤ SimulationSetup.callsBound P fuel ∧
  r.1.bytes ≤ SimulationSetup.bytesBound P fuel ∧
  SimulationChallenges.Within P fuel r.2.challenges

theorem run_bound : Within P c.fuel budget fields.length
    (run c h nonce budget before after prior back salt fields) := by
  have cap := SimulationContinuation.run_bound c h nonce budget before after prior back salt fields
  rw [← run_eq] at cap
  exact ⟨(measured ..).2,cap⟩

-- Salt support is fixed before consulting the observer. Its residual
-- reads determine how much of the independent background is needed.
theorem access :
    ∃ js : List Nat, js.length ≤ 7168 ∧ (∀ j ∈ js, j < SimulationStep.sites P) ∧
      ∀ salt bg : ByteArray, ∃ k ≤ budget, ∀ other later,
        (∀ j ∈ js, stream salt j = stream other j) →
        (∀ j < k, stream bg j = stream later j) →
        (run c h nonce budget before after prior bg salt fields).2.observation =
          (run c h nonce budget before after prior later other fields).2.observation := by
  simp only [observation]
  exact SimulationBytes.access ..

variable {h before after}

theorem observed (f : RawManifest.Profile before after) (xof : NativeJoint.Xof h) :
    let r := run c h nonce f.N before after prior back salt fields
    Within P c.fuel f.N fields.length r ∧
      SimulationObserver.Within (setup c h nonce) P f r.2.observation := by
  refine ⟨run_bound ..,?_⟩
  have seen := SimulationObserver.observed c nonce prior fields f xof back salt
  rw [← run_eq] at seen
  exact seen

-- If no arithmetic branch ran, the actual frame is absent and the
-- observer still runs. An absent frame by itself does not imply this
-- early stop, since a later challenge or serialization can also fail.
theorem stopped (f : RawManifest.Profile before after) (law : NativeJoint.Xof h) :
    let r := run c h nonce f.N before after prior back salt fields
    r.2.branch = none →
      r.2.challenges = ⟨0,0⟩ ∧ r.2.observation.2.1 = none := by
  let p := setup c h nonce
  let first := before.run h
  let obs := RawPrivacy.compile p P (after first) f.N
  obtain ⟨o,run⟩ := SimulationBackground.realized (obs none) (stream back)
  have value : (SimulationBackground.measure (obs none) (stream back)).value.1 = none :=
    congrArg Prod.fst (run.trans (RawPrivacy.compiled p P _ _ law
      (f.bounded law p P law) (v:=none) (by simp) o))
  unfold SimulationRun.run SimulationSetup.withSetup
  dsimp only
  split
  · exact fun _ => ⟨rfl,value⟩
  · split
    · exact fun _ => ⟨rfl,value⟩
    · exact fun bad => Option.noConfusion bad

theorem production (fuel : c.fuel = 256) (f : RawManifest.Profile before after)
    (law : NativeJoint.Xof h) :
    let r := run c h nonce f.N before after prior back salt fields
    Within P c.fuel f.N fields.length r ∧
    SimulationObserver.Within (setup c h nonce) P f r.2.observation ∧
    (r.2.branch = none → r.2.challenges = ⟨0,0⟩ ∧ r.2.observation.2.1 = none) ∧
    r.1.calls ≤ 3540646 ∧ r.1.bytes ≤ 246994112 ∧
    r.2.challenges.calls ≤ 14359 ∧ r.2.challenges.bytes ≤ 59002880 := by
  obtain ⟨fit,seen⟩ := observed c nonce prior back salt fields f law
  have caps := SimulationContinuation.production c h nonce f.N before after prior back salt fields fuel
  rw [← run_eq] at caps
  exact ⟨fit,seen,stopped c nonce prior back salt fields f law,caps⟩

-- Use the same suite for the adaptive post-release log and the reader
-- verdict. The original bytes are observed, including any refusal.
theorem verdict {probe : List Entry × B → RawPrivacy.Observer A}
    (f : RawManifest.Profile before (SimulationVerify.after c probe))
    (law : NativeJoint.Xof h) :
    let r := run c h nonce f.N before (SimulationVerify.after c probe) prior back salt fields
    let out := r.2.observation
    Within P c.fuel f.N fields.length r ∧
    ∃ hash, NativeJoint.Xof hash ∧ out.2.2 =
        (SimulationVerify.after c probe out.1 out.2.1).run hash ∧
      SimulationVerify.accepted out =
        (out.2.1.map (GoldCRTReader.verify hash c.fuel .padded c.text)).getD false := by
  refine ⟨run_bound ..,?_⟩
  rw [observation]
  exact SimulationBytes.verdict c nonce prior fields before probe f law back salt

-- The distribution already used by the byte privacy theorem supplies
-- exactly one suffix of public length to each such run. This statement
-- concerns each supported observation, without filtering out refusals.
theorem distribution (s : SingleRelease.Space P) (f : RawManifest.Profile before after)
    (L : Nat) {v : Observation B A}
    (hit : v ∈ SimulationBytes.distribution c s f.N L before after) :
    ∃ (hash : Suite) (nonce : Bytes) (prior back salt : ByteArray) (fields : Bytes),
      NativeJoint.Xof hash ∧ fields.length = SimulationFields.need P L ∧
      let r := run c hash nonce f.N before after prior back salt fields
      r.2.observation = v ∧ Within P c.fuel f.N (SimulationFields.need P L) r ∧
      SimulationObserver.Within (setup c hash nonce) P f v := by
  obtain ⟨world,_,member⟩ := List.mem_flatMap.mp hit
  obtain ⟨bs,input,rfl⟩ := List.mem_map.mp member
  let width := 32 * SimulationStep.sites P
  let xs := bs.drop 32
  let ys := xs.drop width
  let zs := ys.drop (32*f.N)
  let suffix := zs.drop width
  have size : suffix.length = SimulationFields.need P L := by
    have len := LateMask.draw_length input
    simp only [suffix,zs,ys,xs,width,List.length_drop]
    simp only [SimulationBytes.size] at len
    omega
  let prior : ByteArray := ⟨(xs.take width).toArray⟩
  let back : ByteArray := ⟨(ys.take (32*f.N)).toArray⟩
  let salt : ByteArray := ⟨(zs.take width).toArray⟩
  have law := NativeWorld.xof world
  obtain ⟨bound,seen⟩ := observed c (bs.take 32) prior back salt suffix f law
  rw [size] at bound
  rw [observation] at seen
  exact ⟨_,_,prior,back,salt,suffix,law,size,observation ..,bound,seen⟩

#print axioms masks_eq
#print axioms folds_bound
#print axioms rows_profile
#print axioms rows_bound
#print axioms claim_eq
#print axioms requests_eq
#print axioms requests_bound
#print axioms run_eq
#print axioms observation
#print axioms run_bound
#print axioms access
#print axioms observed
#print axioms stopped
#print axioms production
#print axioms verdict
#print axioms distribution
end No.SimulationRun

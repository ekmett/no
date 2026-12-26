import GoldLFSearchSound
import GoldLFAdaptive
import SimulationBatchPrivacy

/- A request either supplies a graph or asks the deterministic public
   search for an assignment. Its choice is private. All attempts use
   one LF statement, one verifier and one padded arithmetic route. -/
namespace No.GoldLFSearchPrivacy
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program)
open NativeWorld (hashes)
open GoldLFAdmission (Source)
open GoldLFAdaptive (Case)
open SingleRelease (Space)
open LinkedBatch (Caller View strategy margin visible)
open GoldWriterBatch (byteTapes times execute)
open LateMask (Close)

-- A proof-level index for the two existing calls. There is no new
-- packet, graph or writer format. The solver never sees a graph.
abbrev Request := Option ByteArray
abbrev Policy (B : Type) := BatchPolicy.History B → Request

def prepare (input : Source) : Request → Option (String × String)
  | some graph => GoldLFAdmission.project input graph
  | none =>
    match input with
    | .modules snap => (ModuleSearch.solve snap).toOption.map fun s => (s.t.text,s.text)
    | .file path raw => do
      let text ← GoldSpine.decode raw
      let s ← (LFRelativeSearch.solve path text).toOption
      return (s.t.text,s.text)

def job (input : Source) (h : Suite) : Request → Except String GoldWriterInput.Job
  | none => GoldLFSearch.writer h .padded input
  | some g => GoldLFAdmission.writer h 256 .padded input g

def attempt (input : Source) (h : Suite) (tape : Bytes) : Request → Option Bytes
  | some graph => GoldLFAdmission.issue h .padded input graph tape
  | none => GoldLFSearch.issue h .padded input tape

variable {A B : Type} {input : Source} {req : Request} {text full : String}

-- Deterministic failures occur before the writer has a stream job.
-- They are excluded from requests, unlike refusals from an admitted job.
theorem early (miss : prepare input req = none) :
    (∃ reason, ∀ h, job input h req = .error reason) ∧
    ∀ h tape, attempt input h tape req = none := by
  cases req with
  | some g =>
    change GoldLFAdmission.project input g = none at miss
    exact ⟨⟨_,fun h => by rw [job,GoldLFAdmission.writer,miss]⟩,
      fun h t => GoldLFAdmission.project_none miss h .padded t⟩
  | none =>
    cases input with
    | modules snap =>
      cases solved : ModuleSearch.solve snap with
      | error why => exact ⟨⟨_,fun h => (GoldLFSearch.refused h .padded solved).1⟩,
          fun h => (GoldLFSearch.refused h .padded solved).2⟩
      | ok s => simp [prepare,solved,Except.toOption] at miss
    | file path raw =>
      cases decoded : GoldSpine.decode raw with
      | none =>
        exact ⟨⟨_,fun h => by rw [job,GoldLFSearch.writer,decoded]⟩,
          fun h t => by rw [attempt,GoldLFSearch.issue,GoldLFSearch.writer,decoded]; rfl⟩
      | some s =>
        cases solved : LFRelativeSearch.solve path s with
        | error why =>
          have bound := GoldSpine.decode_iff.mp decoded
          exact ⟨⟨_,fun h => (GoldLFSearch.relative_refused h .padded bound solved).1⟩,
            fun h => (GoldLFSearch.relative_refused h .padded bound solved).2⟩
        | ok c => simp [prepare,decoded,solved,Except.toOption] at miss

-- Batch laws are parametrized by the original checked record. This
-- link shares the public data, reader, and verifier log with graph calls.
def records (c : Case) : GoldAdmissionBatch.Source where
  X := Source × GoldModules.Claim
  publicData := (c.source,c.claim)
  text := c.text
  route := c.route
  selected := c.selected
  ready := GoldWire.Assignment c.text.toUTF8 c.text c.route.original
  values := some
  issue := fun v h => GoldAdmission.issue h .padded c.text.toUTF8 v
  read := GoldLFAdmission.read c.source .padded
  writer := fun ok => ⟨_,rfl,ok,fun _ _ => rfl⟩
  reader := c.batch.reader

abbrev link (c : Case) := (records c).link

-- Invalid requests have no private record. Even the total policy on
-- histories never visited cannot substitute a successful assignment.
def pack (input : Source) (req : Request) :=
  ((prepare input req).map (fun p => p.2.toUTF8)).getD ByteArray.empty

variable (c : Case)

private theorem empty_parse :
    GoldWriterInput.parse c.text.toUTF8 ByteArray.empty =
      .error "expected one full assignment record" := by
  have short := GoldValues.plan_size c.route.parsed
  have empty : GoldPlainReceipt.assignment "" = none := by
    cases hit : GoldPlainReceipt.assignment "" with
    | none => rfl
    | some xs =>
      obtain ⟨_,line,forms,_,spelling,rows,_⟩ := GoldPlainReceipt.assignment_iff.mp hit
      change [] = line ∨ [] = line ++ ['\n'] at spelling
      generalize "$values" = token at rows
      cases rows <;> simp at spelling
  rw [GoldWriterInput.parse,if_neg (Nat.not_lt_of_ge short),
    if_neg (by decide : ¬ByteArray.empty.size > GoldWriterInput.recordLimit),
    Utf8.roundtrip,show String.fromUTF8? ByteArray.empty = some "" from Utf8.roundtrip ""]
  simp only [empty]

private theorem empty_issue (h : Suite) (tape : Bytes) :
    (link c).issue ByteArray.empty h tape = none := by
  change GoldAdmission.issue h .padded c.text.toUTF8 ByteArray.empty tape = none
  have seen := GoldVerifierInput.decode_iff.mpr (GoldWire.canonical c.route.parsed).1
  simp only [GoldAdmission.issue,GoldAdmission.prepareWriter,seen,GoldAdmission.routeBytes,
    c.selected,Option.bind_eq_bind,Option.bind_some,guard,or_true,if_pos]
  change (GoldAdmission.write c.route h 256 c.text.toUTF8 ByteArray.empty).toOption.bind _ = none
  rw [GoldAdmission.write]
  split
  · rw [empty_parse]
    rfl
  · rw [GoldWriterInput.prepare,empty_parse]
    rfl

theorem projected (yes : prepare input req = some (text,full)) :
    (∃ claim, GoldLFAdmission.compile input = some (claim,text)) ∧
    (∀ p, TextRecord.decodePlan text = some p → GoldWire.Assignment text.toUTF8 text p full.toUTF8) ∧
    ∀ hash, job input hash req = GoldAdmission.prepareWriter hash 256 .padded text.toUTF8 full.toUTF8 := by
  cases req with
  | some graph =>
    change GoldLFAdmission.project input graph = some (text,full) at yes
    exact ⟨GoldLFAdmission.associated yes,fun _ => GoldLFAdmission.assignment yes,
      fun h => by rw [job,GoldLFAdmission.writer,yes]⟩
  | none =>
    cases input with
    | modules snap =>
      cases found : ModuleSearch.solve snap with
      | error => simp [prepare,found,Except.toOption] at yes
      | ok s =>
        simp [prepare,found,Except.toOption] at yes
        obtain ⟨rfl,rfl⟩ := yes
        refine ⟨⟨_,by rw [GoldLFAdmission.compile,s.compiled]; rfl⟩,?_,
          fun h => GoldLFSearch.writer_eq h .padded found⟩
        intro p decoded
        cases Option.some.inj (s.t.decoded.symm.trans decoded)
        exact ⟨_,s.parsed,s.checked⟩
    | file path raw =>
      cases seen : GoldSpine.decode raw with
      | none => simp [prepare,seen] at yes
      | some source =>
        cases found : LFRelativeSearch.solve path source with
        | error => simp [prepare,seen,found,Except.toOption] at yes
        | ok s =>
          simp [prepare,seen,found,Except.toOption] at yes
          obtain ⟨rfl,rfl⟩ := yes
          have original := GoldSpine.decode_iff.mp seen
          have compiled : GoldRelative.plan raw path = some s.t.text :=
            GoldRelative.plan_iff.mpr ⟨_,original,_,s.selected,rfl⟩
          refine ⟨⟨_,by rw [GoldLFAdmission.compile,compiled]; rfl⟩,?_,
            fun h => GoldLFSearch.relative_writer_eq h .padded original found⟩
          intro p decoded
          cases Option.some.inj (s.t.decoded.symm.trans decoded)
          exact ⟨s.words,s.parsed,s.checked⟩

private theorem at_case (yes : prepare c.source req = some (text,full)) :
    c.text = text ∧ (link c).ready full.toUTF8 ∧
      ∀ h, job c.source h req =
        GoldAdmission.prepareWriter h 256 .padded c.text.toUTF8 full.toUTF8 := by
  obtain ⟨⟨_,built⟩,assigned,writer⟩ := projected yes
  cases (Prod.mk.inj (Option.some.inj (c.built.symm.trans built))).2
  exact ⟨rfl,assigned _ c.route.parsed,writer⟩

-- On success the exact record prepares a padded job for every suite,
-- even if every particular tape considered happens to refuse.
theorem prepared (yes : (prepare c.source req).isSome) :
    ∃ full xs ys, prepare c.source req = some (c.text,full) ∧
      GoldAdmission.Crossing c.route full.toUTF8 xs ys ∧
      ∀ h, job c.source h req =
        .ok (.padded (GoldPaddedStream.limit c.route.plan)
          (GoldPaddedStream.program h c.route.admitted.val ys)) := by
  obtain ⟨⟨text,full⟩,hit⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨same,ready,writer⟩ := at_case c hit
  subst text
  obtain ⟨xs,ys,cross⟩ := GoldAdmission.crossing c.selected ready
  exact ⟨_,_,_,hit,cross,fun h => (writer h).trans
    (GoldAdmission.Crossing.prepared c.selected cross h)⟩

theorem ready_iff (h : Suite) :
    (prepare c.source req).isSome ↔ ∃ j, job c.source h req = .ok j := by
  constructor
  · intro valid
    obtain ⟨_,_,_,_,_,run⟩ := prepared c valid
    exact ⟨_,run h⟩
  · rintro ⟨_,ok⟩
    cases miss : prepare c.source req with
    | some => rfl
    | none =>
      obtain ⟨reason,bad⟩ := (early miss).1
      rw [bad h] at ok
      contradiction

-- The two compiler families that guarantee native admission retain
-- their stronger preparation guarantee.
def NativeInput : Source → Prop
  | .modules snap => ∀ t, ModuleApplications.target snap = some t →
      ClassAssignment.words t = none ∧ ∀ m, t.front ≠ .mixed m
  | .file path raw => ∀ src, GoldSpine.Original raw src → Applications.target src path = none

-- Both behavioral module compilers select the original plan. Ordinary
-- class assignments and legacy files still use the separate route check.
def NativeInputWithMixed : Source → Prop
  | .modules snap => ∀ t, ModuleApplications.target snap = some t → ClassAssignment.words t = none
  | .file path raw => NativeInput (.file path raw)

theorem NativeInput.withMixed (prior : NativeInput input) : NativeInputWithMixed input := by
  cases input with
  | modules => exact fun t built => (prior t built).1
  | file => exact prior

theorem NativeInputWithMixed.mixed {snap : EventText.ModuleSnapshot.Snapshot}
    {t : ModuleApplications.Target snap} {m}
    (built : ModuleApplications.target snap = some t) (front : t.front = .mixed m) :
    NativeInputWithMixed (.modules snap) := by
  intro t' selected
  cases Option.some.inj (built.symm.trans selected)
  rw [ClassAssignment.words,front]

-- Only the mixed arm is excluded by the original premise. Remember that
-- exclusion here so both public conclusions use the same selection proof.
private theorem native_case (prior : NativeInputWithMixed input) (ok : (prepare input none).isSome) :
    ∃ d : Case, d.source = input ∧ d.route.lowered = false ∧
      (d.claim = .refined ∨ d.claim = .relative ∨ d.claim = .mixed ∧ ¬ NativeInput input) := by
  cases input with
  | modules snap =>
    cases found : ModuleSearch.solve snap with
    | error => simp [prepare,found,Except.toOption] at ok
    | ok s =>
      have built : GoldLFAdmission.compile (.modules snap) =
          some (GoldModules.classify s.t,s.t.text) := by
        rw [GoldLFAdmission.compile,s.compiled,Option.map_some]
      rcases s.origin with yes | ⟨r,front,_⟩ | ⟨m,front,_⟩
      · rw [prior _ s.compiled] at yes
        contradiction
      · have label := (GoldModules.classify_refined s.t).mpr ⟨r,front⟩
        obtain ⟨route,selected,native⟩ := GoldLFAdmission.refined_route label .padded
        exact ⟨⟨_,_,_,built,route,selected⟩,rfl,native,.inl label⟩
      · have label := (GoldModules.classify_mixed s.t).mpr ⟨m,front⟩
        obtain ⟨route,selected,native⟩ := GoldLFAdmission.mixed_route label .padded
        exact ⟨⟨_,_,_,built,route,selected⟩,rfl,native,
          .inr (.inr ⟨label,fun old => (old _ s.compiled).2 m front⟩)⟩
  | file path raw =>
    cases decoded : GoldSpine.decode raw with
    | none => simp [prepare,decoded] at ok
    | some src =>
      cases found : LFRelativeSearch.solve path src with
      | error => simp [prepare,decoded,found,Except.toOption] at ok
      | ok s =>
        have plan : GoldRelative.plan raw path = some s.t.text :=
          GoldRelative.plan_iff.mpr ⟨_,GoldSpine.decode_iff.mp decoded,_,s.selected,rfl⟩
        have built : GoldLFAdmission.compile (.file path raw) = some (.relative,s.t.text) := by
          rw [GoldLFAdmission.compile,plan,Option.map_some]
        obtain ⟨r,selected,native⟩ := GoldLFSearch.file_admitted s.t s.selected
          (prior src (GoldSpine.decode_iff.mp decoded)) .padded
        exact ⟨⟨_,_,_,built,r,selected⟩,rfl,native,.inr (.inl rfl)⟩

theorem source_case_with_mixed (prior : NativeInputWithMixed input) (ok : (prepare input none).isSome) :
    ∃ d : Case, d.source = input ∧ Case.fromSource input = some d ∧
      d.route.lowered = false ∧ (d.claim = .refined ∨ d.claim = .relative ∨ d.claim = .mixed) := by
  obtain ⟨d,rfl,native,claim⟩ := native_case prior ok
  exact ⟨d,rfl,d.roundtrip,native,claim.imp_right (Or.imp_right And.left)⟩

theorem source_case (prior : NativeInput input) (ok : (prepare input none).isSome) :
    ∃ d : Case, d.source = input ∧ Case.fromSource input = some d ∧
      d.route.lowered = false ∧ (d.claim = .refined ∨ d.claim = .relative) := by
  obtain ⟨d,rfl,native,claim⟩ := native_case prior.withMixed ok
  exact ⟨d,rfl,d.roundtrip,native,claim.imp_right fun h => h.resolve_right fun mix => mix.2 prior⟩

-- Source solving and padded admission are independent for ordinary
-- application and class plans. A deterministic refusal by either stage is
-- outside the requests admitted to a mixed policy.
theorem search_iff (h : Suite) :
    (prepare input none).isSome ∧ (Case.fromSource input).isSome ↔
      ∃ j, GoldLFSearch.writer h .padded input = .ok j := by
  constructor
  · rintro ⟨ok,available⟩
    obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp available
    have same : d.source = input := by
      unfold Case.fromSource at hit
      obtain ⟨⟨⟨_,_⟩,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp next
      cases done
      rfl
    subst input
    exact (ready_iff d h).mp ok
  · rintro ⟨j,ready⟩
    cases found : prepare input none with
    | none =>
      obtain ⟨reason,fail⟩ := (early found).1
      have no : GoldLFSearch.writer h .padded input = .error reason := fail h
      rw [no] at ready
      contradiction
    | some result =>
      obtain ⟨text,full⟩ := result
      obtain ⟨⟨claim,built⟩,_,writer⟩ := projected found
      refine ⟨rfl,?_⟩
      cases selected : GoldAdmission.select .padded text with
      | none =>
        obtain ⟨_,decoded,_⟩ := (GoldLFAdmission.source built).2
        have bound := (GoldWire.canonical decoded).1
        have actual := (writer h).symm.trans ready
        simp [GoldAdmission.prepareWriter,GoldVerifierInput.decode_iff.mpr bound,
          GoldAdmission.routeBytes,selected] at actual
      | some r =>
        let d : Case := ⟨input,claim,text,built,r,selected⟩
        exact Option.isSome_iff_exists.mpr ⟨d,d.roundtrip⟩

theorem native_search_iff_with_mixed (h : Suite) (prior : NativeInputWithMixed input) :
    (prepare input none).isSome ↔ ∃ j, GoldLFSearch.writer h .padded input = .ok j := by
  rw [← search_iff]
  refine ⟨fun ok => ⟨ok,?_⟩,And.left⟩
  obtain ⟨d,_,built,_⟩ := source_case_with_mixed prior ok
  exact Option.isSome_iff_exists.mpr ⟨d,built⟩

theorem native_search_iff (h : Suite) (prior : NativeInput input) :
    (prepare input none).isSome ↔ ∃ j, GoldLFSearch.writer h .padded input = .ok j :=
  native_search_iff_with_mixed h prior.withMixed

theorem usable :
    (link c).ready (pack c.source req) ↔ (prepare c.source req).isSome := by
  unfold pack
  cases hit : prepare c.source req with
  | some result =>
    obtain ⟨text,full⟩ := result
    exact iff_of_true (at_case c hit).2.1 rfl
  | none =>
    refine iff_of_false ?_ (by decide)
    rintro ⟨_,read,_⟩
    change GoldWriterInput.parse c.text.toUTF8 ByteArray.empty = _ at read
    rw [empty_parse] at read
    contradiction

theorem issue_eq (h : Suite) (tape : Bytes) (req : Request) :
    attempt c.source h tape req = (link c).issue (pack c.source req) h tape := by
  unfold pack
  cases hit : prepare c.source req with
  | none => exact ((early hit).2 h tape).trans (empty_issue c h tape).symm
  | some result =>
    obtain ⟨text,full⟩ := result
    have dispatch : attempt c.source h tape req =
        (job c.source h req).toOption.bind (fun j => GoldWriterInput.run j tape) := by
      cases req <;> rfl
    rw [dispatch,(at_case c hit).2.2 h]
    rfl

-- The program run by the verifier is independent of the assignment
-- interface. Keep the original graph experiment's exact strategy.
private theorem audit_same (client : LinkedBatch.Client A) (r : Nat) (rev : List Bool) :
    LinkedBatch.audit (link c) client r rev = LinkedBatch.audit c.link client r rev := by
  induction client generalizing r rev with
  | stop => rfl
  | ask q next ih =>
    rw [LinkedBatch.audit,LinkedBatch.audit]
    exact congrArg (BatchAdaptive.Observer.ask q) (funext fun b => ih b r rev)
  | attempt next ih =>
    cases r with
    | zero => rfl
    | succ n =>
      rw [LinkedBatch.audit,LinkedBatch.audit]
      congr 1
      funext file
      congr 1
      funext ok
      exact ih file ok n _

theorem strategy_same (r : Nat) (caller : Caller B A) :
    strategy (link c) r caller = strategy c.link r caller :=
  funext fun _ => audit_same c _ _ _

private def asRecords (choose : Policy B) : LinkedBatch.Policy B :=
  fun past => pack c.source (choose past)

noncomputable section
variable (r : Nat) (pre : Program B) (caller : Caller B A)
    (s : Space c.route.plan) (choose : Policy B)

def actual :=
  s.suites.flatMap fun x =>
    (times r (byteTapes c.route.plan)).map fun ts =>
      execute pre (strategy c.link r caller) (hashes x)
        (ts.map fun tape past => attempt c.source (hashes x) tape (choose past))

def Allowed :=
  ∀ out ∈ actual c r pre caller s choose, ∀ left file right,
    out.2.1 = left ++ .release file :: right →
      (prepare c.source (choose (out.1,left))).isSome

theorem all_graphs (graphs : LinkedBatch.Policy B) :
    actual c r pre caller s (fun past => some (graphs past)) =
      LinkedBatch.real c.link s r pre (strategy c.link r caller) graphs := rfl

theorem graphs_iff (graphs : LinkedBatch.Policy B) :
    Allowed c r pre caller s (fun past => some (graphs past)) ↔
      LinkedBatch.Allowed c.link s r pre (strategy c.link r caller) graphs := Iff.rfl

theorem all_solved (yes : (prepare c.source none).isSome) :
    Allowed c r pre caller s (fun _ => none) := fun _ _ _ _ _ _ => yes

private theorem actual_eq :
    actual c r pre caller s choose =
      LinkedBatch.real (link c) s r pre (strategy (link c) r caller) (asRecords c choose) := by
  rw [strategy_same,actual]
  simp only [issue_eq c]
  rfl

private theorem allowed_iff :
    Allowed c r pre caller s choose ↔
      LinkedBatch.Allowed (link c) s r pre (strategy (link c) r caller) (asRecords c choose) := by
  simp only [Allowed,actual_eq c r pre caller s choose,
    LinkedBatch.Allowed,LinkedBatch.AtRequests,asRecords,List.nil_append,usable c]

-- The public case, suite population and simulation are all fixed
-- before quantifying over policies. Visible data includes the source,
-- the effective statement, the prelude and the ordered reader logs.
def Bound (sim : List (View B A)) (e extra : Nat) : Prop :=
  let showAll := visible (A:=A) (B:=B) c.link
  SimulationBatchPrivacy.Bound (link c) r pre caller s sim e extra ∧
    (∀ policy, Allowed c r pre caller s policy →
      let out := actual c r pre caller s policy
      0 < out.length ∧
      (∀ v ∈ out, ∃ h, NativeJoint.Xof h ∧ LinkedBatch.Recorded c.link r h v ∧
        ∀ f ∈ LinkedBatch.released v.2.1, LinkedBatch.accepts c.link h f = f.isSome) ∧
      Close 1 (e+extra) (out.map showAll) (sim.map showAll)) ∧
    ∀ left right, Allowed c r pre caller s left → Allowed c r pre caller s right →
      Close 1 (2*e)
        ((actual c r pre caller s left).map showAll) ((actual c r pre caller s right).map showAll)

private theorem transfer {sim : List (View B A)} {e extra : Nat}
    (base : SimulationBatchPrivacy.Bound (link c) r pre caller s sim e extra) :
    Bound c r pre caller s sim e extra := by
  refine ⟨base,?_,?_⟩
  · intro policy ok
    have allowed := (allowed_iff c r pre caller s policy).mp ok
    obtain ⟨size,honest,_⟩ := base.1.2.2.2.1 _ allowed
    rw [actual_eq c r pre caller s policy]
    refine ⟨size,?_,base.2.2.2.2 _ allowed⟩
    intro out mem
    obtain ⟨x,_,_,recorded,accept,_⟩ := honest _ mem
    exact ⟨_,NativeWorld.xof x,recorded,accept⟩
  · intro left right a b
    rw [actual_eq c r pre caller s left,actual_eq c r pre caller s right]
    exact base.1.2.2.2.2 _ _
      ((allowed_iff c r pre caller s left).mp a)
      ((allowed_iff c r pre caller s right).mp b)

theorem audited (old : List Bytes)
    (first : ∃ req, (prepare c.source req).isSome) {Q N : Nat}
    (prior : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → LinkedBatch.Calls (caller (pre.run h)) r N) :
    let read := N + r*GoldFinish.perFile 256
    let total := Q + read
    SimulationBatchBytes.size c.route.plan r total 256 ≤ r*491813184 + 32*total ∧
    GoldShared.Eventually fun support horizon =>
      ∃ space : Space c.route.plan, space.support = support ∧ space.blocks = horizon ∧
      let f := LinkedBatch.priced (link c) r pre caller prior later
      BatchRelease.Logs f space ∧ BatchRelease.Stable c.route.admitted.val space ∧
      Bound c r pre caller space
        (SimulationBatchBytes.distribution c.route.admitted.val space r total 256 pre
          (strategy c.link r caller))
        (margin r Q read old.length) (r * (2*GoldWriterScan.overhead 256)) := by
  obtain ⟨req,ready⟩ := first
  obtain ⟨size,names,width,all⟩ := SimulationBatchPrivacy.audited (link c) r pre caller old
    ⟨_,(usable c).mpr ready⟩ prior later
  refine ⟨size,names,width,?_⟩
  intro support horizon sub room
  obtain ⟨space,same,blocks,logs,stable,law⟩ := all sub room
  refine ⟨space,same,blocks,logs,stable,?_⟩
  rw [← strategy_same]
  exact transfer c r pre caller space law

-- A direct comparison between an adaptive graph supplier and repeated
-- source-only search. The simulator error is charged to neither writer.
theorem compare {sim : List (View B A)} {e extra : Nat}
    (law : Bound c r pre caller s sim e extra)
    (solved : (prepare c.source none).isSome)
    (graphs : LinkedBatch.Policy B)
    (ok : LinkedBatch.Allowed c.link s r pre (strategy c.link r caller) graphs) :
    let showAll := visible (A:=A) (B:=B) c.link
    Close 1 (2*e)
      ((LinkedBatch.real c.link s r pre (strategy c.link r caller) graphs).map showAll)
      ((actual c r pre caller s (fun _ => none)).map showAll) :=
  law.2.2 (fun past => some (graphs past)) _ ((graphs_iff c r pre caller s graphs).mpr ok)
    (all_solved c r pre caller s solved)

end

#print axioms early
#print axioms projected
#print axioms prepared
#print axioms usable
#print axioms issue_eq
#print axioms ready_iff
#print axioms NativeInput.withMixed
#print axioms NativeInputWithMixed.mixed
#print axioms source_case_with_mixed
#print axioms source_case
#print axioms search_iff
#print axioms native_search_iff_with_mixed
#print axioms native_search_iff
#print axioms strategy_same
#print axioms all_graphs
#print axioms graphs_iff
#print axioms all_solved
#print axioms audited
#print axioms compare
end No.GoldLFSearchPrivacy

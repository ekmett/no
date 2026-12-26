import RefinedAdmission
import GoldRefinementTyping
import GoldModulesBatch
import ModuleClassReachability

/- A compiled class refinement fixes the data block, requested
   observations and the allowed operations before any proof bytes arrive.
   Replay, one attempted release and an adaptive batch each use their
   own existing observer model. -/
namespace No.RefinedCorrect
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram target valuesText)
open GoldModules (Established Holds RefinedEvidence Projection TypedOpening)
open NativeWorld (hashes pool)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open Encoding (Bytes)
open GoldProtocol (Mode)
open Distance (count)

variable {snap : Snapshot} {t : Target snap} {r : RefinedProgram snap t.src}

-- Reachability asks for one nonempty word of arbitrary length.
-- Each input follows this word to its own requested output.
def Reachable {src} (r : RefinedProgram snap src) :=
  ∃ js, (∀ p ∈ r.request.samples.pairs, PathTape.Path r.inventory.edges p.1 js p.2) ∧ js ≠ []

-- One function computes all the requested results. Varying the
-- introduction at any proof leaf preserves the original goal.
structure Solution {src} (r : RefinedProgram snap src) (e : Index.Proof) (f : Explicit.Raw) : Prop where
  path : ∃ js short,
    (∀ p ∈ r.request.samples.pairs, PathTape.Path r.inventory.edges p.1 js p.2) ∧
    js ≠ [] ∧ js.length ≤ r.inventory.horizon ∧ (short = true → js.length = 1) ∧
    e = ModuleClassPath.typed r.inventory js short ∧ f = ModuleClassPath.raw r.inventory js short ∧
    ∀ j ∈ js, GoldModules.Authorized r.request r.certificate r.inventory.dict j
  computed : ∀ xy ∈ r.request.keys.pairs,
    Eliminators.Forward (ClassEvaluation.environment r.certificate.registration)
      (.app f (.atom xy.1)) (.atom xy.2)
  evidence : RefinedEvidence r.request r.certificate r.inventory e f
  typing : let q := r.request
           let k := EventText.Classes.foundationKeys r.certificate.registration
           ∀ i : q.points.Intro, RefineClosed.Typing q r.certificate
             (q.points.goal k q.color).1 (i.term k q.color f).1

def Realized {src} (r : RefinedProgram snap src) := ∃ e f, Solution r e f

variable (built : target snap = some t) (front : t.front = .refined r)

include front

private theorem label : GoldModules.classify t = .refined :=
  (GoldModules.classify_refined t).mpr ⟨r,front⟩

-- A successful original candidate fixes the whole program, including
-- the inverse that recovers an assignment from an LF caller.
theorem preserved {previous : ModuleApplications.Candidate snap r.request r.certificate}
    (ok : ModuleApplications.candidate snap r.request r.certificate .original = some previous) :
    r.program = previous.typed.q ∧ t.tape = previous.output.tape ∧ t.text = previous.output.text := by
  have picked := r.selection
  rw [ModuleApplications.selectInventory,ModuleApplications.original_preserved ok,
    Option.map_some] at picked
  obtain ⟨inv,program,compiled,out⟩ := previous
  change some inv = some r.inventory at picked
  cases Option.some.inj picked.symm
  cases Option.some.inj (r.built.symm.trans compiled)
  have same : t.tape = out.tape := by
    rw [t.tagged,front,out.tagged]
    rfl
  exact ⟨rfl,same,t.rendered.trans ((congrArg Compare.render same).trans out.rendered.symm)⟩

-- Identify the existential claim's entire registration with the one
-- recovered from these public files, including its transition table.
theorem holds_iff : Holds snap .refined ↔ Realized r := by
  constructor
  · intro claim
    obtain ⟨src,q,c,inv,e,f,origin,valid,typed⟩ := claim.refinement
    cases Option.some.inj (t.resolved.symm.trans origin.resolved)
    cases Option.some.inj (r.parsed.symm.trans origin.parsed)
    cases Option.some.inj (r.prepared.symm.trans origin.prepared)
    cases Option.some.inj (r.selection.symm.trans origin.selection)
    exact ⟨e,f,valid.sequence origin,valid.computed,valid,typed⟩
  · rintro ⟨e,f,solution⟩
    have source := GoldModules.admissible t
    unfold GoldModules.Admitted at source
    rw [front] at source
    exact ⟨t.src,r.request,r.certificate,r.inventory,e,f,source,solution.evidence⟩

include built

theorem established_iff : Established snap ↔ Reachable r :=
  (GoldModules.established_iff built).trans (ModuleClassPath.snapshot_iff front)

theorem reachable_iff : Reachable r ↔ Realized r := by
  constructor
  · intro path
    have claim := ((established_iff built front).mpr path).claim built
    rw [label front] at claim
    exact (holds_iff front).mp claim
  · rintro ⟨_,_,solution⟩
    obtain ⟨js,_,path,ne,_⟩ := solution.path
    exact ⟨js,path,ne⟩

theorem unreachable (no : ¬ Reachable r) (mode : Mode) (obs : GoldFinish.Observer) :
    GoldSpine.ObserverBound (GoldModules.monitor snap mode obs)
      (GoldModules.Accepts snap mode obs) := by
  have absent := mt (established_iff built front).mp no
  simpa only [absent,not_false_eq_true,and_true] using GoldModules.sound snap mode obs

-- Charge false mixed LF reports to the source reader's own monitor.
theorem reports (mode : Mode) (obs : GoldFinish.Observer) :
    GoldSpine.ObserverBound (GoldModules.monitor snap mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ claim reader,
        GoldModules.prepareClaim (hashes ω) 256 mode snap = .ok (claim,reader) ∧
        reader.run b = true ∧ ¬ (claim = .refined ∧ Realized r)) := by
  have law := GoldModules.claim_sound snap mode obs
  refine ⟨law.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) law.2⟩
  rintro ω _ ⟨b,sent,claim,reader,ready,pass,bad⟩
  obtain ⟨_,same,rfl,_⟩ := GoldModules.prepareClaim_iff.mp ready
  cases Option.some.inj (built.symm.trans same)
  refine ⟨b,sent,_,reader,ready,pass,fun ok => bad ⟨label front,(holds_iff front).mp ?_⟩⟩
  rwa [label front] at ok

-- Projecting a graph is unnecessary for recovering the actual program
-- chosen by the assignment of this source-only plan.
omit built in
theorem assignment {words xs} (ok : Record.check t.tape words = true)
    (ready : Record.prepare t.program.tape words = some xs) :
    Solution r (r.program.evidence (Record.values xs)) (r.typed.rawF (Record.values xs)) := by
  have checked := t.checked.mp ok
  unfold Target.program at ready checked
  rw [front] at ready checked
  have source := GoldModules.admissible t
  unfold GoldModules.Admitted at source
  rw [front] at source
  have valid := GoldModules.refined_evidence (frame := ModuleFrame.frame snap) r ready checked
  exact ⟨valid.sequence source,valid.computed,valid,valid.typing source⟩

-- Take the actual cells returned by preparation, including those in a
-- TypedOpening. The recovered proof and raw function use those cells.
omit built in
theorem recovered {dag full words xs} (p : Projection dag full t words)
    (ready : Record.prepare t.program.tape words = some xs) :
    Solution r (r.program.evidence (Record.values xs)) (r.typed.rawF (Record.values xs)) :=
  assignment front p.checked ready

-- Preparation of the byte writer is equivalent to an exact, typed
-- opening of this target. A path alone need not supply a graph file.
def TypedInput (t : Target snap) (r : RefinedProgram snap t.src) (graph : ByteArray) :=
  ∃ dag full words, GoldSpine.Original graph dag ∧
    valuesText dag snap = some full ∧ RefineClosed.check t.src dag = true ∧
    Projection dag full t words ∧ TypedOpening t r dag words

-- The original candidate includes the frame, tag and final decoder.
-- Every reader is prepared for its selected text before it sees proof
-- bytes. Every graph the writer accepts opens that same typed program.
theorem public_choice :
    (r.inventory.policy = .tight ↔
      ModuleApplications.candidate snap r.request r.certificate .original = none) ∧
    (∀ hash fuel mode, GoldModules.prepareClaim hash fuel mode snap =
      .ok (.refined,GoldVerifierInput.reader hash fuel mode t.text)) ∧
    ∀ graph text full, GoldModulesWriter.project snap graph = some (text,full) →
      text = t.text ∧ ∃ dag words, GoldSpine.Original graph dag ∧
        valuesText dag snap = some full ∧ RefineClosed.check t.src dag = true ∧
        Projection dag full t words ∧ TypedOpening t r dag words := by
  refine ⟨ModuleApplications.policy_iff r.selection,?_,?_⟩
  · intro hash fuel mode
    exact GoldModules.prepareClaim_iff.mpr ⟨t,built,(label front).symm,rfl⟩
  intro graph text full made
  obtain ⟨dag,raw,same,values,checked⟩ :=
    GoldModulesWriter.project_direct built (label front) made
  obtain ⟨_,words,p⟩ := GoldModules.projected values
  cases Option.some.inj (built.symm.trans p.built)
  exact ⟨same,dag,words,raw,values,checked,p,p.typing front⟩

theorem projected (graph : ByteArray) :
    (GoldModulesWriter.project snap graph).isSome = true ↔ TypedInput t r graph := by
  constructor
  · intro ok
    obtain ⟨⟨text,full⟩,made⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨_,dag,words,raw,values,checked,p,typed⟩ :=
      (public_choice built front).2.2 graph text full made
    exact ⟨dag,full,words,raw,values,checked,p,typed⟩
  · rintro ⟨dag,full,_,raw,values,_,p,_⟩
    exact Option.isSome_iff_exists.mpr
      ⟨(t.text,full),GoldModulesWriter.project_iff.mpr ⟨dag,raw,p.plan,values⟩⟩

theorem prepared (graph : ByteArray) (hash : Suite) (fuel : Nat) :
    (∃ job, GoldModulesWriter.prepare hash fuel .padded snap graph = .ok job) ↔
      TypedInput t r graph := by
  rw [FlowBound.padded_graph t built (label front),← projected built front,
    Option.isSome_iff_exists]
  exact ⟨fun ⟨x,y,hit⟩ => ⟨(x,y),hit⟩,fun ⟨⟨x,y⟩,hit⟩ => ⟨x,y,hit⟩⟩

-- No choice of private file can compensate for a missing path.
theorem no_job (no : ¬ Reachable r) (graph : ByteArray) (hash : Suite) (fuel : Nat) :
    (GoldModulesWriter.prepare hash fuel .padded snap graph).toOption = none := by
  cases hit : GoldModulesWriter.prepare hash fuel .padded snap graph with
  | error _ => rfl
  | ok job =>
    obtain ⟨_,_,_,_,_,_,p,_⟩ := (prepared built front graph hash fuel).mp ⟨_,hit⟩
    exact (no ((established_iff built front).mp p.established)).elim

-- Distinct outputs for one input are incompatible even when each leaf
-- has a path of its own. The same sequence drives every observation.
theorem conflict {i x y : Nat} (first : (i,x) ∈ r.request.samples.pairs)
    (second : (i,y) ∈ r.request.samples.pairs) (different : x ≠ y) :
    (∀ graph hash fuel, (GoldModulesWriter.prepare hash fuel .padded snap graph).toOption = none) ∧
      ∀ mode obs, GoldSpine.ObserverBound (GoldModules.monitor snap mode obs)
        (GoldModules.Accepts snap mode obs) := by
  have impossible : ¬ Reachable r := by
    rintro ⟨_,paths,_⟩
    exact different (ObservationHorizon.consistent
      (fun _ _ => r.inventory.deterministic) paths first second)
  exact ⟨no_job built front impossible,unreachable built front impossible⟩

-- A successful call to the real writer identifies the bytes it used,
-- the exact assignment of the original LF caller and the reader verdict.
theorem issued {graph : ByteArray} {hash : Suite} {tape proof : Bytes}
    (law : NativeJoint.Xof hash)
    (hit : GoldModulesWriter.issue hash .padded snap graph tape = some proof) :
    GoldModules.read snap .padded hash proof = true ∧
    ∃ dag full words, GoldSpine.Original graph dag ∧
      valuesText dag snap = some full ∧ RefineClosed.check t.src dag = true ∧
      Projection dag full t words ∧ TypedOpening t r dag words ∧
      GoldProducer.issue hash .padded t.text.toUTF8 full.toUTF8 tape = some proof := by
  obtain ⟨dag,full,_,words,raw,other,values,checked,p,typed,exactBytes⟩ :=
    GoldModulesWriter.issue_typing built (label front) hit
  cases ModuleApplications.Front.refined.inj (front.symm.trans other)
  exact ⟨(GoldModulesWriter.verified law hit).1,dag,full,words,
    raw,values,checked,p,typed,exactBytes⟩

-- On these worlds every emitted packet is accepted. Therefore the
-- non-delivery count charges precisely refusals by the graph writer.
omit front in
private theorem refused {dag full : String} (ok : valuesText dag snap = some full)
    (z : NativeWorld.Tape × Bytes) :
    GoldModulesWriter.issue (hashes z.1) .padded snap dag.toUTF8 z.2 = none ↔
      ¬ GoldModules.Delivered snap t.text.toUTF8 full.toUTF8 .padded (hashes z.1) z.2 := by
  rw [← GoldModulesWriter.delivered_iff ok built]
  cases hit : GoldModulesWriter.issue (hashes z.1) .padded snap dag.toUTF8 z.2 with
  | none => simp
  | some b => simp [(GoldModulesWriter.verified (NativeWorld.xof z.1) hit).1]

noncomputable section
set_option exponentiation.threshold 520
open SimulationVerify (after accepted emitted)
variable {A B : Type} {Q N : Nat}

-- One simulator per support and horizon, fixed before any graph is
-- chosen. Its views include the probe, reader calls and possible
-- refusal. The denominator belongs to the padded writer population.
theorem release (history : List Bytes) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)
    (prior : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) :
    ∃ src : GoldShared.PaddedSource t.tape t.text,
      GoldPaddedWriter.source 256 t.text = some ⟨t.tape,src.val⟩ ∧
      GoldShared.Eventually fun s h =>
        ∃ space : SingleRelease.Space t.tape, space.support = s ∧ space.blocks = h ∧
        let worlds := pool s h
        let trials := GoldPaddedRate.population t.tape worlds
        let profile := SimulationVerify.profile src.val before probe prior later
        let sim := SimulationDemand.ideal profile.N before (after src.val probe) src.val space
        let err := GoldWriterRelease.cost history profile 256
        let refuse := GoldPaddedRate.price worlds.length (2^20+68)
        ∀ graph, (GoldModulesWriter.project snap graph).isSome = true →
          let writer := fun hash => GoldModulesWriter.issue hash .padded snap graph
          let out := GoldProjection.Observations (GoldModules.read snap) writer
            src before probe space
          TypedInput t r graph ∧
          0 < sim.length ∧ 0 < out.length ∧ out.length = trials.length ∧
          2^256 * worlds.length * count trials (fun z => writer (hashes z.1) z.2 = none) ≤
            refuse * trials.length ∧
          LateMask.Close 1 err out sim ∧
          (∀ v ∈ out, accepted v = emitted v) ∧
          ∀ v ∈ out ++ sim, ∃ hash, NativeJoint.Xof hash ∧
            v.2.2 = (after src.val probe v.1 v.2.1).run hash ∧
            accepted v = (v.2.1.map (fun b => GoldModules.read snap .padded hash b)).getD false := by
  obtain ⟨c,parsed,fields⟩ := FlowBound.padded_source t r front 256
  let src : GoldShared.PaddedSource t.tape t.text := ⟨c,fields⟩
  obtain ⟨base,blocks,all⟩ := GoldModules.padded_rate built src history before probe prior later
  refine ⟨src,parsed,base,blocks,?_⟩
  intro s h sub room
  obtain ⟨space,same,size,uniform⟩ := all sub room
  refine ⟨space,same,size,?_⟩
  intro worlds trials profile sim err refuse graph ok writer out
  have typed := (projected built front graph).mp ok
  refine ⟨typed,?_⟩
  obtain ⟨dag,full,_,original,values,_⟩ := typed
  have actual : out = GoldWire.observations src.val before probe t.text.toUTF8
      full.toUTF8 none space := by
    unfold out writer
    rw [← original.2]
    exact GoldModulesWriter.observations_eq values built src before probe space
  have loss : (fun z : NativeWorld.Tape × Bytes => writer (hashes z.1) z.2 = none) =
      (fun z => ¬ GoldModules.Delivered snap t.text.toUTF8 full.toUTF8 .padded (hashes z.1) z.2) := by
    funext z
    unfold writer
    rw [← original.2]
    exact propext (refused built values z)
  rw [actual,loss]
  exact uniform dag full values

end

-- For an adaptive caller require a typed graph only in actual request
-- positions. A release event with no file still occupies one such position.
-- This theorem uses the batch simulator and its own query budget.
theorem batch {A B : Type} (attempts : Nat) (before : Program B)
    (caller : LinkedBatch.Caller B A) (history : List Bytes)
    (first : ∃ graph, (GoldModulesWriter.project snap graph).isSome = true)
    {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : ∀ h, NativeJoint.Xof h → LinkedBatch.Calls (caller (before.run h)) attempts N) :
    ∃ src : GoldShared.PaddedSource t.tape t.text,
      let c : GoldModulesBatch.Case := ⟨snap,t,built,src⟩
      GoldModulesBatch.Case.fromSnapshot snap = some c ∧
      GoldShared.Eventually fun support horizon =>
        ∃ space : SingleRelease.Space t.tape,
          space.support = support ∧ space.blocks = horizon ∧
          let strategy := LinkedBatch.strategy c.link attempts caller
          (∀ choose, LinkedBatch.Allowed c.link space attempts before strategy choose ↔
            ∀ out ∈ LinkedBatch.real c.link space attempts before strategy choose,
              ∀ left file right, out.2.1 = left ++ .release file :: right →
                TypedInput t r (choose (out.1,left))) ∧
          LinkedBatch.Privacy c.link space attempts before caller
            (LinkedBatch.margin attempts Q (N + attempts*GoldFinish.perFile 256) history.length) := by
  obtain ⟨src⟩ := FlowBound.certified t (label front)
  let c : GoldModulesBatch.Case := ⟨snap,t,built,src⟩
  obtain ⟨base,blocks,all⟩ :=
    GoldModulesBatch.audited c attempts before caller history first early later
  refine ⟨src,c.roundtrip,base,blocks,?_⟩
  intro support horizon sub room
  obtain ⟨space,same,size,privacy⟩ := all sub room
  refine ⟨space,same,size,?_,privacy⟩
  intro choose
  constructor
  · intro allowed out hit left file right atFile
    exact (projected built front _).mp (allowed out hit left file right atFile)
  · intro typed out hit left file right atFile
    exact (projected built front _).mpr (typed out hit left file right atFile)

#print axioms preserved
#print axioms holds_iff
#print axioms established_iff
#print axioms reachable_iff
#print axioms unreachable
#print axioms reports
#print axioms public_choice
#print axioms projected
#print axioms assignment
#print axioms recovered
#print axioms prepared
#print axioms no_job
#print axioms conflict
#print axioms issued
#print axioms release
#print axioms batch
end No.RefinedCorrect

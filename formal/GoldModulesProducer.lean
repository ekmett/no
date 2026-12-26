import GoldProjection
import ModuleClosedSound
import GoldModulesSound
import GoldModulesWriter

/- A successful graph projection fixes the original graph assignment and the
   exact writer input before the hash suite and random tape are chosen.
   The source-only reader has no access to the graph or the assignment. -/
namespace No.GoldModules
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target valuesText)
open Encoding (Bytes)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldShared (PlainSource PaddedSource)

variable {snap : Snapshot} {dag full : String} {t : Target snap} {words : List Nat}

structure Projection (dag full : String) (t : Target snap) (words : List Nat) : Prop where
  built : target snap = some t
  plan : GoldModules.plan snap = some t.text
  linked : ModuleApplications.linkText snap t.text full (some dag) = true
  original : ∃ g xs, t.readGraph dag = some g ∧
    Record.prepare t.program.tape words = some xs ∧
    Record.check t.program.tape words = true ∧
    Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
    t.program.Reads g (Record.values xs) ∧ t.program.Annotated g (Record.values xs) ∧
    t.program.Valid (Record.values xs)
  spelling : full = GoldValues.render words
  checked : Record.check t.tape words = true
  parsed : GoldWriterInput.parse t.text.toUTF8 full.toUTF8 = .ok (t.text,words)
  size : full.toUTF8.size ≤ 638984

theorem projected (ok : valuesText dag snap = some full) :
    ∃ t : Target snap, ∃ words, Projection dag full t words := by
  simp [valuesText,Target.record,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,built,g,graph,o,opened,read,rfl⟩ := ok
  have fit := (GoldWire.canonical t.decoded).1
  have checked := t.checked.mpr o.checked
  exact ⟨t,o.words,built,plan_iff.mpr ⟨t,built,rfl⟩,
    ModuleApplications.graph_iff.mpr ⟨t,built,rfl,g,graph,o,opened,read⟩,
    ⟨g,o.xs,graph,o.ready,o.checked,
      by rw [t.tagged]; exact ModuleTag.prepared t.valid o.ready,
      o.origin,t.program.annotation opened,
      t.program.sound o.ready o.checked⟩,
    rfl,checked,GoldValues.accepted fit.1 fit.2 t.decoded checked,
    (GoldValues.encoded t.decoded checked).1⟩

abbrev Delivered (snap : Snapshot) := GoldProjection.Delivered (read snap)

private theorem publicPlan (built : target snap = some t) :
    GoldProjection.Public t.tape t.text (read snap) :=
  ⟨t.decoded,read_eq built⟩

variable {hash : Suite}

/-- No support assumption is needed to check a proof the writer actually returned. -/
theorem issued (ok : valuesText dag snap = some full) {text : String}
    (rendered : ModuleApplications.planText snap = some text) {mode : Mode} {tape proof : Bytes}
    (law : NativeJoint.Xof hash)
    (hit : GoldProducer.issue hash mode text.toUTF8 full.toUTF8 tape = some proof) :
    read snap mode hash proof = true := by
  obtain ⟨t,_,p⟩ := projected ok
  simp [ModuleApplications.planText,p.built] at rendered
  subst text
  exact (publicPlan p.built).issued law hit

private theorem same_caller (c : EventText.DefinitionChain.HeaderCertificate dag) {v : Values}
    (nonempty : t.assembly.defs ≠ []) (header : c.header = t.assembly.header)
    (annotation : t.program.Annotated c.state.graph v) :
    ∃ q, t.program = .mixed q ∧ ModuleDeclarations.Derived t.assembly q ∧
      q.evidence v = c.caller.term := by
  have declarations := t.declarations
  cases program : t.program with
  | core =>
    rw [program] at declarations
    exact (nonempty declarations).elim
  | mixed q =>
    rw [program] at declarations annotation
    obtain ⟨globals,goal,profile,e,found,eq⟩ := annotation
    have model := c.profile
    rw [header] at model
    have term : ((IndexEvents.model t.assembly.header c.state.graph).bind
        fun st => (IndexEvents.program st).map IndexEvents.Program.term) = some c.caller.term := by
      simp [model,c.annotated]
    simp [IndexEvents.model,profile,found] at term
    exact ⟨q,rfl,Or.resolve_left declarations nonempty,eq.trans term⟩

namespace Projection
variable (p : Projection dag full t words)
include p

theorem graph_bytes : GoldSpine.Original dag.toUTF8 dag := by
  obtain ⟨_,_,opened,_⟩ := p.original
  exact ⟨⟨by rw [String.size_toUTF8]; exact t.graph_size opened,Utf8.roundtrip dag⟩,rfl⟩

-- Retain the ordinary graph reading when the source has only declarations.
theorem signature (empty : t.assembly.defs = []) :
    ∃ g xs, EventText.readGraph t.assembly.header dag = some g ∧
      Record.prepare t.program.tape words = some xs ∧
      Record.check t.program.tape words = true ∧
      Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
      t.program.Reads g (Record.values xs) ∧ t.program.Annotated g (Record.values xs) ∧
      t.program.Valid (Record.values xs) := by
  obtain ⟨g,xs,opened,rest⟩ := p.original
  rcases t.readGraph_iff.mp opened with ⟨_,raw⟩ | ⟨nonempty,_⟩
  · exact ⟨g,xs,raw,rest⟩
  exact (nonempty empty).elim

-- The declaration certificate and the projected assignment refer to
-- the identical graph. The plan reconstructs the checked caller term.
-- The certificate also accounts for the bodies absent from that graph.
open EventText in
theorem derived (nonempty : t.assembly.defs ≠ []) :
    ∃ (c : DefinitionChain.HeaderCertificate dag) (xs : List Nat) (body : Explicit.Raw),
      c.header = t.assembly.header ∧ c.defs = t.assembly.defs ∧
      t.readGraph dag = some c.state.graph ∧
      ModuleClosed.verify t.assembly dag = some c.state.goal ∧
      Record.prepare t.program.tape words = some xs ∧
      Record.check t.program.tape words = true ∧
      Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
      t.program.Reads c.state.graph (Record.values xs) ∧
      t.program.Annotated c.state.graph (Record.values xs) ∧
      t.program.Valid (Record.values xs) ∧
      (∃ q, t.program = .mixed q ∧ ModuleDeclarations.Derived t.assembly q ∧
        q.evidence (Record.values xs) = c.caller.term) ∧
      (∀ d ∈ c.defs, ModuleAssembly.Declared t.src d) ∧
      c.state.graph.expand 256 c.state.graph.root = some body ∧
      ModuleClosed.Scoped t.assembly c.state.graph body ∧
      Usage.run c.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, IndexPositive.Meaning t.assembly.header v R ρ c.state.goal δ μ) ∧
      IndexPositive.blocked t.assembly.header c.state.goal = false := by
  obtain ⟨g,xs,opened,ready,pass,tagged,reads,annotated,valid⟩ := p.original
  rcases t.readGraph_iff.mp opened with ⟨empty,_⟩ | ⟨_,sites,goal,graph,checked⟩
  · exact (nonempty empty).elim
  obtain ⟨c,body,h,defs,rfl,verified⟩ := ModuleClosed.verified checked
  have same := c.graphRead
  rw [h,defs,graph] at same
  cases Option.some.inj same
  refine ⟨c,xs,body,h,defs,opened,checked,ready,pass,tagged,reads,annotated,valid,
    same_caller (t := t) c nonempty h annotated,?_,verified⟩
  rw [defs]
  exact ModuleAssembly.assembled_body t.assembled

theorem plain (src : PlainSource t.tape t.text) (law : NativeJoint.Xof hash) :
    GoldProjection.Plain (read snap) full words src hash :=
  (publicPlan p.built).plain p.checked p.parsed src law

theorem padded (src : PaddedSource t.tape t.text) (law : NativeJoint.Xof hash) :
    GoldProjection.Padded (read snap) full words src hash :=
  (publicPlan p.built).padded p.checked p.parsed src law

theorem established : Established snap :=
  (established_iff p.built).mpr ⟨words,p.checked⟩

end Projection

theorem assignment (built : target snap = some t)
    (ok : valuesText dag snap = some full) :
    GoldWire.Assignment t.text.toUTF8 t.text t.tape full.toUTF8 := by
  obtain ⟨u,xs,p⟩ := projected ok
  cases Option.some.inj (p.built.symm.trans built)
  exact ⟨xs,p.parsed,p.checked⟩

variable (built : target snap = some t)
include built

theorem plain_rate (src : PlainSource t.tape t.text) :
    GoldProjection.PlainRate (read snap)
      (fun dag => valuesText dag snap) t.tape t.text :=
  (publicPlan built).plain_rate (assignment built) src

theorem padded_rate {A B : Type} (src : PaddedSource t.tape t.text)
    (history : List Bytes) (before : NativeCalls.Program B)
    (probe : List NativeCalls.Entry × B → RawPrivacy.Observer A) {Q N : Nat}
    (prior : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) :
    GoldProjection.PaddedRate (read snap)
      (fun dag => valuesText dag snap) src history before probe prior later :=
  (publicPlan built).padded_rate (assignment built) src history before probe prior later

#print axioms projected
#print axioms assignment
#print axioms issued
#print axioms Projection.graph_bytes
#print axioms Projection.signature
#print axioms Projection.derived
#print axioms Projection.plain
#print axioms Projection.padded
#print axioms Projection.established
#print axioms plain_rate
#print axioms padded_rate
end No.GoldModules

namespace No.GoldModulesWriter
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target valuesText planText)
open GoldSpine (Original)
open GoldModules (Projection)
open NativeFri (Suite)
open GoldProtocol (Mode)
open Encoding (Bytes)

variable {snap : Snapshot} {dag text full : String} {graph : ByteArray}
    {hash : Suite} {mode : Mode} {tape proof : Bytes} {t : Target snap}

/-- The checked graph already fits the byte reader. Replaying its UTF-8
    bytes invokes the ordinary writer on the exact public plan and values. -/
theorem prepare_eq (ok : valuesText dag snap = some full)
    (rendered : planText snap = some text)
    (hash : Suite) (fuel : Nat) (mode : Mode) :
    prepare hash fuel mode snap dag.toUTF8 =
      GoldWriterInput.prepare hash fuel mode text.toUTF8 full.toUTF8 := by
  obtain ⟨t,_,p⟩ := GoldModules.projected ok
  rw [prepare,project_iff.mpr ⟨dag,p.graph_bytes,rendered,ok⟩]

/-- Every tape, even a short or refusing one, produces exactly the
    result of preparing the canonical plan and full assignment files. -/
theorem issue_eq (ok : valuesText dag snap = some full)
    (rendered : planText snap = some text)
    (hash : Suite) (mode : Mode) (tape : Bytes) :
    issue hash mode snap dag.toUTF8 tape =
      GoldProducer.issue hash mode text.toUTF8 full.toUTF8 tape := by
  rw [issue,prepare_eq ok rendered]
  rfl

/-- The public reader receives only source and proof. Attribution to the
    exact checked graph is an internal guarantee of an honest issuance. -/
theorem verified (law : NativeJoint.Xof hash)
    (hit : issue hash mode snap graph tape = some proof) :
    GoldModules.read snap mode hash proof = true ∧
    ∃ dag, Original graph dag ∧
      ∃ t : Target snap, ∃ full words, Projection dag full t words ∧
        valuesText dag snap = some full ∧
        GoldProducer.issue hash mode t.text.toUTF8 full.toUTF8 tape = some proof := by
  cases made : project snap graph with
  | none => simp [issue,prepare,made,Except.toOption] at hit
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨dag,raw,plan,ok⟩ := project_iff.mp made
    obtain ⟨t,words,p⟩ := GoldModules.projected ok
    rw [← raw.2,issue_eq ok plan] at hit
    refine ⟨?_,dag,raw,t,full,words,p,ok,?_⟩
    · exact GoldModules.issued ok plan law hit
    · simp [planText,p.built] at plan
      rw [plan]
      exact hit

theorem delivered_iff (ok : valuesText dag snap = some full)
    (built : target snap = some t) (mode : Mode) (hash : Suite) (tape : Bytes) :
    (∃ proof, issue hash mode snap dag.toUTF8 tape = some proof ∧
      GoldModules.read snap mode hash proof = true) ↔
      GoldModules.Delivered snap t.text.toUTF8 full.toUTF8 mode hash tape := by
  have rendered : planText snap = some t.text := by simp [planText,built]
  simp only [issue_eq ok rendered,GoldModules.Delivered,GoldProjection.Delivered]

/-- The padded observer sees the same population, including refusals,
    adaptive query logs and source-only verdicts, as in GoldModules.padded_rate. -/
theorem observations_eq {A B : Type} (ok : valuesText dag snap = some full)
    (built : target snap = some t) (src : GoldShared.PaddedSource t.tape t.text)
    (before : NativeCalls.Program B)
    (probe : List NativeCalls.Entry × B → RawPrivacy.Observer A)
    (space : SingleRelease.Space t.tape) :
    GoldProjection.Observations (GoldModules.read snap)
      (fun h => issue h .padded snap dag.toUTF8) src before probe space =
    GoldWire.observations src.val before probe t.text.toUTF8 full.toUTF8 none space := by
  have rendered : planText snap = some t.text := by simp [planText,built]
  exact (GoldModules.publicPlan built).observations_eq
    (fun h => issue_eq ok rendered h .padded) src before probe space

#print axioms prepare_eq
#print axioms issue_eq
#print axioms verified
#print axioms delivered_iff
#print axioms observations_eq
end No.GoldModulesWriter

import ModuleGroupedEvidence
import GoldProjection
import ModuleClosedSound
import ModuleClassClosedSound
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

-- Both ordinary definitions and class dictionaries require exact
-- agreement with the annotation of the submitted caller.
private theorem exactTerm {frame : String} {h : EventText.Header} {g : EventText.Graph}
    {q : PlanTree.Program h} {st : IndexEvents.Statement} {caller : IndexEvents.Program st}
    {v : Values} (model : IndexEvents.model h g = some st)
    (decoded : IndexEvents.program st = some caller)
    (annotation : (Applications.Program.mixed (source := frame) q).Annotated g v) :
    q.evidence v = caller.term := by
  obtain ⟨globals,goal,profile,e,found,eq⟩ := annotation
  have term : ((IndexEvents.model h g).bind
      fun state => (IndexEvents.program state).map IndexEvents.Program.term) = some caller.term := by
    simp [model,decoded]
  simp [IndexEvents.model,profile,found] at term
  exact eq.trans term

namespace Projection
variable (p : Projection dag full t words)
include p

theorem graph_bytes : GoldSpine.Original dag.toUTF8 dag := by
  obtain ⟨_,_,opened,_⟩ := p.original
  exact ⟨⟨by rw [String.size_toUTF8]; exact t.graph_size opened,Utf8.roundtrip dag⟩,rfl⟩

-- Retain the ordinary graph reading when the source has only declarations.
theorem signature {o : ModuleApplications.Ordinary snap t.src}
    (front : t.front = .ordinary o) (empty : o.assembly.defs = []) :
    ∃ g xs, EventText.readGraph o.assembly.header dag = some g ∧
      Record.prepare t.program.tape words = some xs ∧
      Record.check t.program.tape words = true ∧
      Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
      t.program.Reads g (Record.values xs) ∧ t.program.Annotated g (Record.values xs) ∧
      t.program.Valid (Record.values xs) := by
  obtain ⟨g,xs,opened,rest⟩ := p.original
  have raw := opened
  unfold Target.readGraph at raw
  rw [front] at raw
  rcases o.readGraph_iff.mp raw with ⟨_,raw⟩ | ⟨nonempty,_⟩
  · exact ⟨g,xs,raw,rest⟩
  exact (nonempty empty).elim

-- The declaration certificate and the projected assignment refer to
-- the identical graph. The plan reconstructs the checked caller term.
-- The certificate also accounts for the bodies absent from that graph.
open EventText in
theorem derived {o : ModuleApplications.Ordinary snap t.src}
    (front : t.front = .ordinary o) (nonempty : o.assembly.defs ≠ []) :
    ∃ (c : DefinitionChain.HeaderCertificate dag) (xs : List Nat) (body : Explicit.Raw),
      c.header = o.assembly.header ∧ c.defs = o.assembly.defs ∧
      t.readGraph dag = some c.state.graph ∧
      ModuleClosed.verify o.assembly dag = some c.state.goal ∧
      Record.prepare t.program.tape words = some xs ∧
      Record.check t.program.tape words = true ∧
      Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
      t.program.Reads c.state.graph (Record.values xs) ∧
      t.program.Annotated c.state.graph (Record.values xs) ∧
      t.program.Valid (Record.values xs) ∧
      (∃ q, o.program = .mixed q ∧ ModuleDeclarations.Derived o.assembly q ∧
        q.evidence (Record.values xs) = c.caller.term) ∧
      (∀ d ∈ c.defs, ModuleAssembly.Declared t.src d) ∧
      c.state.graph.expand 256 c.state.graph.root = some body ∧
      ModuleClosed.Scoped o.assembly c.state.graph body ∧
      Usage.run c.caller.flow [] = some [] ∧
      (∀ v R ρ δ μ, IndexPositive.Meaning o.assembly.header v R ρ c.state.goal δ μ) ∧
      IndexPositive.blocked o.assembly.header c.state.goal = false := by
  obtain ⟨g,xs,opened,ready,pass,tagged,reads,annotated,valid⟩ := p.original
  have raw := opened
  unfold Target.readGraph at raw
  rw [front] at raw
  rcases o.readGraph_iff.mp raw with ⟨empty,_⟩ | ⟨_,sites,goal,graph,checked⟩
  · exact (nonempty empty).elim
  obtain ⟨c,body,h,defs,rfl,verified⟩ := ModuleClosed.verified checked
  have same := c.graphRead
  rw [h,defs,graph] at same
  cases Option.some.inj same
  refine ⟨c,xs,body,h,defs,opened,checked,ready,pass,tagged,reads,annotated,valid,
    ?_,?_,verified⟩
  · obtain ⟨q,eq,derived⟩ := o.declarations.derived nonempty
    have model := c.profile
    rw [h] at model
    unfold Target.program at annotated
    rw [front] at annotated
    change o.program.Annotated _ _ at annotated
    rw [eq] at annotated
    exact ⟨q,eq,derived,exactTerm model c.annotated annotated⟩
  rw [defs]
  exact ModuleAssembly.assembled_body o.assembled

-- Bind the legal dispatch to the same graph used by the class replay.
-- The term has both the source certificate's full registration and the
-- graph checker's registration restricted to the sites it reached.
open EventText in
theorem classes {a : ModuleApplications.ClassProgram snap t.src}
    (front : t.front = .classes a) :
    ∃ (c : Classes.ProbeCertificate dag) (xs : List Nat) (body : Explicit.Raw),
      c.input = a.assembly.probe ∧ c.registration = a.certificate.registration ∧
      t.readGraph dag = some c.graph ∧
      ModuleClassClosed.verify a.assembly dag = some c.verified.state.goal ∧
      Record.prepare t.program.tape words = some xs ∧
      Record.check t.program.tape words = true ∧
      Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
      t.program.Reads c.graph (Record.values xs) ∧
      t.program.Annotated c.graph (Record.values xs) ∧
      a.program.evidence (Record.values xs) = c.verified.checked.caller.term ∧
      ClassEvidence a.assembly a.certificate c.verified.checked.caller.term a.contextual ∧
      c.graph.expand 256 c.graph.root = some body ∧
      ModuleClassClosed.Scoped a.assembly c.registration c.graph c.sites body ∧
      Classes.Coherent (c.registration.reached c.sites) 0 c.verified.checked.caller.term := by
  obtain ⟨g,xs,opened,ready,pass,tagged,reads,annotated,_⟩ := p.original
  have raw := opened
  unfold Target.readGraph at raw
  rw [front] at raw
  obtain ⟨_,_,graph,checked⟩ := a.readGraph_iff.mp raw
  obtain ⟨c,body,input,rfl,expanded,scope,coherent,_⟩ := ModuleClassClosed.verified checked
  have reg := c.registered
  rw [input] at reg
  have same := Option.some.inj (reg.symm.trans a.certificate.registered)
  have original := c.decoded
  rw [same,graph] at original
  cases Option.some.inj original
  have model : IndexEvents.model a.certificate.registration.header c.graph =
      some c.verified.state := by
    rw [← same]
    exact c.verified.profile
  have parsed := annotated
  unfold Target.program at parsed
  rw [front] at parsed
  have term := exactTerm (frame := ModuleFrame.frame snap) (q := a.program)
    model c.verified.checked.read parsed
  refine ⟨c,xs,body,input,same,opened,checked,ready,pass,tagged,reads,annotated,term,?_,
    expanded,scope,coherent⟩
  rw [← term]
  unfold Target.program at ready pass
  rw [front] at ready pass
  exact class_evidence (frame := ModuleFrame.frame snap) a.typed ready pass

-- The source catalog and the restricted graph catalog both apply to
-- the very same caller. Earlier and unused declarations remain checked
-- even if the submitted graph projects just one of the classes.
open EventText in
theorem grouped {a : ModuleApplications.GroupedProgram snap t.src}
    (front : t.front = .grouped a) :
    ∃ g sites, ∃ v : Classes.Grouped.View a.assembly.bundle g sites, ∃ xs body,
      t.readGraph dag = some g ∧
      Classes.Grouped.Generated a.assembly.bundle dag g sites ∧
      Classes.Grouped.view a.assembly.bundle g sites = some v ∧
      ModuleClassClosed.Grouped.verify a.assembly dag = some v.state.goal ∧
      g.expand 256 g.root = some body ∧
      ModuleClassClosed.Grouped.Scoped a.assembly g sites body ∧
      Record.prepare t.program.tape words = some xs ∧
      Record.check t.program.tape words = true ∧
      Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
      t.program.Reads g (Record.values xs) ∧ t.program.Annotated g (Record.values xs) ∧
      a.program.evidence (Record.values xs) = v.checked.caller.term ∧
      ModuleGroupedEvidence.Evidence a.assembly a.certificate v.checked.caller.term ∧
      ∃ catalog, a.assembly.bundle.catalog sites = some catalog ∧
        ClassDispatch.OK catalog 0 v.checked.caller.term := by
  obtain ⟨g,xs,opened,ready,pass,tagged,reads,annotated,_⟩ := p.original
  have raw := opened
  unfold Target.readGraph at raw
  rw [front] at raw
  obtain ⟨sites,body,graph,expanded,scope,v,view,checked⟩ := a.checked raw
  have parsed := annotated
  unfold Target.program at parsed
  rw [front] at parsed
  have term := exactTerm (frame:=ModuleFrame.frame snap) (q:=a.program)
    v.profile v.checked.read parsed
  refine ⟨g,sites,v,xs,body,opened,Classes.Grouped.generated graph,view,checked,expanded,scope,
    ready,pass,tagged,reads,annotated,term,?_,v.coherent⟩
  rw [← term]
  unfold Target.program at ready pass
  rw [front] at ready pass
  exact ModuleGroupedEvidence.evidence (frame:=ModuleFrame.frame snap) a.typed ready pass

open EventText in
theorem grouped_direct {a : ModuleApplications.GroupedProgram snap t.src}
    (front : t.front = .grouped a) :
    ClosedDispatch.check (.inr t.src) dag = true := by
  obtain ⟨g,_,opened,_⟩ := p.original
  unfold Target.readGraph at opened
  rw [front] at opened
  exact a.direct opened

-- Both the indexed program and its raw LF payload are recovered
-- from the original opening, even under an expanded Church package.
open EventText in
theorem mixed {m : ModuleApplications.MixedProgram snap t.src} (front : t.front = .mixed m) :
    ClosedDispatch.check (.inr t.src) dag = true ∧
    ∃ (r : MixedClosed.Reading m.request m.certificate dag) (xs : List Nat),
      MixedClosed.read m.request m.certificate dag = some r ∧ MixedClosed.TypedGraph r ∧
      t.readGraph dag = some r.package.graph ∧
      Record.prepare t.program.tape words = some xs ∧
      Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
      m.program.evidence (Record.values xs) = r.view.checked.caller.term ∧
      m.typed.rawF (Record.values xs) = r.package.body ∧
      MixedEvidence m.request m.certificate m.inventory r.view.checked.caller.term r.package.body := by
  obtain ⟨g,xs,opened,ready,pass,tagged,_,annotated,_⟩ := p.original
  have raw := opened
  unfold Target.readGraph at raw
  rw [front] at raw
  obtain ⟨r,read,rfl⟩ := m.readGraph_iff.mp raw
  unfold Target.program at annotated
  rw [front] at annotated
  have exact := exactTerm (frame := ModuleFrame.frame snap) (q := m.program)
    r.view.profile r.view.checked.read annotated
  have body : m.typed.rawF (Record.values xs) = r.package.body :=
    (congrArg (ModuleClassPath.erase 0) exact).trans r.same.symm
  refine ⟨m.direct raw,r,xs,read,r.original,opened,ready,tagged,exact,body,?_⟩
  rw [← exact,← body]
  unfold Target.program at ready pass
  rw [front] at ready pass
  exact mixed_evidence (frame := ModuleFrame.frame snap) m ready pass

#print axioms mixed

-- The payload of the original refinement package is the erasure of
-- the checked caller recovered from the submitted assignment.
open EventText in
theorem refined {r : ModuleApplications.RefinedProgram snap t.src}
    (front : t.front = .refined r) :
    ∃ g sites, ∃ v : Classes.View r.certificate.registration g sites, ∃ xs f,
      RefinedAdmissible snap t.src r.request r.certificate r.inventory ∧
      t.readGraph dag = some g ∧
      Classes.SamplesAt r.certificate.registration r.request.color r.request.points
        dag g sites f ∧
      Classes.view r.certificate.registration g sites = some v ∧
      g.expand 256 g.root = some f ∧
      ModuleClassClosed.Scoped r.request.assembly r.certificate.registration g sites f ∧
      Record.prepare t.program.tape words = some xs ∧
      Record.check t.program.tape words = true ∧
      Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
      t.program.Reads g (Record.values xs) ∧
      t.program.Annotated g (Record.values xs) ∧
      r.program.evidence (Record.values xs) = v.checked.caller.term ∧
      r.typed.rawF (Record.values xs) = f ∧
      RefinedEvidence r.request r.certificate r.inventory v.checked.caller.term f := by
  obtain ⟨g,xs,opened,ready,pass,tagged,reads,annotated,_⟩ := p.original
  have raw := opened
  unfold Target.readGraph at raw
  rw [front] at raw
  obtain ⟨sites,v,f,graph,view,expanded,scope,erased⟩ := r.readGraph_iff.mp raw
  obtain ⟨_,same,package⟩ := Classes.samples_read graph
  cases Option.some.inj (same.symm.trans expanded)
  have parsed := annotated
  unfold Target.program at parsed
  rw [front] at parsed
  have term := exactTerm (frame := ModuleFrame.frame snap) (q := r.program)
    v.profile v.checked.read parsed
  have arg : r.typed.rawF (Record.values xs) = f :=
    (congrArg (ModuleClassPath.erase 0) term).trans erased.symm
  have source := admissible t
  unfold Admitted at source
  rw [front] at source
  refine ⟨g,sites,v,xs,f,source,opened,package,view,expanded,scope,ready,pass,tagged,reads,
    annotated,term,arg,?_⟩
  rw [← term,← arg]
  unfold Target.program at ready pass
  rw [front] at ready pass
  exact refined_evidence (frame := ModuleFrame.frame snap) r ready pass

-- Replay the original package with the direct checker. The view and
-- function come from the exact projected graph.
theorem direct {r : ModuleApplications.RefinedProgram snap t.src}
    (front : t.front = .refined r) : RefineClosed.check t.src dag = true := by
  obtain ⟨g,sites,v,_,f,source,_,package,view,expanded,scope,_,_,_,_,_,_,_,evidence⟩ :=
    p.refined front
  let reading : RefineClosed.Reading r.request r.certificate := ⟨g,sites,v,f⟩
  have valid : reading.Valid dag :=
    ⟨EventText.Classes.readSamples_iff.mpr ⟨f,expanded,package⟩,
      view,expanded,scope,evidence.path.erased⟩
  exact RefineClosed.accepts source.parsed source.prepared source.inventoried valid evidence.path

-- Inspect the actual root of the graph in addition to the inner caller.
-- The package and every leaf of its proof tree can use independent
-- introductions. All leaves constrain the same recovered payload.
open EventText in
theorem introduction {r : ModuleApplications.RefinedProgram snap t.src}
    (front : t.front = .refined r) :
    let k := Classes.foundationKeys r.certificate.registration
    let q := r.request
    ∃ (g : Graph) (sites : List BodySite) (v : Classes.View r.certificate.registration g sites)
      (rows : Classes.FoundationRows) (i : q.points.Intro) (xs : List Nat) (f : Explicit.Raw),
      Record.prepare t.program.tape words = some xs ∧
      Classes.foundationGraph r.certificate.registration dag = some (rows,g,sites) ∧
      Classes.view r.certificate.registration g sites = some v ∧
      rows.rows.inspect rows.goal = some (q.points.goal k q.color) ∧
      rows.rows.inspect rows.term = some (i.term k q.color f) ∧
      rows.rows.inspect rows.witness = some (i.proof k q.color,[]) ∧
      rows.rows.inspect rows.caller = some (f,[]) ∧
      (∀ op, (rows.atOp op).isSome = i.required op) ∧
      r.program.evidence (Record.values xs) = v.checked.caller.term ∧
      r.typed.rawF (Record.values xs) = f ∧
      RefinedEvidence q r.certificate r.inventory v.checked.caller.term f ∧
      Introduces q r.certificate i v.checked.caller.term f ∧
      ∀ xy ∈ q.keys.pairs, Eliminators.Forward
        (Foundation.extend k (ClassEvaluation.environment r.certificate.registration))
        (i.observe k q.color f (.atom xy.1)) (.atom xy.2) := by
  obtain ⟨g,sites,v,xs,f,_,_,package,view,_,_,ready,_,_,_,_,term,arg,evidence⟩ :=
    p.refined front
  obtain ⟨rows,graph,_,_,i,packed⟩ := package
  obtain ⟨_,goal,written,caller,proof,required⟩ := packed.selected
  exact ⟨g,sites,v,rows,i,xs,f,ready,graph,view,goal,written,proof,caller,required,term,arg,evidence,
    evidence.intro i,evidence.observed i⟩

theorem plain (src : PlainSource t.tape t.text) (law : NativeJoint.Xof hash) :
    GoldProjection.Plain (read snap) full words src hash :=
  (publicPlan p.built).plain p.checked p.parsed src law

theorem padded (src : PaddedSource t.tape t.text) (law : NativeJoint.Xof hash) :
    GoldProjection.Padded (read snap) full words src hash :=
  (publicPlan p.built).padded p.checked p.parsed src law

theorem established : Established snap :=
  (established_iff p.built).mpr ⟨words,p.checked⟩

end Projection

theorem projected_direct (ok : valuesText dag snap = some full)
    (built : target snap = some t) (label : classify t = .refined) :
    RefineClosed.check t.src dag = true := by
  obtain ⟨_,_,p⟩ := projected ok
  cases Option.some.inj (p.built.symm.trans built)
  obtain ⟨_,front⟩ := (classify_refined t).mp label
  exact p.direct front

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
#print axioms projected_direct
#print axioms assignment
#print axioms issued
#print axioms Projection.graph_bytes
#print axioms Projection.signature
#print axioms Projection.derived
#print axioms Projection.classes
#print axioms Projection.grouped
#print axioms Projection.grouped_direct
#print axioms Projection.refined
#print axioms Projection.direct
#print axioms Projection.introduction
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

-- The writer decodes the same bytes checked by direct replay. This
-- implication holds before the writer receives a hash suite or tape.
theorem project_direct (built : target snap = some t)
    (label : GoldModules.classify t = .refined)
    (ok : project snap graph = some (text,full)) :
    ∃ dag, Original graph dag ∧ text = t.text ∧ valuesText dag snap = some full ∧
      RefineClosed.check t.src dag = true := by
  obtain ⟨dag,raw,plan,values⟩ := project_iff.mp ok
  exact ⟨dag,raw,by simpa [planText,built,eq_comm] using plan,values,
    GoldModules.projected_direct values built label⟩

theorem project_mixed (built : target snap = some t)
    (label : GoldModules.classify t = .mixed)
    (ok : project snap graph = some (text,full)) :
    ∃ dag, Original graph dag ∧ text = t.text ∧ valuesText dag snap = some full ∧
      EventText.ClosedDispatch.check (.inr t.src) dag = true := by
  obtain ⟨dag,raw,plan,values⟩ := project_iff.mp ok
  obtain ⟨_,_,p⟩ := GoldModules.projected values
  cases Option.some.inj (p.built.symm.trans built)
  obtain ⟨m,front⟩ := (GoldModules.classify_mixed t).mp label
  exact ⟨dag,raw,by simpa [planText,built,eq_comm] using plan,values,(p.mixed front).1⟩

#print axioms project_mixed

theorem prepare_direct {fuel : Nat} {job : GoldWriterInput.Job}
    (built : target snap = some t) (label : GoldModules.classify t = .refined)
    (ok : prepare hash fuel mode snap graph = .ok job) :
    ∃ dag full, Original graph dag ∧ valuesText dag snap = some full ∧
      RefineClosed.check t.src dag = true ∧
      GoldWriterInput.prepare hash fuel mode t.text.toUTF8 full.toUTF8 = .ok job := by
  cases made : project snap graph with
  | none => simp [prepare,made] at ok
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨dag,raw,rfl,values,accepted⟩ := project_direct built label made
    exact ⟨dag,full,raw,values,accepted,by simpa [prepare,made] using ok⟩

-- Successful issuance under any suite requires a graph
-- that passes the direct checker.
theorem issue_direct (built : target snap = some t)
    (label : GoldModules.classify t = .refined)
    (ok : issue hash mode snap graph tape = some proof) :
    ∃ dag full, Original graph dag ∧ valuesText dag snap = some full ∧
      RefineClosed.check t.src dag = true ∧
      GoldProducer.issue hash mode t.text.toUTF8 full.toUTF8 tape = some proof := by
  cases made : prepare hash 256 mode snap graph with
  | error _ => simp [issue,made,Except.toOption] at ok
  | ok job =>
    obtain ⟨dag,full,raw,values,accepted,prepared⟩ := prepare_direct built label made
    exact ⟨dag,full,raw,values,accepted,by simpa [issue,GoldProducer.issue,made,prepared] using ok⟩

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

#print axioms project_direct
#print axioms prepare_direct
#print axioms issue_direct
#print axioms prepare_eq
#print axioms issue_eq
#print axioms verified
#print axioms delivered_iff
#print axioms observations_eq
end No.GoldModulesWriter

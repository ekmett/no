import Applications
import ModuleClosed
import ModuleClassClosed
import ModuleClassPlan
import ModuleClassPath
import RefineSource
import ModuleDeclarations
import ModuleFrameRound
import ModuleTag

/- Plan against the actual assembled LF header. The byte frame supplies
   public constants only. It is never submitted to a source parser. -/
namespace No.ModuleApplications
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open Record

-- The planner can choose any declared object and may expand indexed
-- case operators. Check even unused names before searching for a term.
def names (h : EventText.Header) :=
  h.atoms ++ h.families.map Prod.fst ++ h.objects.map Prod.fst ++
    h.projections.map Prod.fst

def Permitted (a : EventText.ModuleAssembly.Assembly) : Prop :=
  ∀ x ∈ names a.header, x ∈ a.visible

private def allowed (a : EventText.ModuleAssembly.Assembly) : Bool :=
  let visible := Std.HashSet.ofList a.visible
  (names a.header).all visible.contains

private theorem allowed_iff {a} : allowed a = true ↔ Permitted a := by
  simp [allowed,Permitted,List.all_eq_true,Std.HashSet.contains_ofList]

-- Without imports this route is reserved for definitions outside the
-- ordinary header grammar. Every accepted ordinary file keeps its plan.
def Route (snap : Snapshot) (src : EventText.ModuleSource.Source)
    (a : EventText.ModuleAssembly.Assembly) : Prop :=
  src.entry.imports ≠ [] ∨ (snap.files = [] ∧ a.defs ≠ [] ∧
    Applications.headerAt snap.entry.path snap.entry.text = none)

private def routed (snap : Snapshot) (src : EventText.ModuleSource.Source)
    (a : EventText.ModuleAssembly.Assembly) : Bool :=
  !src.entry.imports.isEmpty || (snap.files.isEmpty && !a.defs.isEmpty &&
    (Applications.headerAt snap.entry.path snap.entry.text).isNone)

private theorem routed_iff {snap src a} : routed snap src a = true ↔ Route snap src a := by
  simp [routed,Route,and_assoc]

def size (snap : Snapshot) := (Compare.publicWords (ModuleFrame.frame snap)).length

-- Only module tokens select the class route. Comments and literate
-- prose have already passed through the shared source reader.
def usesClasses (src : EventText.ModuleSource.Source) : Bool :=
  let marked := fun (u : EventText.ModuleSource.Unit) =>
    u.tokens.any fun token => token == "%class" || token == "%instance"
  marked src.entry || src.files.any marked

structure Ordinary (snap : Snapshot) (src : EventText.ModuleSource.Source) where
  selected : usesClasses src = false
  assembly : EventText.ModuleAssembly.Assembly
  assembled : EventText.ModuleAssembly.assemble src = some assembly
  route : Route snap src assembly
  permitted : Permitted assembly
  program : Applications.Program (ModuleFrame.frame snap) assembly.header
  built : Applications.compile (ModuleFrame.frame snap) assembly.header = some program
  declarations : ModuleDeclarations.Checked assembly program

private def ordinary (snap : Snapshot) (src : EventText.ModuleSource.Source)
    (selected : usesClasses src = false) : Option (Ordinary snap src) := do
  let ⟨a,assembled⟩ ← (EventText.ModuleAssembly.assemble src).attach
  if ok : routed snap src a ∧ allowed a then
    let ⟨p,built⟩ ← (Applications.compile (ModuleFrame.frame snap) a.header).attach
    if ready : ModuleDeclarations.check a p then
      return ⟨selected,a,assembled,routed_iff.mp ok.1,allowed_iff.mp ok.2,
        p,built,ModuleDeclarations.checked ready⟩
  failure

def ClassRoute (snap : Snapshot) (src : EventText.ModuleSource.Source) : Prop :=
  src.entry.imports ≠ [] ∨ (snap.files = [] ∧
    Applications.headerAt snap.entry.path snap.entry.text = none)

-- The refinement reader cannot fall back to a weaker goal if the
-- request is malformed. Only original source tokens select the route.
def usesRefinement (src : EventText.ModuleSource.Source) : Bool :=
  src.entry.tokens.head? == some "%use"

structure ClassScope (snap : Snapshot) (src : EventText.ModuleSource.Source) where
  selected : usesClasses src = true
  ordinary : EventText.ModuleAssembly.assemble src = none
  route : ClassRoute snap src

structure ClassProgram (snap : Snapshot) (src : EventText.ModuleSource.Source)
    extends ClassScope snap src where
  plain : usesRefinement src = false
  assembly : EventText.ModuleClassAssembly.Assembly
  assembled : EventText.ModuleClassAssembly.assemble src = some assembly
  certificate : ModuleClassDeclarations.Certificate assembly.probe
  prepared : ModuleClassDeclarations.prepare assembly.probe = some certificate
  typed : ModuleClassPlan.Program assembly certificate
  built : ModuleClassPlan.compile assembly certificate = some typed

abbrev ClassProgram.program {snap src} (c : ClassProgram snap src) := c.typed.q

structure RefinedProgram (snap : Snapshot) (src : EventText.ModuleSource.Source)
    extends ClassScope snap src where
  marked : usesRefinement src = true
  request : RefineSource.Request src
  parsed : RefineSource.read src = some request
  certificate : ModuleClassDeclarations.Certificate request.assembly.probe
  prepared : ModuleClassDeclarations.prepare request.assembly.probe = some certificate
  inventory : ModuleClassTransitions.Inventory request.assembly certificate
  inventoried : ModuleClassTransitions.build request certificate = some inventory
  typed : ModuleClassPath.Program request.assembly certificate inventory
  built : ModuleClassPath.compile request.assembly certificate inventory = some typed

abbrev RefinedProgram.program {snap src} (r : RefinedProgram snap src) := r.typed.q

theorem RefinedProgram.endpoints {snap src} (r : RefinedProgram snap src) :
    r.inventory.k = r.request.atom ∧ r.inventory.d = r.request.data ∧
    r.inventory.start = r.request.input ∧ r.inventory.target = r.request.output :=
  ModuleClassTransitions.build_ok r.inventoried

inductive Front (snap : Snapshot) (src : EventText.ModuleSource.Source) where
  | ordinary (o : Ordinary snap src)
  | classes (c : ClassProgram snap src)
  | refined (r : RefinedProgram snap src)

variable {snap : Snapshot} {src : EventText.ModuleSource.Source}

def Front.header : Front snap src → EventText.Header
  | .ordinary o => o.assembly.header
  | .classes c => c.certificate.registration.header
  | .refined r => r.certificate.registration.header

def Front.program (f : Front snap src) : Applications.Program (ModuleFrame.frame snap) f.header :=
  match f with
  | .ordinary o => o.program
  | .classes c => .mixed c.program
  | .refined r => .mixed r.program

private def classes (scope : ClassScope snap src) : Option (Front snap src) := do
  if marked : usesRefinement src then
    let ⟨q,parsed⟩ ← (RefineSource.read src).attach
    let ⟨c,prepared⟩ ← (ModuleClassDeclarations.prepare q.assembly.probe).attach
    let ⟨inv,inventoried⟩ ← (ModuleClassTransitions.build q c).attach
    let ⟨p,built⟩ ← (ModuleClassPath.compile q.assembly c inv).attach
    return .refined ⟨scope,marked,q,parsed,c,prepared,inv,inventoried,p,built⟩
  else
    let ⟨a,assembled⟩ ← (EventText.ModuleClassAssembly.assemble src).attach
    let ⟨c,prepared⟩ ← (ModuleClassDeclarations.prepare a.probe).attach
    let ⟨p,built⟩ ← (ModuleClassPlan.compile a c).attach
    return .classes ⟨scope,Bool.eq_false_iff.mpr marked,a,assembled,c,prepared,p,built⟩

private def compile (snap : Snapshot) (src : EventText.ModuleSource.Source) :
    Option (Front snap src) := do
  if selected : usesClasses src then
    match absent : EventText.ModuleAssembly.assemble src with
    | some _ => failure
    | none =>
      if route : !src.entry.imports.isEmpty || (snap.files.isEmpty &&
          (Applications.headerAt snap.entry.path snap.entry.text).isNone) then
        classes ⟨selected,absent,by simpa [ClassRoute] using route⟩
      else failure
  else return .ordinary (← ordinary snap src (Bool.eq_false_iff.mpr selected))

structure Target (snap : Snapshot) where
  src : EventText.ModuleSource.Source
  resolved : EventText.ModuleSnapshot.resolve snap = some src
  front : Front snap src
  tape : Plan
  valid : ModuleTag.Valid front.program.tape (size snap)
  tagged : tape = ModuleTag.tag front.program.tape (size snap)
  recovered : ModuleFrame.recover tape.slots = some snap
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

abbrev Target.program (t : Target snap) := t.front.program

-- Every branch shares the same frame, public tag and canonical decoding.
def target (snap : Snapshot) : Option (Target snap) := do
  let ⟨src,resolved⟩ ← (EventText.ModuleSnapshot.resolve snap).attach
  let f ← compile snap src
  let n := size snap
  let tape := ModuleTag.tag f.program.tape n
  let text := Compare.render tape
  if pass : ModuleTag.Valid f.program.tape n ∧ TextRecord.decodePlan text = some tape then
    have recovered : ModuleFrame.recover tape.slots = some snap := by
      obtain ⟨front,h⟩ := f.program.bound
      rw [ModuleTag.slots,h]
      exact ModuleFrame.recover_tagged front snap
    return ⟨src,resolved,f,tape,pass.1,rfl,recovered,text,rfl,pass.2⟩
  failure

def planText (snap : Snapshot) := (target snap).map Target.text

private theorem no_plan {snap : Snapshot}
    (header : Applications.headerAt snap.entry.path snap.entry.text = none) :
    Applications.planText snap.entry.text snap.entry.path = none := by
  unfold Applications.planText
  cases Applications.target snap.entry.text snap.entry.path with
  | none => rfl
  | some other =>
    have parsed := other.parsed
    rw [header] at parsed
    contradiction

theorem Ordinary.single (t : Ordinary snap src) (single : src.entry.imports = []) :
    snap.files = [] ∧ t.assembly.defs ≠ [] ∧
    Applications.planText snap.entry.text snap.entry.path = none := by
  obtain ⟨empty,defs,header⟩ := t.route.resolve_left (fun ne => ne single)
  exact ⟨empty,defs,no_plan header⟩

theorem Target.single (t : Target snap) (single : t.src.entry.imports = []) :
    snap.files = [] ∧ Applications.planText snap.entry.text snap.entry.path = none := by
  cases t.front with
  | ordinary o =>
    obtain ⟨empty,_,no⟩ := o.single single
    exact ⟨empty,no⟩
  | classes c | refined c =>
    obtain ⟨empty,header⟩ := c.route.resolve_left (fun ne => ne single)
    exact ⟨empty,no_plan header⟩

theorem Target.checked (t : Target snap) {words} :
    Record.check t.tape words = true ↔ Record.check t.program.tape words = true := by
  rw [t.tagged]
  exact ModuleTag.checked t.valid

theorem Target.sound (t : Target snap) {words} (ok : Record.check t.tape words = true) :
    ∃ xs, prepare t.program.tape words = some xs ∧ t.program.Valid (values xs) := by
  have check := t.checked.mp ok
  obtain ⟨xs,bind,ran,_⟩ := check_iff.mp check
  have ready := prepare_iff.mpr (And.intro bind ran)
  exact ⟨xs,ready,t.program.sound ready check⟩

theorem Ordinary.visible (t : Ordinary snap src) :
    ∀ x ∈ names t.assembly.header, EventText.ModuleAssembly.Visible src x :=
  fun x hit => EventText.ModuleAssembly.assembled t.assembled x (t.permitted x hit)

theorem Target.bound (t : Target snap) :
    ∃ front, t.tape.slots = front ++ Compare.publicWords (ModuleFrame.frame snap) ++
      [some (size snap), some 1] :=
  ModuleFrame.recover_iff.mp t.recovered

theorem plan_unique {other : Snapshot} {text : String}
    (first : planText snap = some text) (second : planText other = some text) :
    snap = other := by
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨u,_,same⟩ := Option.map_eq_some_iff.mp second
  have eq := u.decoded
  rw [same,t.decoded] at eq
  exact ModuleFrame.recover_unique t.recovered (by rw [Option.some.inj eq]; exact u.recovered)

theorem plan_separated {source path text : String}
    (first : planText snap = some text) :
    Applications.planText source path ≠ some text := by
  intro second
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨u,_,same⟩ := Option.bind_eq_some_iff.mp second
  have eq := u.decoded
  rw [Option.some.inj same,t.decoded] at eq
  apply ModuleTag.separated t.program.tape (size snap) u
  rw [← t.tagged,Option.some.inj eq]

-- Ordinary signatures keep the event reader exactly. A definition
-- requires the closed reader's declaration edges and visible caller
-- before projecting from precisely the same graph.
def Ordinary.readGraph (t : Ordinary snap src) (dag : String) : Option EventText.Graph := do
  let a := t.assembly
  if a.defs.isEmpty then return ← EventText.readGraph a.header dag
  let (g,sites) ← EventText.definedGraph a.header a.defs dag
  let body ← g.expand 256 g.root
  guard (EventText.ModuleClosed.visible a g body)
  let _ ← EventText.DefinitionChain.checkGraph a.header a.defs g sites
  return g

theorem Ordinary.readGraph_iff (t : Ordinary snap src) {dag g} :
    t.readGraph dag = some g ↔
      (t.assembly.defs = [] ∧ EventText.readGraph t.assembly.header dag = some g) ∨
      (t.assembly.defs ≠ [] ∧ ∃ sites goal,
        EventText.definedGraph t.assembly.header t.assembly.defs dag = some (g,sites) ∧
        EventText.ModuleClosed.verify t.assembly dag = some goal) := by
  by_cases e : t.assembly.defs = []
  · simp [readGraph,e]
  simp only [readGraph,List.isEmpty_iff,e,↓reduceIte,false_and,false_or,ne_eq,
    not_false_eq_true,true_and]
  unfold EventText.ModuleClosed.verify
  cases graph : EventText.definedGraph t.assembly.header t.assembly.defs dag with
  | none => simp
  | some pair =>
    obtain ⟨actual,sites⟩ := pair
    simp [Option.bind_eq_some_iff]
    grind

theorem Ordinary.graph_size (t : Ordinary snap src) {dag g} (hit : t.readGraph dag = some g) :
    dag.utf8ByteSize ≤ 262144 := by
  rcases t.readGraph_iff.mp hit with ⟨_,read⟩ | ⟨_,_,_,read,_⟩
  · obtain ⟨_,cells,_⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp cells
    exact (TextRecord.framed_iff.mp rows).1
  · obtain ⟨_,cells,_⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp cells
    exact (TextRecord.framed_iff.mp rows).1

-- Lowering already happened when compiling the public source. Check
-- the caller against the same registration and return its actual graph.
def ClassProgram.readGraph (c : ClassProgram snap src) (dag : String) :
    Option EventText.Graph := do
  let r := c.certificate.registration
  let (g,sites) ← EventText.Classes.readGraph r dag
  let body ← g.expand 256 g.root
  guard (EventText.ModuleClassClosed.visible c.assembly r g sites body)
  let _ ← EventText.Classes.view r g sites
  return g

theorem ClassProgram.readGraph_iff (c : ClassProgram snap src) {dag g} :
    c.readGraph dag = some g ↔
      ∃ sites goal, EventText.Classes.readGraph c.certificate.registration dag = some (g,sites) ∧
        EventText.ModuleClassClosed.verify c.assembly dag = some goal := by
  unfold ClassProgram.readGraph EventText.ModuleClassClosed.verify
  rw [c.certificate.registered]
  cases graph : EventText.Classes.readGraph c.certificate.registration dag with
  | none => simp [graph]
  | some pair =>
    obtain ⟨actual,sites⟩ := pair
    simp [Option.bind_eq_some_iff]
    grind

theorem ClassProgram.graph_size (c : ClassProgram snap src) {dag g} (hit : c.readGraph dag = some g) :
    dag.utf8ByteSize ≤ 262144 := by
  obtain ⟨_,_,read,_⟩ := c.readGraph_iff.mp hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,_,split⟩,_⟩ := EventText.Classes.generated read
  obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp split
  exact (TextRecord.framed_iff.mp rows).1

#print axioms ClassProgram.readGraph_iff
#print axioms ClassProgram.graph_size

-- Read the entire package and retain the selected occurrence of the
-- caller. Its ordinary class view and the path tape use the same graph.
open EventText in
def RefinedProgram.readGraph (r : RefinedProgram snap src) (dag : String) :
    Option Graph := do
  let reg := r.certificate.registration
  let q := r.request
  let (g,sites) ← Classes.readFoundation reg q.color q.x q.y dag
  let body ← g.expand 256 g.root
  guard (ModuleClassClosed.visible q.assembly reg g sites body)
  let v ← Classes.view reg g sites
  guard (body = ModuleClassPath.erase 0 v.checked.caller.term)
  return g

open EventText in
theorem RefinedProgram.readGraph_iff (r : RefinedProgram snap src) {dag g} :
    r.readGraph dag = some g ↔
      ∃ (sites : List BodySite) (v : Classes.View r.certificate.registration g sites) (body : Explicit.Raw),
        Classes.readFoundation r.certificate.registration r.request.color r.request.x
          r.request.y dag = some (g,sites) ∧
        Classes.view r.certificate.registration g sites = some v ∧
        g.expand 256 g.root = some body ∧
        ModuleClassClosed.Scoped r.request.assembly r.certificate.registration g sites body ∧
        body = ModuleClassPath.erase 0 v.checked.caller.term := by
  simp only [readGraph,Option.bind_eq_bind,Option.bind_eq_some_iff,guard]
  constructor
  · rintro ⟨⟨g,sites⟩,read,body,expanded,_,inScope,v,view,_,eq,ok⟩
    cases Option.some.inj ok
    exact ⟨sites,v,body,read,view,expanded,
      ModuleClassClosed.visible_iff.mp (by simpa using inScope),by simpa using eq⟩
  · rintro ⟨sites,v,body,read,view,expanded,inScope,eq⟩
    exact ⟨(g,sites),read,body,expanded,(),by simp [ModuleClassClosed.visible_iff.mpr inScope],
      v,view,(),by simp [eq],rfl⟩

theorem RefinedProgram.graph_size (r : RefinedProgram snap src) {dag g}
    (hit : r.readGraph dag = some g) : dag.utf8ByteSize ≤ 262144 := by
  obtain ⟨_,_,_,read,_⟩ := r.readGraph_iff.mp hit
  exact EventText.Classes.foundation_size read

#print axioms RefinedProgram.endpoints
#print axioms RefinedProgram.readGraph_iff
#print axioms RefinedProgram.graph_size

def Front.readGraph : Front snap src → String → Option EventText.Graph
  | .ordinary o => o.readGraph
  | .classes c => c.readGraph
  | .refined r => r.readGraph

abbrev Target.readGraph (t : Target snap) := t.front.readGraph

theorem Target.graph_size (t : Target snap) {dag g} (hit : t.readGraph dag = some g) :
    dag.utf8ByteSize ≤ 262144 := by
  unfold Target.readGraph at hit
  cases eq : t.front with
  | ordinary o => rw [eq] at hit; exact o.graph_size hit
  | classes c | refined c => rw [eq] at hit; exact c.graph_size hit

def Target.record (t : Target snap) (dag : String) : Option String := do
  let g ← t.readGraph dag
  let result ← t.program.openGraph g
  let record := Compare.words result.words ++ "\n"
  guard (Boundary.record t.tape record = some result.words)
  return record

def valuesText (dag : String) (snap : Snapshot) : Option String := do
  (← target snap).record dag

def linkText (snap : Snapshot) (tape record : String) (dag : Option String := none) : Bool :=
  let result : Option Bool := do
    let t ← target snap
    guard (tape = t.text)
    let inputs ← Boundary.record t.tape record
    match dag with
    | none => return Record.check t.tape inputs
    | some text =>
      let g ← t.readGraph text
      let projected ← t.program.openGraph g
      return decide (inputs = projected.words)
  result == some true

-- Full and compact texts agree precisely at the reconstructed input
-- vector. The graph itself does not participate in selecting the plan.
theorem graph_iff {tape record dag} :
    linkText snap tape record (some dag) = true ↔
    ∃ t : Target snap, target snap = some t ∧ tape = t.text ∧
      ∃ g, t.readGraph dag = some g ∧
        ∃ o, t.program.openGraph g = some o ∧
          Boundary.record t.tape record = some o.words := by
  simp [linkText,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t,built,eq,_,read,g,graph,o,projected,rfl⟩
    exact ⟨t,built,eq,g,graph,o,projected,read⟩
  · rintro ⟨t,built,eq,g,graph,o,projected,read⟩
    exact ⟨t,built,eq,o.words,read,g,graph,o,projected,rfl⟩

-- The last two words are public. The exact original interpretation sees
-- the assignment before this extension, with all term annotations intact.
theorem graph_readback {tape record dag}
    (ok : linkText snap tape record (some dag) = true) :
    ∃ t : Target snap, ∃ g words xs, target snap = some t ∧ tape = t.text ∧
      t.readGraph dag = some g ∧
      Boundary.record t.tape record = some words ∧
      prepare t.tape words = some (xs ++ [size snap,1]) ∧
      prepare t.program.tape words = some xs ∧
      t.program.Annotated g (values xs) ∧ t.program.Reads g (values xs) ∧
      t.program.Valid (values xs) ∧ linkText snap tape record none = true := by
  obtain ⟨t,built,rfl,g,graph,o,projected,read⟩ := graph_iff.mp ok
  have checked := t.checked.mpr o.checked
  exact ⟨t,g,o.words,o.xs,built,rfl,graph,read,
    by rw [t.tagged]; exact ModuleTag.prepared t.valid o.ready,
    o.ready,t.program.annotation projected,o.origin,t.program.sound o.ready o.checked,
    by simp [linkText,built,guard,read,checked]⟩

theorem graph_record {dag full} (ok : valuesText dag snap = some full) :
    ∃ t : Target snap, ∃ words, target snap = some t ∧
      Boundary.record t.tape full = some words ∧
      ∀ record, linkText snap t.text record (some dag) = true ↔
        Boundary.record t.tape record = some words := by
  simp [valuesText,Target.record,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,built,g,graph,o,projected,read,rfl⟩ := ok
  refine ⟨t,o.words,built,read,fun record => ?_⟩
  rw [graph_iff]
  simp [built,graph,projected]

theorem produced {dag record} (ok : valuesText dag snap = some record) :
    ∃ tape, planText snap = some tape ∧ linkText snap tape record (some dag) = true ∧
      linkText snap tape record none = true := by
  obtain ⟨t,_,built,read,links⟩ := graph_record ok
  have linked := (links record).mpr read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,accept⟩ := graph_readback linked
  exact ⟨t.text,by simp [planText,built],linked,accept⟩

theorem text_evidence {tape record} (ok : linkText snap tape record none = true) :
    ∃ t : Target snap, ∃ words xs, target snap = some t ∧ tape = t.text ∧
      Boundary.record t.tape record = some words ∧
      prepare t.tape words = some (xs ++ [size snap,1]) ∧
      Record.check t.tape words = true ∧ t.program.Valid (values xs) := by
  simp [linkText,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,built,rfl,words,read,checked⟩ := ok
  obtain ⟨xs,ready,valid⟩ := t.sound checked
  exact ⟨t,words,xs,built,rfl,read,
    by rw [t.tagged]; exact ModuleTag.prepared t.valid ready,checked,valid⟩

-- The two public literals leave the original width and gate bounds intact.
theorem frequent_link {tape record p inputs xs qs}
    (built : planText snap = some tape)
    (decoded : TextRecord.decodePlan tape = some p)
    (opening : Boundary.record p record = some inputs)
    (ready : prepare p inputs = some xs)
    (exactDefs : Accept ((Boundary.definitions .affine p).map AffineTape.Def.gate) (values xs))
    (unique : List.Nodup qs) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (Boundary.residuals p) (values xs) q)
    (many : 2 < qs.length) :
    linkText snap tape record none = true := by
  obtain ⟨sep,large⟩ := Candidates.bounds unique cert
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp built
  obtain rfl := Option.some.inj (t.decoded.symm.trans decoded)
  have bound : Bridge.bits t.tape.width (Boundary.residuals t.tape) ≤ 512 := by
    have width : t.tape.width = 256 := by rw [t.tagged]; exact t.program.width
    rw [width]
    apply Bridge.bits_least.mpr
    intro g _
    cases g <;> simp [Bridge.exponent]
  have checked := Residual.frequent ready exactDefs sep large passes (by omega)
  simp [linkText,ht,opening,checked,guard]

#print axioms target
#print axioms Ordinary.single
#print axioms Target.single
#print axioms Ordinary.readGraph_iff
#print axioms Target.graph_size
#print axioms Target.checked
#print axioms Target.sound
#print axioms Ordinary.visible
#print axioms Target.bound
#print axioms plan_unique
#print axioms plan_separated
#print axioms graph_iff
#print axioms graph_readback
#print axioms graph_record
#print axioms produced
#print axioms text_evidence
#print axioms frequent_link
end No.ModuleApplications

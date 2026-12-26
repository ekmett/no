import GoldModules
import GoldSpineSound
import ModuleDefinitionValidity
import ModuleClassValidity
import ModuleGroupedEvidence
import ModuleClassContextSound
import FoundationSamplesSound
import MixedPayload

/- The source determines the kind of claim before proof input begins.
   Definitions and classes justify all their declarations. A class
   witness must also invoke a method with directly available evidence. -/
namespace No.GoldModules
open EventText
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target)
open Encoding (Bytes)
open NativeWorld (Tape hashes pool)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldFinish (Observer)
open GoldRawRate (error)
open Distance (count)

variable {snap : Snapshot} {t : Target snap} {mode : Mode} {obs : Observer}

theorem read_eq (built : target snap = some t)
    (mode : Mode) (hash : Suite) (proof : Bytes) :
    read snap mode hash proof = GoldWire.read t.text.toUTF8 none mode hash proof :=
  (verify_eq built hash 256 mode proof).trans
    (GoldWire.verdict (rel:=none) (q:=none) (GoldWire.canonical t.decoded).1 trivial
      hash mode proof).symm

-- Keep the framed arithmetic tape distinct from the application
-- program whose typed evidence is recovered from the same words.
def Established (snap : Snapshot) :=
  ∃ t : Target snap, target snap = some t ∧
    ∃ words xs, Record.check t.tape words = true ∧
      Record.prepare t.program.tape words = some xs ∧ t.program.Valid (Record.values xs)

theorem established_iff (built : target snap = some t) :
    Established snap ↔ ∃ words, Record.check t.tape words = true := by
  constructor
  · rintro ⟨result,replayed,words,_,checked,_⟩
    cases Option.some.inj (replayed.symm.trans built)
    exact ⟨words,checked⟩
  · rintro ⟨words,checked⟩
    obtain ⟨xs,ready,valid⟩ := t.sound checked
    exact ⟨t,built,words,xs,checked,ready,valid⟩

theorem public_words {text} (chosen : plan snap = some text) :
    ∃ tape, TextRecord.decodePlan text = some tape ∧ ModuleFrame.recover tape.slots = some snap := by
  obtain ⟨t,_,rfl⟩ := plan_iff.mp chosen
  exact ⟨t.tape,t.decoded,t.recovered⟩

theorem same_snapshot {other text} (left : plan snap = some text) (right : plan other = some text) :
    snap = other := ModuleApplications.plan_unique left right

-- The profile comes from the public LF header alone. The generated
-- data prefix and the ordered definitions account for every object.
def Definitions (a : ModuleAssembly.Assembly) (decls : List Index.Ty) (goal : Index.Ty) :=
  (∃ expanded : Bool, IndexEvents.profile a.header
    (if expanded then a.header.projections else []) = some (decls,goal)) ∧
  IndexPositive.dataBefore a.header (a.header.objects.length - a.defs.length) ∧
  a.defs.length ≤ a.header.objects.length ∧
  a.defs.map SourceBody.slot = List.range' (a.header.objects.length - a.defs.length) a.defs.length ∧
  ∀ d ∈ a.defs, Nonempty (ModuleDeclarations.Body a decls d)

private theorem definitions {a : ModuleAssembly.Assembly} {q : PlanTree.Program a.header}
    (checked : ModuleDeclarations.Derived a q) : Definitions a q.declarations q.target :=
  ⟨⟨q.expanded,q.source⟩,checked.leading,checked.extent,checked.order,checked.bodies⟩

-- The entire assembled namespace must be visible. Every definition
-- has a source location and a checked body before proof input begins.
def Admissible (snap : Snapshot) (src : ModuleSource.Source) (a : ModuleAssembly.Assembly) :=
  ModuleSnapshot.resolve snap = some src ∧ ModuleSnapshot.Resolved snap src ∧
  ModuleAssembly.assemble src = some a ∧ ModuleApplications.Route snap src a ∧
  (∀ x ∈ ModuleApplications.names a.header, ModuleAssembly.Visible src x) ∧
  (∀ d ∈ a.defs, ModuleAssembly.Declared src d) ∧
  (a.defs ≠ [] → ∃ decls goal, Definitions a decls goal)

open ModuleApplications (Ordinary ClassProgram)
open ModuleClassDeclarations (Certificate)

private theorem ordinary_admissible {src : ModuleSource.Source}
    (resolved : ModuleSnapshot.resolve snap = some src) (o : Ordinary snap src) :
    Admissible snap src o.assembly := by
  refine ⟨resolved,ModuleSnapshot.resolved resolved,o.assembled,o.route,o.visible,
    ModuleAssembly.assembled_body o.assembled,?_⟩
  intro nonempty
  obtain ⟨q,_,checked⟩ := o.declarations.derived nonempty
  exact ⟨q.declarations,q.target,definitions checked⟩

-- The anonymous provider table is in source order. The certificate
-- checks every registered entry, including entries absent from a proof.
structure ClassAdmissible (snap : Snapshot) (src : ModuleSource.Source)
    (a : ModuleClassAssembly.Assembly) (c : Certificate a.probe) : Prop where
  resolved : ModuleSnapshot.resolve snap = some src
  ordered : ModuleSnapshot.Resolved snap src
  ordinary : ModuleAssembly.assemble src = none
  route : ModuleApplications.ClassRoute snap src
  assembled : ModuleClassAssembly.assemble src = some a
  prepared : ModuleClassDeclarations.prepare a.probe = some c
  visible : ∀ x ∈ a.visible, ModuleClassAssembly.Visible src x
  imports : a.imports = src.entry.imports
  instances : a.probe.instances = a.providers.map ModuleClassAssembly.Provider.inst
  origin : ∃ decl, ModuleClassAssembly.Declared src decl ∧
    a.probe.name = decl.name ∧ a.probe.param = decl.param ∧
    a.probe.methods = decl.methods ∧ a.probe.helpers = decl.helpers ∧
    ∀ p ∈ a.providers, ModuleClassAssembly.ProvidedFor src decl p

private theorem class_admissible {src : ModuleSource.Source}
    (resolved : ModuleSnapshot.resolve snap = some src) (c : ClassProgram snap src) :
    ClassAdmissible snap src c.assembly c.certificate :=
  ⟨resolved,ModuleSnapshot.resolved resolved,c.ordinary,c.route,c.assembled,c.prepared,
    ModuleClassAssembly.assembled c.assembled,ModuleClassAssembly.imports c.assembled,
    ModuleClassAssembly.instances c.assembled,ModuleClassAssembly.declared c.assembled⟩

-- Grouped classes have one ordered provider table across all classes.
-- A prepared unary assembly is eligible only if neither mode built a program.
structure GroupedAdmissible (snap : Snapshot) (src : ModuleSource.Source)
    (a : ModuleClassAssembly.Grouped.Assembly)
    (c : ModuleClassDeclarations.Grouped.Certificate a) : Prop where
  resolved : ModuleSnapshot.resolve snap = some src
  ordered : ModuleSnapshot.Resolved snap src
  selected : ModuleApplications.usesClasses src = true
  plain : ModuleApplications.usesRefinement src = false
  ordinary : ModuleAssembly.assemble src = none
  route : ModuleApplications.ClassRoute snap src
  prior : ∃ old, ModuleApplications.Eligible src old
  assembled : ModuleClassAssembly.Grouped.assemble src = some a
  prepared : ModuleClassDeclarations.Grouped.prepare a = some c
  visible : ∀ x ∈ a.visible, ModuleClassAssembly.Grouped.Visible src x
  imports : a.imports = src.entry.imports
  origin : ∃ (rows : List (Option String × Classes.Grouped.Decl)) (budget : Nat), (∀ row ∈ rows, ModuleClassAssembly.Grouped.Written src row) ∧
    a.providers = rows.filterMap ModuleClassAssembly.Grouped.provider ∧
    Classes.Grouped.register a.header budget (rows.map Prod.snd) = some a.bundle

private theorem grouped_admissible {src : ModuleSource.Source}
    (resolved : ModuleSnapshot.resolve snap = some src) (g : ModuleApplications.GroupedProgram snap src) :
    GroupedAdmissible snap src g.assembly g.certificate := by
  obtain ⟨imports,names,rows⟩ := ModuleClassAssembly.Grouped.assembled g.assembled
  exact ⟨resolved,ModuleSnapshot.resolved resolved,g.selected,g.plain,g.ordinary,g.route,
    ⟨_,g.prior⟩,g.assembled,g.prepared,names,imports,rows⟩

theorem GroupedAdmissible.dispatch {src a c e}
    (source : GroupedAdmissible snap src a c)
    (witness : ModuleGroupedEvidence.Evidence a c e) :
    ∃ n t f k ds, ModuleGroupedPlan.Occurs 0 e n t ∧ ModuleGroupedPlan.Call a c n f k ds t ∧
      Nonempty (Classes.RegisteredEntry a.bundle.header c.declarations (f.slot,f.body)) ∧
      ds.length = f.keys.length ∧ ∀ i cls : Nat, f.keys[i]? = some cls →
        ∃ slot, ds[i]? = some (n+slot) ∧ c.Supplied src cls k slot := by
  obtain ⟨n,t,f,k,ds,occ,call⟩ := witness.dispatch
  obtain ⟨_,_,typed,size,each⟩ := call.source source.assembled
  exact ⟨n,t,f,k,ds,occ,call,typed,size,each⟩

open ModuleApplications (RefinedProgram)
open RefineSource (Request)
open ModuleClassTransitions (Inventory)

-- The request keeps the written predicate and all of its resolutions.
-- Only the goal is lowered for class checking. In particular the direct
-- imports authorizing anonymous instances belong to the original entry.
structure RefinedAdmissible (snap : Snapshot) (src : ModuleSource.Source)
    (q : Request src) (c : Certificate q.assembly.probe) (inv : Inventory q.assembly c) : Prop where
  resolved : ModuleSnapshot.resolve snap = some src
  ordered : ModuleSnapshot.Resolved snap src
  ordinary : ModuleAssembly.assemble src = none
  route : ModuleApplications.ClassRoute snap src
  parsed : RefineSource.read src = some q
  prepared : ModuleClassDeclarations.prepare q.assembly.probe = some c
  inventoried : ModuleClassTransitions.build q c inv.policy = some inv
  selection : ModuleApplications.selectInventory snap q c = some inv
  visible : ∀ x ∈ q.assembly.visible, ModuleClassAssembly.Visible q.caller x
  imports : q.assembly.imports = src.entry.imports
  endpoints : inv.k = q.atom ∧ inv.d = q.data ∧ inv.samples = q.samples

private theorem refined_admissible {src : ModuleSource.Source}
    (resolved : ModuleSnapshot.resolve snap = some src) (r : RefinedProgram snap src) :
    RefinedAdmissible snap src r.request r.certificate r.inventory :=
  ⟨resolved,ModuleSnapshot.resolved resolved,r.ordinary,r.route,r.parsed,r.prepared,
    r.inventoried,r.selection,ModuleClassAssembly.assembled r.request.assembled,
    (ModuleClassAssembly.imports r.request.assembled).trans r.request.imports,r.endpoints⟩

-- Both derivations must pass the selector on the entire public
-- snapshot, including the final checks on the framed plan.
theorem RefinedAdmissible.unique {src src' : ModuleSource.Source}
    {q : Request src} {q' : Request src'}
    {c : Certificate q.assembly.probe} {c' : Certificate q'.assembly.probe}
    {inv : Inventory q.assembly c} {inv' : Inventory q'.assembly c'}
    (left : RefinedAdmissible snap src q c inv)
    (right : RefinedAdmissible snap src' q' c' inv') :
    inv.policy = inv'.policy ∧ inv.horizon = inv'.horizon ∧ HEq inv inv' := by
  cases Option.some.inj (left.resolved.symm.trans right.resolved)
  cases Option.some.inj (left.parsed.symm.trans right.parsed)
  cases Option.some.inj (left.prepared.symm.trans right.prepared)
  cases Option.some.inj (left.selection.symm.trans right.selection)
  exact ⟨rfl,rfl,HEq.rfl⟩

-- Every observation retains its own two source names and constructor
-- positions. Installing the dictionary definitions preserves these slots.
theorem RefinedAdmissible.binding {src : ModuleSource.Source} {q : Request src}
    {c : Certificate q.assembly.probe} {inv : Inventory q.assembly c}
    (source : RefinedAdmissible snap src q c inv) :
    let h := c.registration.header
    h.name = q.claim.name ∧ h.target.dataRaw = Foundation.action q.color ∧
    q.claim.predicate.leaves.length = inv.samples.pairs.length ∧
    ∀ z ∈ q.claim.predicate.leaves.zip inv.samples.pairs, ∃ t x y a b,
      z.1 = RefineSource.equation q.claim.binder t x y ∧
      ModuleAssembly.Allowed q.state.exports src.entry t q.data.name ∧
      ModuleAssembly.Allowed q.state.exports src.entry x a ∧
      ModuleAssembly.Allowed q.state.exports src.entry y b ∧
      ModuleClassAssembly.Visible q.caller a ∧ ModuleClassAssembly.Visible q.caller b ∧
      h.objects[inv.d.first + z.2.1]? = some (a,.atom q.atom) ∧
      h.objects[inv.d.first + z.2.2]? = some (b,.atom q.atom) := by
  obtain ⟨_,_,_,installed⟩ := c.ordered
  obtain ⟨_,data,samples⟩ := source.endpoints
  have slot {i : Nat} {value : String × Form} (hit : q.assembly.probe.header.objects[i]? = some value) :
      c.registration.header.objects[i]? = some value := by
    simp only [installed.entries,List.append_assoc]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit]
  dsimp only
  rw [installed.goal.1,installed.goal.2,data,samples]
  obtain ⟨_,_,len,placed⟩ := q.origin
  refine ⟨q.goalName,q.action_eq,len,?_⟩
  intro z hit
  obtain ⟨t,x,y,a,b,eq,_,ty,left,right,visA,visB,first,last⟩ := placed z hit
  exact ⟨t,x,y,a,b,eq,ty,left,right,visA,visB,slot first,slot last⟩

-- Every edge usable by the path has a source declaration and a direct
-- provider, even when the name of the dictionary itself is private.
def Authorized {src : ModuleSource.Source} (q : Request src)
    (c : Certificate q.assembly.probe) (dict j : Nat) : Prop :=
    ModuleClassHeads.Call q.assembly c j q.atom dict ∧
    ∃ name p, (c.registration.header.objects.map Prod.fst)[j]? = some name ∧
      ModuleClassAssembly.Visible q.caller name ∧
      q.assembly.providers[dict - ModuleClassClosed.first c.registration]? = some p ∧
      p.inst.carrier = q.data.name ∧ ModuleClassAssembly.Provided q.caller p ∧
      ModuleClassClosed.Direct src.entry.imports p

theorem RefinedAdmissible.action {src : ModuleSource.Source} {q : Request src}
    {c : Certificate q.assembly.probe} {inv : Inventory q.assembly c}
    (source : RefinedAdmissible snap src q c inv) {edge : UnitFlow.Edge} (hit : edge ∈ inv.edges) :
    Authorized q c inv.dict edge.label := by
  have call := inv.call hit
  rw [source.endpoints.1] at call
  obtain ⟨name,head,seen⟩ := call.head
  obtain ⟨_,p,provider,direct,carrier,_⟩ := call.provider
  obtain ⟨_,_,_,installed⟩ := c.ordered
  rw [installed.atoms,q.named] at carrier
  exact ⟨call,name,p,head,source.visible _ seen,provider,(Option.some.inj carrier).symm,
    ModuleClassAssembly.provided q.assembled p (List.mem_of_getElem? provider),
    source.imports ▸ direct⟩

-- Ordered refinements keep the original predicate and the complete
-- table of checked, typed dispatches. No path or graph is consulted
-- to construct this public context.
structure MixedAdmissible (snap : Snapshot) (src : ModuleSource.Source)
    (q : MixedSource.Request src) (c : ModuleClassDeclarations.Grouped.Certificate q.assembly)
    (inv : MixedTransitions.Inventory q c) : Prop where
  resolved : ModuleSnapshot.resolve snap = some src
  ordered : ModuleSnapshot.Resolved snap src
  selected : ModuleApplications.usesClasses src = true
  marked : ModuleApplications.usesRefinement src = true
  ordinary : ModuleAssembly.assemble src = none
  route : ModuleApplications.ClassRoute snap src
  parsed : MixedSource.select src = some (.inr q)
  prepared : ModuleClassDeclarations.Grouped.prepare q.assembly = some c
  inventoried : MixedTransitions.placed q c (ModuleApplications.size snap + 2) = some inv
  heads : MixedHead.Prepared inv.table
  originalHeads : MixedHead.Prepared inv.original

theorem mixed_admissible {src : ModuleSource.Source}
    (resolved : ModuleSnapshot.resolve snap = some src) (r : ModuleApplications.MixedProgram snap src) :
    MixedAdmissible snap src r.request r.certificate r.inventory :=
  ⟨resolved,ModuleSnapshot.resolved resolved,r.selected,r.marked,r.ordinary,r.route,
    r.parsed,r.prepared,r.inventoried,r.heads,r.originalHeads⟩

def Admitted (t : Target snap) : Prop :=
  match t.front with
  | .ordinary o => Admissible snap t.src o.assembly
  | .classes c => ClassAdmissible snap t.src c.assembly c.certificate
  | .grouped g => GroupedAdmissible snap t.src g.assembly g.certificate
  | .mixed r => MixedAdmissible snap t.src r.request r.certificate r.inventory
  | .refined r => RefinedAdmissible snap t.src r.request r.certificate r.inventory

theorem admissible (t : Target snap) : Admitted t := by
  unfold Admitted
  cases t.front with
  | ordinary o => exact ordinary_admissible t.resolved o
  | classes c => exact class_admissible t.resolved c
  | grouped g => exact grouped_admissible t.resolved g
  | mixed r => exact mixed_admissible t.resolved r
  | refined r => exact refined_admissible t.resolved r

-- Replay the bounded public reader on the canonical plan. These source
-- and packet guarantees hold independently of the ideal-model bound.
theorem verified {hash fuel proof} (pass : verify hash fuel mode snap proof = true) :
    ∃ t : Target snap, target snap = some t ∧ Admitted t ∧
      ModuleFrame.recover t.tape.slots = some snap ∧
      GoldVerifierInput.verify hash fuel mode t.text.toUTF8 none ⟨proof.toArray⟩ = true ∧
      (GoldTrial.cap t.tape = 0 ∧ proof.length ≤ GoldCRTReader.limit ∨
       mode = .plain ∧ 0 < GoldTrial.cap t.tape ∧
         proof.length ≤ (GoldTrial.cap t.tape+1)*(4+GoldCRTReader.limit) ∧
         GoldTrial.cap t.tape+1 ≤ 5) := by
  obtain ⟨text,chosen,ok⟩ := verify_iff.mp pass
  obtain ⟨t,built,rfl⟩ := plan_iff.mp chosen
  have replay := (GoldVerifierInput.plain_plan (hash:=hash) (fuel:=fuel) (mode:=mode)
    (GoldValues.plan_size t.decoded) proof).trans ok
  obtain ⟨_,_,_,bounded,_,decoded,_,_,size⟩ := GoldVerifierInput.verified replay
  cases Option.some.inj (bounded.2.symm.trans (Utf8.roundtrip t.text))
  cases Option.some.inj (decoded.symm.trans t.decoded)
  exact ⟨t,built,admissible t,t.recovered,replay,by simpa [ByteArray.size] using size⟩

-- Every kind of public context must be unsupported before rejecting
-- every proof independently of its label.
def Supported (snap : Snapshot) : Prop :=
  (∃ src a, Admissible snap src a) ∨ (∃ src a c, ClassAdmissible snap src a c) ∨
  (∃ src a c, GroupedAdmissible snap src a c) ∨
  (∃ src q c inv, RefinedAdmissible snap src q c inv) ∨
  ∃ src q c inv, MixedAdmissible snap src q c inv

theorem unsupported (no : ¬Supported snap) (hash : Suite) (fuel : Nat) (mode : Mode) :
    (prepare hash fuel mode snap).toOption = none ∧
    ∀ proof, verify hash fuel mode snap proof = false := by
  have absent : target snap = none := by
    cases target snap with
    | none => rfl
    | some t =>
      exfalso
      apply no
      cases t.front with
      | ordinary o => exact .inl ⟨_,_,ordinary_admissible t.resolved o⟩
      | classes c => exact .inr (.inl ⟨_,_,_,class_admissible t.resolved c⟩)
      | grouped g => exact .inr (.inr (.inl ⟨_,_,_,grouped_admissible t.resolved g⟩))
      | refined r => exact .inr (.inr (.inr (.inl ⟨_,_,_,_,refined_admissible t.resolved r⟩)))
      | mixed r => exact .inr (.inr (.inr (.inr ⟨_,_,_,_,mixed_admissible t.resolved r⟩)))
  exact ⟨by simp [prepare,plan,ModuleApplications.planText,absent,Except.toOption],fun _ => invalid absent⟩

-- A failed definition cannot be treated as an assumption by selecting
-- a different signature or class program for the same original files.
theorem invalid_definitions {src a} (resolved : ModuleSnapshot.resolve snap = some src)
    (assembled : ModuleAssembly.assemble src = some a) (nonempty : a.defs ≠ [])
    (bad : ¬∃ decls goal, Definitions a decls goal) (hash : Suite) (fuel : Nat) (mode : Mode) :
    (prepareClaim hash fuel mode snap).toOption = none := by
  unfold prepareClaim
  cases target snap with
  | none => rfl
  | some t =>
    cases Option.some.inj (resolved.symm.trans t.resolved)
    cases t.front with
    | ordinary o =>
      cases Option.some.inj (assembled.symm.trans o.assembled)
      obtain ⟨_,_,_,_,_,_,required⟩ := ordinary_admissible t.resolved o
      exact False.elim (bad (required nonempty))
    | classes c | grouped c => rw [c.ordinary] at assembled; contradiction
    | refined r | mixed r => rw [r.ordinary] at assembled; contradiction

-- The ordinary claims are distinguished by the definition list.
-- The derived branch needs no validity assumption for opaque objects.
def Evidence (a : ModuleAssembly.Assembly) : Claim → Prop
  | .relative => a.defs = [] ∧ GoldSpine.Evidence a.header
  | .derived => a.defs ≠ [] ∧ ∃ decls goal, Definitions a decls goal ∧
      let Γ := decls.map Index.normal
      let ty := Index.normal goal
      ∃ e, Index.verify Γ ty e ∧ Usage.run (e.flow (Index.signature Γ)) [] = some [] ∧
        (∀ v R ρ δ μ, IndexPositive.Meaning a.header v R ρ ty δ μ) ∧
        IndexPositive.blocked a.header ty = false
  | .classes | .grouped | .refined | .mixed => False

-- At least one visible call dispatches on a visible carrier. Other
-- carriers may be forced by that call's declared argument types.
-- Every dictionary still comes from the entry or a direct import.
structure ClassEvidence (a : ModuleClassAssembly.Assembly) (c : Certificate a.probe)
    (e : Index.Proof) (contextual : Bool := false) : Prop where
  legal : ModuleClassPlan.Permitted a c contextual 0 true e
  coherent : Classes.Coherent c.registration 0 e
  dispatch : ∃ depth method carrier dict, ModuleClassHeads.Occurs e depth method carrier dict ∧
    ModuleClassHeads.Call a c method carrier dict
  verified : Index.verify (c.declarations.map Index.normal) (Index.normal c.target) e
  usage : Usage.run (e.flow (Index.signature (c.declarations.map Index.normal))) [] = some []
  meaning : ∀ v R ρ δ μ, IndexPositive.Meaning c.registration.header v R ρ (Index.normal c.target) δ μ
  clear : IndexPositive.blocked c.registration.header (Index.normal c.target) = false

-- Each private specialization is justified by its own parent and
-- argument position in the recovered caller.
theorem ClassEvidence.authorized {a : ModuleClassAssembly.Assembly} {c : Certificate a.probe}
    {e : Index.Proof} {contextual : Bool} (ok : ClassEvidence a c e contextual) :
    ModuleClassContext.Authorized a c 0 false e := by
  cases contextual
  · exact .ordinary (on:=true) ok.legal
  · exact ModuleClassContext.Valid.authorized (on:=true) ok.legal

theorem class_evidence {a : ModuleClassAssembly.Assembly} {c : Certificate a.probe}
    {contextual : Bool} (p : ModuleClassPlan.Program a c contextual)
    {frame : String} {words xs : List Nat}
    (ready : Record.prepare (p.q.plan frame) words = some xs)
    (checked : Record.check (p.q.plan frame) words = true) :
    ClassEvidence a c (p.q.evidence (Record.values xs)) contextual := by
  have legal := p.replay ready checked
  have typed := PlanTree.transfer (source := frame) p.q ready checked
  rw [p.declarations,p.target] at typed
  obtain ⟨usage,meaning,clear⟩ := c.closed typed
  exact ⟨legal,legal.coherent,legal.dispatch,typed,usage,meaning,clear⟩

-- Extract a source position for the selected dictionary and its typed
-- body. An anonymous provider is never authorized by name lookup.
theorem ClassAdmissible.dispatch {src : ModuleSource.Source} {a : ModuleClassAssembly.Assembly}
    {c : Certificate a.probe} {e : Index.Proof}
    {contextual : Bool} (source : ClassAdmissible snap src a c)
    (evidence : ClassEvidence a c e contextual) :
    ∃ n m k j name, ∃ p : ModuleClassAssembly.Provider, ∃ body raw,
      ModuleClassHeads.Occurs e n m k j ∧
      ModuleClassHeads.Invokes c.registration m ∧
      (c.registration.header.objects.map Prod.fst)[m]? = some name ∧
      ModuleClassAssembly.Visible src name ∧
      c.registration.header.atoms[k]? = some p.inst.carrier ∧
      ModuleClassAssembly.Visible src p.inst.carrier ∧
      a.providers[j - ModuleClassClosed.first c.registration]? = some p ∧
      ModuleClassAssembly.Provided src p ∧ ModuleClassClosed.Direct src.entry.imports p ∧
      c.registration.instances.lookup k = some (j,raw) ∧
      Nonempty (Classes.SourceEntry c.registration c.declarations (m,body)) ∧
      Nonempty (Classes.SourceEntry c.registration c.declarations (j,raw)) := by
  obtain ⟨n,m,k,j,occurs,call⟩ := evidence.dispatch
  obtain ⟨name,head,seen⟩ := call.head
  obtain ⟨atom,atKey,visible⟩ := call.atom
  obtain ⟨_,p,provider,direct,carrier,_⟩ := call.provider
  rw [source.imports] at direct
  cases Option.some.inj (carrier.symm.trans atKey)
  obtain ⟨body,raw,_,found,method,dict⟩ := call.typed
  exact ⟨n,m,k,j,name,p,body,raw,occurs,call.invokes,head,source.visible name seen,carrier,
    source.visible _ visible,provider,ModuleClassAssembly.provided source.assembled p
      (List.mem_of_getElem? provider),direct,found,method,dict⟩

-- One path supplies one function. Every observation in the source
-- predicate constrains a call of that very function.
structure RefinedEvidence {src : ModuleSource.Source} (q : Request src)
    (c : Certificate q.assembly.probe) (inv : Inventory q.assembly c)
    (e : Index.Proof) (f : Explicit.Raw) : Prop where
  caller : ClassEvidence q.assembly c e
  goal : Index.normal c.target = .arr .one (.base (.atom q.atom)) (.base (.atom q.atom))
  path : ModuleClassPath.Valid inv e f
  computed : ∀ xy ∈ q.keys.pairs, Eliminators.Forward (ClassEvaluation.environment c.registration)
    (.app f (.atom xy.1)) (.atom xy.2)
  realizes : Foundation.Samples.Realizes q.keys (Classes.foundationKeys c.registration)
    (ClassEvaluation.environment c.registration) q.data.family.id f

theorem refined_evidence {src : ModuleSource.Source} (r : RefinedProgram snap src)
    {frame : String} {words xs : List Nat}
    (ready : Record.prepare (r.program.plan frame) words = some xs)
    (checked : Record.check (r.program.plan frame) words = true) :
    RefinedEvidence r.request r.certificate r.inventory (r.program.evidence (Record.values xs))
      (r.typed.rawF (Record.values xs)) := by
  have caller := class_evidence r.typed.toProgram ready checked
  have path := r.typed.replay ready checked
  obtain ⟨atom,data,samples⟩ := r.endpoints
  have goal := r.inventory.goal
  rw [atom] at goal
  have step := path.forward
  rw [data,samples] at step
  have computed : ∀ xy ∈ r.request.keys.pairs,
      Eliminators.Forward (ClassEvaluation.environment r.certificate.registration)
        (.app (r.typed.rawF (Record.values xs)) (.atom xy.1)) (.atom xy.2) := by
    intro xy hit
    rw [Request.keys,Foundation.Samples.pairs_map] at hit
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp hit
    exact step p seen
  exact ⟨caller,goal,path,computed,Foundation.Samples.observable _ path.closed computed⟩

-- The live function is shared. Each erased leaf may independently
-- use reflexivity or its expansion, following the written grouping.
def Introduces {src : ModuleSource.Source} (q : Request src)
    (c : Certificate q.assembly.probe) (i : q.points.Intro) (e : Index.Proof)
    (f : Explicit.Raw) : Prop :=
  let k := Classes.foundationKeys c.registration
  Foundation.Samples.CorrectIntro (s := q.keys) i k (ClassEvaluation.environment c.registration)
    q.data.family.id f ∧
    Usage.run (i.flow k (e.flow (Index.signature (c.declarations.map Index.normal)))) [] = some []

theorem RefinedEvidence.intro {src : ModuleSource.Source} {q : Request src}
    {c : Certificate q.assembly.probe} {inv : Inventory q.assembly c} {e f}
    (witness : RefinedEvidence q c inv e f) (i : q.points.Intro) :
    Introduces q c i e f := by
  have intro := witness.realizes.intro i
  exact ⟨intro,(congrFun (intro.usage _ witness.caller.usage) []).trans witness.caller.usage⟩

theorem RefinedEvidence.observed {src : ModuleSource.Source} {q : Request src}
    {c : Certificate q.assembly.probe} {inv : Inventory q.assembly c} {e f}
    (witness : RefinedEvidence q c inv e f) (i : q.points.Intro) :
    let k := Classes.foundationKeys c.registration
    ∀ xy ∈ q.keys.pairs, Eliminators.Forward
      (Foundation.extend k (ClassEvaluation.environment c.registration))
      (i.observe k q.color f (.atom xy.1)) (.atom xy.2) := by
  rw [q.color_eq]
  exact (witness.intro i).1.projected

-- Fix the labels and the form before quantifying over observations.
-- The transition at a label may depend on the current constructor.
theorem RefinedEvidence.sequence {src : ModuleSource.Source} {q : Request src}
    {c : Certificate q.assembly.probe} {inv : Inventory q.assembly c} {e f}
    (witness : RefinedEvidence q c inv e f) (source : RefinedAdmissible snap src q c inv) :
    ∃ js short, (∀ p ∈ q.samples.pairs, PathTape.Path inv.edges p.1 js p.2) ∧
      js ≠ [] ∧ js.length ≤ inv.horizon ∧ (short = true → js.length = 1) ∧
      e = ModuleClassPath.typed inv js short ∧ f = ModuleClassPath.raw inv js short ∧
      ∀ j ∈ js, Authorized q c inv.dict j := by
  obtain ⟨js,short,path,active,bound,one,typed,raw⟩ := witness.path.path
  have shared : ∀ p ∈ q.samples.pairs, PathTape.Path inv.edges p.1 js p.2 := by
    rw [← source.endpoints.2.2]
    exact path
  refine ⟨js,short,shared,active,bound,one,typed,raw,?_⟩
  obtain ⟨p,seen⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
  suffices ∀ {i xs k}, PathTape.Path inv.edges i xs k →
      ∀ j ∈ xs, Authorized q c inv.dict j from this (path p seen)
  intro i xs k route
  induction route with
  | nil => simp
  | cons edge _ ih =>
    intro j hit
    rcases List.mem_cons.mp hit with rfl | rest
    · exact source.action edge
    exact ih j rest

-- A function written directly as a specialized method or helper
-- determines a singleton path. Its graph retains the unshifted head.
theorem RefinedEvidence.bare {src : ModuleSource.Source} {q : Request src}
    {c : Certificate q.assembly.probe} {inv : Inventory q.assembly c} {e f}
    (witness : RefinedEvidence q c inv e f) (source : RefinedAdmissible snap src q c inv)
    (bare : ∀ b, e ≠ .lam .one b) :
    ∃ j, (∀ p ∈ q.samples.pairs, PathTape.Path inv.edges p.1 [j] p.2) ∧
      Authorized q c inv.dict j ∧
      e = inv.closedHead j ∧ f = inv.raw j := by
  obtain ⟨js,short,path,_,_,one,typed,raw,allowed⟩ := witness.sequence source
  cases short with
  | false => exact (bare _ typed).elim
  | true =>
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (one rfl)
    exact ⟨j,path,allowed _ List.mem_cons_self,typed,raw⟩

-- The same function must inhabit every presentation of this package.
-- Keep its ordered providers and the transitions on all observations.
structure MixedEvidence {src : ModuleSource.Source} (q : MixedSource.Request src)
    (c : ModuleClassDeclarations.Grouped.Certificate q.assembly)
    (inv : MixedTransitions.Inventory q c) (e : Index.Proof) (f : Explicit.Raw) : Prop where
  caller : ModuleGroupedEvidence.Evidence q.assembly c e
  path : MixedPath.Valid inv e f
  typed : ∀ i : q.points.Intro, MixedClosed.Typed q i f

theorem mixed_evidence {src : ModuleSource.Source} (r : ModuleApplications.MixedProgram snap src)
    {frame : String} {words xs : List Nat}
    (ready : Record.prepare (r.program.plan frame) words = some xs)
    (checked : Record.check (r.program.plan frame) words = true) :
    MixedEvidence r.request r.certificate r.inventory (r.program.evidence (Record.values xs))
      (r.typed.rawF (Record.values xs)) := by
  have path := r.typed.replay ready checked
  exact ⟨ModuleGroupedEvidence.evidence r.typed.toProgram ready checked,path,r.heads.typing path⟩

-- A reference in the recovered caller reaches a registered action.
-- Check every demand position against its original source provider.
theorem MixedEvidence.dispatch {src : ModuleSource.Source} {q : MixedSource.Request src}
    {c : ModuleClassDeclarations.Grouped.Certificate q.assembly}
    {inv : MixedTransitions.Inventory q c} {e f} (ok : MixedEvidence q c inv e f) :
    ∃ n t row k ds, ModuleGroupedPlan.Occurs 0 e n t ∧ ModuleGroupedPlan.Call q.assembly c n row k ds t ∧
      Nonempty (Classes.RegisteredEntry q.assembly.bundle.header c.declarations (row.slot,row.body)) ∧
      ds.length = row.keys.length ∧ ∀ i cls : Nat, row.keys[i]? = some cls →
        ∃ slot, ds[i]? = some (n+slot) ∧ c.Supplied (q.draft.claim.lower src) cls k slot := by
  obtain ⟨n,t,row,k,ds,occ,hit⟩ := ok.caller.dispatch
  obtain ⟨_,_,typed,size,each⟩ := hit.source q.assembled
  exact ⟨n,t,row,k,ds,occ,hit,typed,size,each⟩

#print axioms MixedEvidence.dispatch
#print axioms mixed_admissible
#print axioms mixed_evidence

def Holds (snap : Snapshot) : Claim → Prop
  | .classes => ∃ src a c e contextual, ClassAdmissible snap src a c ∧ ClassEvidence a c e contextual
  | .grouped => ∃ src a c e, GroupedAdmissible snap src a c ∧ ModuleGroupedEvidence.Evidence a c e
  | .mixed => ∃ src q c inv e f, MixedAdmissible snap src q c inv ∧ MixedEvidence q c inv e f
  | .refined => ∃ src q c inv e f, RefinedAdmissible snap src q c inv ∧ RefinedEvidence q c inv e f
  | claim => ∃ src a, Admissible snap src a ∧ Evidence a claim

def InhabitedSource (snap : Snapshot) := ∃ claim, Holds snap claim

theorem Established.claim (ok : Established snap) (built : target snap = some t) :
    Holds snap (classify t) := by
  obtain ⟨u,same,words,xs,pass,ready,valid⟩ := ok
  cases Option.some.inj (same.symm.trans built)
  have checked := t.checked.mp pass
  unfold Target.program at ready valid checked
  cases label : classify t with
  | relative =>
    obtain ⟨o,front,empty⟩ := (classify_relative t).mp label
    rw [front] at valid
    exact ⟨_,_,ordinary_admissible t.resolved o,empty,GoldSpine.evidence valid⟩
  | derived =>
    obtain ⟨o,front,nonempty⟩ := (classify_derived t).mp label
    obtain ⟨q,eq,proof⟩ := o.declarations.derived nonempty
    rw [front] at valid
    change o.program.Valid _ at valid
    rw [eq] at valid
    exact ⟨_,_,ordinary_admissible t.resolved o,nonempty,q.declarations,q.target,
      definitions proof,q.evidence (Record.values xs),proof.closed valid⟩
  | classes =>
    obtain ⟨c,front⟩ := (classify_classes t).mp label
    rw [front] at ready checked
    exact ⟨_,_,_,_,c.contextual,class_admissible t.resolved c,
      class_evidence (frame := ModuleFrame.frame snap) c.typed ready checked⟩
  | grouped =>
    obtain ⟨g,front⟩ := (classify_grouped t).mp label
    rw [front] at ready checked
    exact ⟨_,_,_,_,grouped_admissible t.resolved g,
      ModuleGroupedEvidence.evidence (frame := ModuleFrame.frame snap) g.typed ready checked⟩
  | mixed =>
    obtain ⟨r,front⟩ := (classify_mixed t).mp label
    rw [front] at ready checked
    exact ⟨_,_,_,_,_,_,mixed_admissible t.resolved r,
      mixed_evidence (frame := ModuleFrame.frame snap) r ready checked⟩
  | refined =>
    obtain ⟨r,front⟩ := (classify_refined t).mp label
    rw [front] at ready checked
    exact ⟨_,_,_,_,_,_,refined_admissible t.resolved r,
      refined_evidence (frame := ModuleFrame.frame snap) r ready checked⟩

theorem Established.inhabited (ok : Established snap) : InhabitedSource snap := by
  obtain ⟨t,built,rest⟩ := ok
  exact ⟨classify t,Established.claim ⟨t,built,rest⟩ built⟩

def monitor (snap : Snapshot) (mode : Mode) (obs : Observer) :=
  GoldSpine.monitorPlan (plan snap) mode obs

def Accepts (snap : Snapshot) (mode : Mode) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), read snap mode (hashes ω) b = true

theorem sound (snap : Snapshot) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (monitor snap mode obs)
      (fun ω => Accepts snap mode obs ω ∧ ¬Established snap) := by
  refine GoldSpine.soundPlan (plan snap) mode obs (read snap mode) (fun pass => verify_iff.mp pass) ?_
  intro text chosen
  obtain ⟨t,built,rfl⟩ := plan_iff.mp chosen
  exact ⟨_,t.decoded,(established_iff built).mpr⟩

-- Count false reports of the reader's actual claim. The snapshot
-- determines the claim before any bytes of a submission are read.
theorem claim_sound (snap : Snapshot) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (monitor snap mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ claim reader,
        prepareClaim (hashes ω) 256 mode snap = .ok (claim,reader) ∧
        reader.run b = true ∧ ¬Holds snap claim) := by
  have bound := sound snap mode obs
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,sent,claim,reader,ready,pass,no⟩
  rw [prepareClaim_verify ready] at pass
  obtain ⟨t,built,rfl,_⟩ := prepareClaim_iff.mp ready
  exact ⟨⟨b,sent,pass⟩,fun established => no (established.claim built)⟩

theorem inhabitation (snap : Snapshot) (mode : Mode) (obs : Observer)
    (empty : ¬InhabitedSource snap) :
    GoldSpine.ObserverBound (monitor snap mode obs) (Accepts snap mode obs) := by
  have no : ¬Established snap := fun yes => empty yes.inhabited
  simpa only [no,not_false_eq_true,and_true] using sound snap mode obs

-- The shared reader law charges the unchanged monitor for this exact
-- public plan. The source interpretation adds no oracle calls.
theorem wire {s : NativeRaw.Support} {h Q G : Nat}
    (built : target snap = some t)
    (law : GoldWire.Sound t.tape t.text t.text.toUTF8 obs mode s h)
    (budget : NativeIdeal.Budget (GoldCorrect.completed t.tape mode 256 t.text obs) Q)
    (spent : ∀ ω ∈ pool s h,
      GoldRawWindows.charge ((GoldCorrect.completed t.tape mode 256 t.text obs).run (hashes ω)).1 ≤ G) :
    2^256 * count (pool s h) (fun ω => Accepts snap mode obs ω ∧ ¬InhabitedSource snap) ≤
      error Q G * (pool s h).length := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) (law Q G budget spent)
  rintro ω _ ⟨⟨b,sent,ok⟩,no⟩
  refine ⟨b,sent,none,(read_eq built mode (hashes ω) b) ▸ ok,?_⟩
  exact fun yes => no ((established_iff built).mpr (GoldSpine.unlinked_assignment yes)).inhabited

#print axioms read_eq
#print axioms established_iff
#print axioms public_words
#print axioms same_snapshot
#print axioms admissible
#print axioms refined_evidence
#print axioms RefinedEvidence.intro
#print axioms RefinedEvidence.observed
#print axioms RefinedEvidence.sequence
#print axioms RefinedEvidence.bare
#print axioms RefinedAdmissible.unique
#print axioms RefinedAdmissible.binding
#print axioms RefinedAdmissible.action
#print axioms ClassEvidence.authorized
#print axioms class_evidence
#print axioms GroupedAdmissible.dispatch
#print axioms ClassAdmissible.dispatch
#print axioms verified
#print axioms unsupported
#print axioms invalid_definitions
#print axioms Established.claim
#print axioms Established.inhabited
#print axioms claim_sound
#print axioms sound
#print axioms inhabitation
#print axioms wire
end No.GoldModules

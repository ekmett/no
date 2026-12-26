import GoldModules
import GoldSpineSound
import ModuleDefinitionValidity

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

def Admitted (t : Target snap) : Prop :=
  match t.front with
  | .ordinary o => Admissible snap t.src o.assembly
  | .classes c => ClassAdmissible snap t.src c.assembly c.certificate

theorem admissible (t : Target snap) : Admitted t := by
  unfold Admitted
  cases t.front with
  | ordinary o => exact ordinary_admissible t.resolved o
  | classes c => exact class_admissible t.resolved c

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

-- Both kinds of public context must be unsupported before rejecting
-- every proof independently of its label.
def Supported (snap : Snapshot) : Prop :=
  (∃ src a, Admissible snap src a) ∨ (∃ src a c, ClassAdmissible snap src a c)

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
      | classes c => exact .inr ⟨_,_,_,class_admissible t.resolved c⟩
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
    | classes c => rw [c.ordinary] at assembled; contradiction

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
  | .classes => False

-- The recovered term dispatches at least once. Every such head has a
-- visible method or forwarding helper and a visible concrete carrier.
-- The dictionary itself must come from the entry or a direct import.
structure ClassEvidence (a : ModuleClassAssembly.Assembly) (c : Certificate a.probe)
    (e : Index.Proof) : Prop where
  legal : ModuleClassHeads.Legal a c 0 true e
  coherent : Classes.Coherent c.registration 0 e
  dispatch : ∃ depth method carrier dict, ModuleClassHeads.Occurs e depth method carrier dict ∧
    ModuleClassHeads.Call a c method carrier dict
  verified : Index.verify (c.declarations.map Index.normal) (Index.normal c.target) e
  usage : Usage.run (e.flow (Index.signature (c.declarations.map Index.normal))) [] = some []
  meaning : ∀ v R ρ δ μ, IndexPositive.Meaning c.registration.header v R ρ (Index.normal c.target) δ μ
  clear : IndexPositive.blocked c.registration.header (Index.normal c.target) = false

theorem class_evidence {a : ModuleClassAssembly.Assembly} {c : Certificate a.probe}
    (p : ModuleClassPlan.Program a c) {frame : String} {words xs : List Nat}
    (ready : Record.prepare (p.q.plan frame) words = some xs)
    (checked : Record.check (p.q.plan frame) words = true) :
    ClassEvidence a c (p.q.evidence (Record.values xs)) := by
  have legal := p.replay ready checked
  have typed := PlanTree.transfer (source := frame) p.q ready checked
  rw [p.declarations,p.target] at typed
  obtain ⟨usage,meaning,clear⟩ := c.closed typed
  exact ⟨legal,legal.coherent,legal.dispatch,typed,usage,meaning,clear⟩

-- Extract a source position for the selected dictionary and its typed
-- body. An anonymous provider is never authorized by name lookup.
theorem ClassAdmissible.dispatch {src : ModuleSource.Source} {a : ModuleClassAssembly.Assembly}
    {c : Certificate a.probe} {e : Index.Proof}
    (source : ClassAdmissible snap src a c) (evidence : ClassEvidence a c e) :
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

def Holds (snap : Snapshot) : Claim → Prop
  | .classes => ∃ src a c e, ClassAdmissible snap src a c ∧ ClassEvidence a c e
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
    exact ⟨_,_,_,_,class_admissible t.resolved c,
      class_evidence (frame := ModuleFrame.frame snap) c.typed ready checked⟩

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
#print axioms class_evidence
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

import GoldModules
import GoldSpineSound
import ModuleDefinitionValidity

/- An empty definition list permits a relative signature. Otherwise
   every public body must justify its own declaration before the
   reader interprets the private evidence for the goal. -/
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

theorem admissible (t : Target snap) : Admissible snap t.src t.assembly := by
  refine ⟨t.resolved,ModuleSnapshot.resolved t.resolved,t.assembled,t.route,t.visible,
    ModuleAssembly.assembled_body t.assembled,?_⟩
  intro nonempty
  obtain ⟨q,_,checked⟩ := t.declarations.derived nonempty
  exact ⟨q.declarations,q.target,definitions checked⟩

-- Replay the bounded public reader on the canonical plan. These source
-- and packet guarantees hold independently of the ideal-model bound.
theorem verified {hash fuel proof} (pass : verify hash fuel mode snap proof = true) :
    ∃ t : Target snap, target snap = some t ∧ Admissible snap t.src t.assembly ∧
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

theorem unsupported (no : ¬∃ src a, Admissible snap src a) (hash : Suite) (fuel : Nat) (mode : Mode) :
    (prepare hash fuel mode snap).toOption = none ∧
    ∀ proof, verify hash fuel mode snap proof = false := by
  have absent : target snap = none := by
    cases target snap with
    | none => rfl
    | some t => exact False.elim (no ⟨_,_,admissible t⟩)
  exact ⟨by simp [prepare,plan,ModuleApplications.planText,absent,Except.toOption],fun _ => invalid absent⟩

-- A failed definition cannot be treated as an assumption by selecting
-- a different signature for the same original files.
theorem invalid_definitions {src a} (resolved : ModuleSnapshot.resolve snap = some src)
    (assembled : ModuleAssembly.assemble src = some a) (nonempty : a.defs ≠ [])
    (bad : ¬∃ decls goal, Definitions a decls goal) (hash : Suite) (fuel : Nat) (mode : Mode) :
    (prepareClaim hash fuel mode snap).toOption = none := by
  unfold prepareClaim
  cases target snap with
  | none => rfl
  | some t =>
    cases Option.some.inj (resolved.symm.trans t.resolved)
    cases Option.some.inj (assembled.symm.trans t.assembled)
    obtain ⟨_,_,_,_,_,_,required⟩ := admissible t
    exact False.elim (bad (required nonempty))

-- The two claims are disjoint by the actual source definition list.
-- The derived branch needs no validity assumption for opaque objects.
def Evidence (a : ModuleAssembly.Assembly) : Claim → Prop
  | .relative => a.defs = [] ∧ GoldSpine.Evidence a.header
  | .derived => a.defs ≠ [] ∧ ∃ decls goal, Definitions a decls goal ∧
      let Γ := decls.map Index.normal
      let ty := Index.normal goal
      ∃ e, Index.verify Γ ty e ∧ Usage.run (e.flow (Index.signature Γ)) [] = some [] ∧
        (∀ v R ρ δ μ, IndexPositive.Meaning a.header v R ρ ty δ μ) ∧
        IndexPositive.blocked a.header ty = false

def Holds (snap : Snapshot) (claim : Claim) : Prop :=
  ∃ src a, Admissible snap src a ∧ Evidence a claim

def InhabitedSource (snap : Snapshot) := ∃ claim, Holds snap claim

theorem Established.claim (ok : Established snap) (built : target snap = some t) :
    Holds snap (classify t) := by
  obtain ⟨u,same,_,xs,_,_,valid⟩ := ok
  cases Option.some.inj (same.symm.trans built)
  refine ⟨_,_,admissible t,?_⟩
  cases label : classify t with
  | relative => exact ⟨(classify_relative t).mp label,GoldSpine.evidence valid⟩
  | derived =>
    have nonempty := (classify_derived t).mp label
    obtain ⟨q,eq,checked⟩ := t.declarations.derived nonempty
    rw [eq] at valid
    exact ⟨nonempty,q.declarations,q.target,definitions checked,q.evidence (Record.values xs),
      checked.closed valid⟩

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

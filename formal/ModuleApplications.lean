import PlanLayout
import Applications
import ClosedDispatch
import ModuleClassPlan
import ModuleGroupedPlan
import MixedHead
import MixedPath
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
section
open EventText.ModuleSnapshot (File)
open CharSplit (width)

private def numberBytes (n : Nat) := (toString n).utf8ByteSize + 1
private def fieldBytes (s : String) := numberBytes s.utf8ByteSize + s.utf8ByteSize
private def fileBytes (f : File) := 2 + fieldBytes f.stem + fieldBytes f.text

private theorem number_bytes (n : Nat) :
    width (ModuleFrame.number n) = numberBytes n := by
  rw [ModuleFrame.number,CharSplit.append]
  rfl

private theorem field_bytes (s : String) :
    width (ModuleFrame.field s) = fieldBytes s := by
  rw [ModuleFrame.field,CharSplit.append,number_bytes]
  rfl

private theorem file_bytes (r : ModuleFrame.Role) (f : File) :
    width (ModuleFrame.file r f) = fileBytes f := by
  have cons (x : Char) (xs : List Char) : width (x::xs) = width xs + x.utf8Size := rfl
  rw [ModuleFrame.file,cons,cons,CharSplit.append,field_bytes,field_bytes]
  have role : r.tag.utf8Size = 1 := by cases r <;> rfl
  have mark : (if f.literate then 'L' else 'P').utf8Size = 1 := by split <;> rfl
  rw [role,mark,fileBytes]
  omega

private theorem sibling_bytes (fs : List File) :
    width (fs.flatMap (ModuleFrame.file .sibling)) = (fs.map fileBytes).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.flatMap_cons,CharSplit.append,file_bytes,ih,List.map_cons,List.sum_cons]

-- Only the decimal lengths and byte counts are needed before emission.
private def packedSize (snap : Snapshot) :=
  (numberBytes snap.files.length + fileBytes snap.entry + (snap.files.map fileBytes).sum + 30) / 31

@[csimp] private theorem size_fast : size = packedSize := by
  funext snap
  rw [size,Compare.publicWords,List.length_map,ModuleFrame.public_length]
  change (width _ + 30)/31 = _
  rw [CharSplit.append,CharSplit.append,number_bytes,file_bytes,sibling_bytes]
  rfl

#print axioms size_fast
end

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

structure ClassScope (snap : Snapshot) (src : EventText.ModuleSource.Source) where
  selected : usesClasses src = true
  ordinary : EventText.ModuleAssembly.assemble src = none
  route : ClassRoute snap src

structure ClassInput (snap : Snapshot) (src : EventText.ModuleSource.Source)
    extends ClassScope snap src where
  plain : usesRefinement src = false
  assembly : EventText.ModuleClassAssembly.Assembly
  assembled : EventText.ModuleClassAssembly.assemble src = some assembly
  certificate : ModuleClassDeclarations.Certificate assembly.probe
  prepared : ModuleClassDeclarations.prepare assembly.probe = some certificate

structure ClassProgram (snap : Snapshot) (src : EventText.ModuleSource.Source)
    extends ClassInput snap src where
  contextual : Bool
  typed : ModuleClassPlan.Program assembly certificate contextual
  built : ModuleClassPlan.compileWith assembly certificate contextual = some typed

abbrev ClassProgram.program {snap src} (c : ClassProgram snap src) := c.typed.q

-- A new search may fill an assembly gap or a missing caller. A failed
-- declaration check or failed publication does not authorize a new pass.
inductive Eligible (src : EventText.ModuleSource.Source) :
    Option EventText.ModuleClassAssembly.Assembly → Prop where
  | ordered (absent : EventText.ModuleClassAssembly.assemble src = none) :
      Eligible src none
  | wider {a : EventText.ModuleClassAssembly.Assembly}
      (read : EventText.ModuleClassAssembly.assemble src = some a)
      (c : ModuleClassDeclarations.Certificate a.probe)
      (checked : ModuleClassDeclarations.prepare a.probe = some c)
      (direct : ModuleClassPlan.compileWith a c false = none)
      (contextual : ModuleClassPlan.compileWith a c true = none) :
      Eligible src (some a)

theorem Eligible.original {src old} (eligible : Eligible src old) :
    EventText.ModuleClassAssembly.assemble src = old := by
  cases eligible <;> assumption

structure GroupedProgram (snap : Snapshot) (src : EventText.ModuleSource.Source)
    extends ClassScope snap src where
  plain : usesRefinement src = false
  original : Option EventText.ModuleClassAssembly.Assembly
  prior : Eligible src original
  assembly : EventText.ModuleClassAssembly.Grouped.Assembly
  assembled : EventText.ModuleClassAssembly.Grouped.assemble src = some assembly
  certificate : ModuleClassDeclarations.Grouped.Certificate assembly
  prepared : ModuleClassDeclarations.Grouped.prepare assembly = some certificate
  typed : ModuleGroupedPlan.Program assembly certificate
  built : ModuleGroupedPlan.compile assembly certificate = some typed

abbrev GroupedProgram.program {snap src} (c : GroupedProgram snap src) := c.typed.q

-- Admission includes the two public literals and a complete round trip
-- through the text decoder. Keep the successful tape and its exact bytes.
structure Emission (snap : Snapshot) (p : Plan) where
  tape : Plan
  valid : ModuleTag.Valid p (size snap)
  tagged : tape = ModuleTag.tag p (size snap)
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

theorem Emission.slots {snap : Snapshot} {p : Record.Plan} (out : Emission snap p) :
    p.slots.length + 2 ≤ 4096 := by
  obtain ⟨_,_,_,_,slots,_⟩ := TextRecord.decoded_layout out.decoded
  simpa only [out.tagged,ModuleTag.slots,List.length_append,List.length_cons,List.length_nil] using slots

#print axioms Emission.slots

private def emit (snap : Snapshot) (p : Plan) : Option (Emission snap p) := do
  let n := size snap
  let tape := ModuleTag.tag p n
  let text := Compare.render tape
  if pass : ModuleTag.Valid p n ∧ TextRecord.decodePlan text = some tape then
    return ⟨tape,pass.1,rfl,text,rfl,pass.2⟩
  failure

open RefineSource (Request)
open ModuleClassDeclarations (Certificate)
open ModuleClassTransitions (Inventory Policy)

variable {src : EventText.ModuleSource.Source}

structure Candidate (snap : Snapshot) (q : Request src) (c : Certificate q.assembly.probe) where
  inventory : Inventory q.assembly c
  typed : ModuleClassPath.Program q.assembly c inventory
  built : ModuleClassPath.compile q.assembly c inventory = some typed
  output : Emission snap (typed.q.plan (ModuleFrame.frame snap))

private def assemble (snap : Snapshot) (q : Request src) (c : Certificate q.assembly.probe)
    (inv : Inventory q.assembly c) : Option (Candidate snap q c) := do
  let ⟨p,built⟩ ← (ModuleClassPath.compile q.assembly c inv).attach
  return ⟨inv,p,built,← emit snap (p.q.plan (ModuleFrame.frame snap))⟩

-- A policy describes one attempt. Both attempts in select share the
-- source registration and transition table.
def candidate (snap : Snapshot) (q : Request src) (c : Certificate q.assembly.probe)
    (policy : Policy) : Option (Candidate snap q c) :=
  (ModuleClassTransitions.build q c policy).bind (assemble snap q c)

def select (snap : Snapshot) (q : Request src) (c : Certificate q.assembly.probe) :
    Option (Candidate snap q c) := do
  let b ← ModuleClassTransitions.prepare q c
  let attempt := fun policy => (b.select policy).bind (assemble snap q c)
  attempt .original <|> attempt .tight

def selectInventory (snap : Snapshot) (q : Request src) (c : Certificate q.assembly.probe) :=
  (select snap q c).map Candidate.inventory

section
variable {snap : Snapshot} {q : Request src} {c : Certificate q.assembly.probe}
    {policy : Policy} {v : Candidate snap q c} {inv : Inventory q.assembly c}

theorem select_eq (snap : Snapshot) (q : Request src) (c : Certificate q.assembly.probe) :
    select snap q c = (candidate snap q c .original <|> candidate snap q c .tight) := by
  unfold select candidate ModuleClassTransitions.build
  cases ModuleClassTransitions.prepare q c <;> rfl

theorem original_preserved (hit : candidate snap q c .original = some v) :
    select snap q c = some v := by
  rw [select_eq,hit]
  rfl

-- A previously compiled and decoded plan fixes the whole candidate.
-- No new condition is imposed on the old successful path.
theorem candidate_iff :
    candidate snap q c policy = some v ↔
    ModuleClassTransitions.build q c policy = some v.inventory := by
  constructor
  · intro ok
    obtain ⟨inv,built,hit⟩ := Option.bind_eq_some_iff.mp ok
    simp only [assemble,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨p,compiled⟩,_,_,_,done⟩ := hit
    cases done
    exact built
  · obtain ⟨inv,p,compiled,tape,valid,rfl,text,rfl,decoded⟩ := v
    intro built
    unfold candidate
    rw [built,Option.bind_some]
    unfold assemble
    rw [Option.attach_eq_some _ ⟨p,compiled⟩]
    simp [emit,valid,decoded]

private theorem candidate_ok (ok : candidate snap q c policy = some v) :
    v.inventory.policy = policy ∧
    ModuleClassTransitions.build q c v.inventory.policy = some v.inventory := by
  obtain ⟨b,ready,picked⟩ := Option.bind_eq_some_iff.mp (candidate_iff.mp ok)
  exact ⟨ModuleClassTransitions.chosen picked,ModuleClassTransitions.selection ready picked⟩

theorem selected (ok : selectInventory snap q c = some inv) :
    ModuleClassTransitions.build q c inv.policy = some inv ∧
    (inv.policy = .tight ↔ candidate snap q c .original = none) := by
  obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [select_eq] at hit
  cases attempt : candidate snap q c .original with
  | none =>
    rw [attempt] at hit
    have proof := candidate_ok (policy:=.tight) hit
    exact ⟨proof.2,iff_of_true proof.1 rfl⟩
  | some old =>
    rw [attempt] at hit
    cases Option.some.inj hit
    obtain ⟨mode,built⟩ := candidate_ok attempt
    exact ⟨built,by simp [mode]⟩

theorem policy_iff (ok : selectInventory snap q c = some inv) :
    inv.policy = .tight ↔ candidate snap q c .original = none :=
  (selected ok).2

end

#print axioms candidate_iff
#print axioms select_eq
#print axioms original_preserved
#print axioms policy_iff

structure RefinedProgram (snap : Snapshot) (src : EventText.ModuleSource.Source)
    extends ClassScope snap src where
  marked : usesRefinement src = true
  request : RefineSource.Request src
  parsed : RefineSource.read src = some request
  certificate : ModuleClassDeclarations.Certificate request.assembly.probe
  prepared : ModuleClassDeclarations.prepare request.assembly.probe = some certificate
  inventory : ModuleClassTransitions.Inventory request.assembly certificate
  inventoried : ModuleClassTransitions.build request certificate inventory.policy = some inventory
  selection : selectInventory snap request certificate = some inventory
  typed : ModuleClassPath.Program request.assembly certificate inventory
  built : ModuleClassPath.compile request.assembly certificate inventory = some typed

abbrev RefinedProgram.program {snap src} (r : RefinedProgram snap src) := r.typed.q

theorem RefinedProgram.endpoints {snap src} (r : RefinedProgram snap src) :
    r.inventory.k = r.request.atom ∧ r.inventory.d = r.request.data ∧
    r.inventory.samples = r.request.samples :=
  ModuleClassTransitions.build_ok r.inventoried

-- A mixed refinement replays an ordered class caller and observes the
-- same path on every requested input. Record the prior source choice
-- as well as certification of the literal LF type of every head.
structure MixedProgram (snap : Snapshot) (src : EventText.ModuleSource.Source)
    extends ClassScope snap src where
  marked : usesRefinement src = true
  request : MixedSource.Request src
  parsed : MixedSource.select src = some (.inr request)
  certificate : ModuleClassDeclarations.Grouped.Certificate request.assembly
  prepared : ModuleClassDeclarations.Grouped.prepare request.assembly = some certificate
  inventory : MixedTransitions.Inventory request certificate
  inventoried : MixedTransitions.framed request certificate (size snap + 2) = some inventory
  heads : MixedHead.Prepared inventory.table
  originalHeads : MixedHead.Prepared inventory.original
  typed : MixedPath.Program request certificate inventory
  built : MixedPath.compile request certificate inventory = some typed

abbrev MixedProgram.program {snap src} (m : MixedProgram snap src) := m.typed.q

inductive Front (snap : Snapshot) (src : EventText.ModuleSource.Source) where
  | ordinary (o : Ordinary snap src)
  | classes (c : ClassProgram snap src)
  | refined (r : RefinedProgram snap src)
  | grouped (r : GroupedProgram snap src)
  | mixed (r : MixedProgram snap src)

variable {snap : Snapshot}

def Front.header : Front snap src → EventText.Header
  | .ordinary o => o.assembly.header
  | .classes c => c.certificate.registration.header
  | .refined r => r.certificate.registration.header
  | .grouped c => c.assembly.bundle.header
  | .mixed m => m.request.assembly.bundle.header

def Front.program (f : Front snap src) : Applications.Program (ModuleFrame.frame snap) f.header :=
  match f with
  | .ordinary o => o.program
  | .classes c => .mixed c.program
  | .refined r => .mixed r.program
  | .grouped c => .mixed c.program
  | .mixed m => .mixed m.program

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

private def finish (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (f : Front snap src) (out : Emission snap f.program.tape) : Target snap :=
  ⟨src,resolved,f,out.tape,out.valid,out.tagged,
    by
      obtain ⟨front,h⟩ := f.program.bound
      rw [out.tagged,ModuleTag.slots,h]
      exact ModuleFrame.recover_tagged front snap,
    out.text,out.rendered,out.decoded⟩

private def publish (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (f : Front snap src) : Option (Target snap) :=
  (emit snap f.program.tape).map (finish resolved f)

-- A candidate wins only after tagging, rendering and decoding. Both
-- attempts share the same prepared declarations and public source.
def classAttempt (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (input : ClassInput snap src) (contextual : Bool) : Option (Target snap) := do
  let ⟨p,built⟩ ← (ModuleClassPlan.compileWith input.assembly input.certificate contextual).attach
  publish resolved (.classes ⟨input,contextual,p,built⟩)

private def grouped (scope : ClassScope snap src)
    (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (plain : usesRefinement src = false) (old : Option EventText.ModuleClassAssembly.Assembly)
    (prior : Eligible src old) : Option (Target snap) := do
  let ⟨a,assembled⟩ ← (EventText.ModuleClassAssembly.Grouped.assemble src).attach
  let ⟨c,prepared⟩ ← (ModuleClassDeclarations.Grouped.prepare a).attach
  let ⟨p,built⟩ ← (ModuleGroupedPlan.compile a c).attach
  publish resolved (.grouped ⟨scope,plain,old,prior,a,assembled,c,prepared,p,built⟩)

-- Retain the old pair of publication attempts as soon as either unary
-- search returns a program. Evaluate each search at most once.
private def chooseClass (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (input : ClassInput snap src) : Option (Target snap) := do
  match first : (ModuleClassPlan.compileWith input.assembly input.certificate false).attach with
  | some ⟨p,built⟩ =>
    publish resolved (.classes ⟨input,false,p,built⟩) <|> classAttempt resolved input true
  | none =>
    match second : (ModuleClassPlan.compileWith input.assembly input.certificate true).attach with
    | some ⟨p,built⟩ => publish resolved (.classes ⟨input,true,p,built⟩)
    | none =>
      grouped input.toClassScope resolved input.plain (some input.assembly)
        (.wider input.assembled input.certificate input.prepared
          (Option.attach_eq_none_iff.mp first) (Option.attach_eq_none_iff.mp second))

private theorem room {q : MixedSource.Request src}
    {c : ModuleClassDeclarations.Grouped.Certificate q.assembly}
    {inv : MixedTransitions.Inventory q c} {p : MixedPath.Program q c inv}
    (built : MixedPath.compile q c inv = some p)
    (out : Emission snap (p.q.plan (ModuleFrame.frame snap))) :
    inv.minimumSlots + (size snap + 2) ≤ 4096 := by
  obtain ⟨f,compiled,slots,_⟩ := MixedPath.compile_ok built
  have fits := out.slots
  simp only [PlanTree.Program.plan,List.length_append,slots,Nat.add_assoc] at fits
  exact Nat.le_trans (Nat.add_le_add_right (MixedTransitions.minimum_le compiled) _) fits

-- The two readers differ only in which layouts they admit. Both must
-- validate every original LF head, use the same program builder and
-- pass the ordinary frame and final publication checks.
private def publishMixed {q : MixedSource.Request src}
    {c : ModuleClassDeclarations.Grouped.Certificate q.assembly}
    (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (scope : ClassScope snap src) (marked : usesRefinement src = true)
    (parsed : MixedSource.select src = some (.inr q))
    (prepared : ModuleClassDeclarations.Grouped.prepare q.assembly = some c)
    (inv : MixedTransitions.Inventory q c)
    (built : inv.minimumSlots + (size snap + 2) ≤ 4096 →
      MixedTransitions.framed q c (size snap + 2) = some inv)
    (heads : MixedHead.Prepared inv.table) (original : MixedHead.Prepared inv.original) :
    Option (Target snap) := do
  let ⟨p,checked⟩ ← (MixedPath.compile q c inv).attach
  let out ← emit snap (p.q.plan (ModuleFrame.frame snap))
  return finish resolved (.mixed ⟨scope,marked,q,parsed,c,prepared,inv,
    built (room checked out),heads,original,p,checked⟩) out

def fullMixed {q : MixedSource.Request src}
    {c : ModuleClassDeclarations.Grouped.Certificate q.assembly}
    (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (scope : ClassScope snap src) (marked : usesRefinement src = true)
    (parsed : MixedSource.select src = some (.inr q))
    (prepared : ModuleClassDeclarations.Grouped.prepare q.assembly = some c) :
    Option (Target snap) := do
  let ⟨inv,ok⟩ ← MixedHead.full q c
  publishMixed resolved scope marked parsed prepared inv
    (MixedTransitions.framed_preserved (MixedTransitions.full_preserved ok.1))
    ok.2 (by rw [MixedTransitions.original_of_full ok.1]; exact ok.2)

-- The first compression pass did not price the source suffix. Retain
-- it as a specification for the same compatibility law.
def priorMixed {q : MixedSource.Request src}
    {c : ModuleClassDeclarations.Grouped.Certificate q.assembly}
    (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (scope : ClassScope snap src) (marked : usesRefinement src = true)
    (parsed : MixedSource.select src = some (.inr q))
    (prepared : ModuleClassDeclarations.Grouped.prepare q.assembly = some c) :
    Option (Target snap) := do
  let ⟨v,hit⟩ ← (MixedHead.prepare q c).attach
  publishMixed resolved scope marked parsed prepared v.val
    (MixedTransitions.framed_preserved v.property.1) v.property.2 (MixedHead.original_prepared hit)

private def classes (scope : ClassScope snap src)
    (resolved : EventText.ModuleSnapshot.resolve snap = some src) : Option (Target snap) := do
  if marked : usesRefinement src then
    let ⟨choice,parsed⟩ ← (MixedSource.select src).attach
    match choice with
    | .inl q =>
      let ⟨c,prepared⟩ ← (ModuleClassDeclarations.prepare q.assembly.probe).attach
      let ⟨v,won⟩ ← (select snap q c).attach
      have picked : selectInventory snap q c = some v.inventory :=
        Option.map_eq_some_iff.mpr ⟨v,won,rfl⟩
      let r : RefinedProgram snap src :=
        ⟨scope,marked,q,MixedSource.prior_iff.mp parsed,c,prepared,
         v.inventory,(selected picked).1,picked,v.typed,v.built⟩
      return finish resolved (.refined r) v.output
    | .inr q =>
      let ⟨c,prepared⟩ ← (ModuleClassDeclarations.Grouped.prepare q.assembly).attach
      let ⟨v,hit⟩ ← (MixedHead.framed q c (size snap + 2)).attach
      publishMixed resolved scope marked parsed prepared v.val (fun _ => v.property.1)
        v.property.2 (MixedHead.framed_heads hit)
  else
    match prior : EventText.ModuleClassAssembly.assemble src with
    | some a =>
      let ⟨c,prepared⟩ ← (ModuleClassDeclarations.prepare a.probe).attach
      let input : ClassInput snap src :=
        ⟨scope,Bool.eq_false_iff.mpr marked,a,prior,c,prepared⟩
      chooseClass resolved input
    | none => grouped scope resolved (Bool.eq_false_iff.mpr marked) none (.ordered prior)

-- All decisions, including the choice of horizon, are fixed before
-- accepting a graph, an assignment or a proof.
def target (snap : Snapshot) : Option (Target snap) := do
  let ⟨src,resolved⟩ ← (EventText.ModuleSnapshot.resolve snap).attach
  if selected : usesClasses src then
    match absent : EventText.ModuleAssembly.assemble src with
    | some _ => failure
    | none =>
      if route : !src.entry.imports.isEmpty || (snap.files.isEmpty &&
          (Applications.headerAt snap.entry.path snap.entry.text).isNone) then
        classes ⟨selected,absent,by simpa [ClassRoute] using route⟩ resolved
      else failure
  else publish resolved (.ordinary (← ordinary snap src (Bool.eq_false_iff.mpr selected)))

def planText (snap : Snapshot) := (target snap).map Target.text

private theorem target_scope (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (scope : ClassScope snap src) : target snap = classes scope resolved := by
  have route : (!src.entry.imports.isEmpty || (snap.files.isEmpty &&
      (Applications.headerAt snap.entry.path snap.entry.text).isNone)) = true := by
    simpa [ClassRoute] using scope.route
  unfold target
  rw [Option.attach_eq_some _ ⟨src,resolved⟩]
  simp only [Option.bind_eq_bind,Option.bind_some,dif_pos scope.selected]
  split
  · rename_i a overlap
    rw [scope.ordinary] at overlap
    contradiction
  rw [dif_pos route]

-- Equality is of the full target, including graph reader, assignment
-- inverse and serialized bytes. In particular a failed later check
-- cannot authorize a different search or a second evaluation.
theorem target_full {q : MixedSource.Request src}
    {c : ModuleClassDeclarations.Grouped.Certificate q.assembly}
    (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (scope : ClassScope snap src) (marked : usesRefinement src = true)
    (parsed : MixedSource.select src = some (.inr q))
    (prepared : ModuleClassDeclarations.Grouped.prepare q.assembly = some c)
    (same : MixedTransitions.framed q c (size snap + 2) = MixedTransitions.full q c) :
    target snap = fullMixed resolved scope marked parsed prepared := by
  rw [target_scope resolved scope]
  unfold classes
  rw [dif_pos marked,Option.attach_eq_some _ ⟨.inr q,parsed⟩]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [Option.attach_eq_some _ ⟨c,prepared⟩]
  simp only [Option.bind_some]
  unfold fullMixed
  have agreed := MixedHead.agreement same
  cases hit : MixedHead.full q c with
  | some v =>
    rw [hit,Option.map_some] at agreed
    obtain ⟨w,chosen,eq⟩ := Option.map_eq_some_iff.mp agreed
    rw [Option.attach_eq_some _ ⟨w,chosen⟩]
    obtain ⟨_,_⟩ := w
    obtain ⟨_,_⟩ := v
    cases eq
    rfl
  | none =>
    have fail : MixedHead.framed q c (size snap + 2) = none := by
      simpa [hit] using agreed
    rw [Option.attach_eq_none_iff.mpr fail]
    rfl

#print axioms target_full

theorem full_preserved {q : MixedSource.Request src}
    {c : ModuleClassDeclarations.Grouped.Certificate q.assembly}
    {resolved : EventText.ModuleSnapshot.resolve snap = some src}
    {scope : ClassScope snap src} {marked : usesRefinement src = true}
    {parsed : MixedSource.select src = some (.inr q)}
    {prepared : ModuleClassDeclarations.Grouped.prepare q.assembly = some c}
    {t : Target snap} (ok : fullMixed resolved scope marked parsed prepared = some t) :
    target snap = some t := by
  obtain ⟨v,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  have fits : v.val.minimumSlots + (size snap + 2) ≤ 4096 := by
    obtain ⟨⟨_,compiled⟩,_,body⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨out,_,_⟩ := Option.bind_eq_some_iff.mp body
    exact room compiled out
  rw [target_full resolved scope marked parsed prepared
    ((MixedTransitions.framed_preserved (MixedTransitions.full_preserved v.property.1) fits).trans
      v.property.1.symm)]
  exact ok

#print axioms full_preserved

theorem prior_preserved {q : MixedSource.Request src}
    {c : ModuleClassDeclarations.Grouped.Certificate q.assembly}
    {resolved : EventText.ModuleSnapshot.resolve snap = some src}
    {scope : ClassScope snap src} {marked : usesRefinement src = true}
    {parsed : MixedSource.select src = some (.inr q)}
    {prepared : ModuleClassDeclarations.Grouped.prepare q.assembly = some c}
    {t : Target snap} (ok : priorMixed resolved scope marked parsed prepared = some t) :
    target snap = some t := by
  obtain ⟨⟨v,old⟩,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  have fits : v.val.minimumSlots + (size snap + 2) ≤ 4096 := by
    obtain ⟨⟨_,compiled⟩,_,body⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨out,_,_⟩ := Option.bind_eq_some_iff.mp body
    exact room compiled out
  obtain ⟨w,chosen,eq⟩ := MixedHead.preserved old fits
  rw [target_scope resolved scope]
  unfold classes
  rw [dif_pos marked,Option.attach_eq_some _ ⟨.inr q,parsed⟩]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [Option.attach_eq_some _ ⟨c,prepared⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨w,chosen⟩]
  obtain ⟨_,_⟩ := w
  obtain ⟨_,_⟩ := v
  cases eq
  exact hit

#print axioms prior_preserved

theorem target_classes (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (input : ClassInput snap src)
    (candidate : ∃ mode p, ModuleClassPlan.compileWith input.assembly input.certificate mode = some p) :
    target snap = (classAttempt resolved input false <|> classAttempt resolved input true) := by
  rw [target_scope resolved input.toClassScope]
  unfold classes
  rw [dif_neg (Bool.eq_false_iff.mp input.plain)]
  split <;> rename_i prior <;> rw [input.assembled] at prior
  · cases prior
    rw [Option.attach_eq_some _ ⟨input.certificate,input.prepared⟩]
    change chooseClass resolved input = _
    unfold chooseClass
    split
    · rename_i p built direct
      unfold classAttempt
      rw [direct]
      rfl
    · rename_i direct
      split
      · rename_i p built contextual
        unfold classAttempt
        rw [direct,contextual]
        rfl
      · rename_i contextual
        obtain ⟨mode,p,hit⟩ := candidate
        cases mode
        · rw [Option.attach_eq_none_iff.mp direct] at hit; contradiction
        · rw [Option.attach_eq_none_iff.mp contextual] at hit; contradiction
  · contradiction

-- Preserve the whole original target, including its graph inverse.
theorem class_original (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    {input : ClassInput snap src} {t : Target snap}
    (hit : classAttempt resolved input false = some t) : target snap = some t := by
  obtain ⟨⟨p,yes⟩,_,_⟩ := Option.bind_eq_some_iff.mp hit
  rw [target_classes resolved input ⟨false,p,yes⟩,hit]
  rfl

theorem class_preserved (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    {input : ClassInput snap src} {t : Target snap}
    (hit : (classAttempt resolved input false <|> classAttempt resolved input true) = some t) :
    target snap = some t := by
  cases first : classAttempt resolved input false with
  | some old =>
    rw [first] at hit
    exact (class_original resolved first).trans hit
  | none =>
    rw [first] at hit
    have next : classAttempt resolved input true = some t := hit
    obtain ⟨⟨p,yes⟩,_,_⟩ := Option.bind_eq_some_iff.mp next
    rw [target_classes resolved input ⟨true,p,yes⟩,first]
    exact next

#print axioms class_preserved

private theorem attempt_mode {resolved : EventText.ModuleSnapshot.resolve snap = some src}
    {input : ClassInput snap src} {mode : Bool} {t : Target snap}
    (hit : classAttempt resolved input mode = some t)
    {c : ClassProgram snap t.src} (front : t.front = .classes c) : c.contextual = mode := by
  obtain ⟨⟨p,built⟩,_,published⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp published
  cases front
  rfl

theorem class_contextual_iff {t : Target snap} (hit : target snap = some t)
    {c : ClassProgram snap t.src} (front : t.front = .classes c) :
    c.contextual = true ↔ classAttempt t.resolved c.toClassInput false = none := by
  rw [target_classes t.resolved c.toClassInput ⟨c.contextual,c.typed,c.built⟩] at hit
  cases old : classAttempt t.resolved c.toClassInput false with
  | none =>
    rw [old] at hit
    exact iff_of_true (attempt_mode (mode:=true) hit front) rfl
  | some prior =>
    rw [old] at hit
    simp [attempt_mode (old.trans hit) front]

#print axioms target_classes
#print axioms class_original
#print axioms class_contextual_iff

-- Fix the source, its checked class scope and its declaration table.
-- A failed original attempt and its replacement never coexist as plans.
theorem plan_selected {q : Request src} {c : Certificate q.assembly.probe}
    (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (scope : ClassScope snap src) (marked : usesRefinement src = true)
    (parsed : RefineSource.read src = some q)
    (prepared : ModuleClassDeclarations.prepare q.assembly.probe = some c) :
    planText snap = (select snap q c).map fun v => v.output.text := by
  rw [planText,target_scope resolved scope]
  unfold classes
  rw [dif_pos marked,Option.attach_eq_some _ ⟨.inl q,MixedSource.prior_iff.mpr parsed⟩]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [Option.attach_eq_some _ ⟨c,prepared⟩]
  simp only [Option.bind_some]
  cases hit : (select snap q c).attach with
  | none =>
    conv => rhs; rw [Option.attach_eq_none_iff.mp hit]
    rfl
  | some v =>
    conv => rhs; rw [v.property]
    rfl

theorem plan_original {q : Request src} {c : Certificate q.assembly.probe}
    {v : Candidate snap q c}
    (resolved : EventText.ModuleSnapshot.resolve snap = some src)
    (scope : ClassScope snap src) (marked : usesRefinement src = true)
    (parsed : RefineSource.read src = some q)
    (prepared : ModuleClassDeclarations.prepare q.assembly.probe = some c)
    (hit : candidate snap q c .original = some v) :
    planText snap = some v.output.text := by
  rw [plan_selected resolved scope marked parsed prepared,original_preserved hit]
  rfl

#print axioms plan_selected
#print axioms plan_original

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
  | classes c | refined c | grouped c | mixed c =>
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

-- Project through exactly the same lexical visibility and graph
-- checks as closed verification, retaining the graph's original root.
open EventText in
def GroupedProgram.readGraph (c : GroupedProgram snap src) (dag : String) : Option Graph := do
  let (g,_) ← ModuleClassClosed.Grouped.inspect c.assembly dag
  guard (c.original.all fun a => (ModuleClassClosed.verify a dag).isSome)
  return g

open EventText in
theorem GroupedProgram.checked (c : GroupedProgram snap src) {dag g}
    (hit : c.readGraph dag = some g) :
    ∃ sites body, Classes.Grouped.readGraph c.assembly.bundle dag = some (g,sites) ∧
      g.expand 256 g.root = some body ∧ ModuleClassClosed.Grouped.Scoped c.assembly g sites body ∧
      ∃ v : Classes.Grouped.View c.assembly.bundle g sites,
        Classes.Grouped.view c.assembly.bundle g sites = some v ∧
        ModuleClassClosed.Grouped.verify c.assembly dag = some v.state.goal := by
  obtain ⟨⟨_,t⟩,inspected,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨sites,body,graph,expanded,scope,v,read,eq⟩ := ModuleClassClosed.Grouped.inspected inspected
  exact ⟨sites,body,graph,expanded,scope,v,read,by rw [ModuleClassClosed.Grouped.verify,inspected,eq]; rfl⟩

theorem GroupedProgram.graph_size (c : GroupedProgram snap src) {dag g}
    (hit : c.readGraph dag = some g) : dag.utf8ByteSize ≤ 262144 := by
  obtain ⟨_,_,read,_⟩ := c.checked hit
  exact EventText.Classes.Grouped.graph_size read

open EventText in
theorem GroupedProgram.direct (c : GroupedProgram snap src) {dag g}
    (hit : c.readGraph dag = some g) :
    ClosedDispatch.check (.inr src) dag = true := by
  simp only [ClosedDispatch.check,ClosedDispatch.select,c.plain,c.selected,
    Bool.false_eq_true,if_false,if_true,ClosedDispatch.checkClasses,c.prior.original]
  cases old : c.original with
  | none =>
    obtain ⟨_,_,_,_,_,_,_,ready⟩ := c.checked hit
    simp [c.assembled,ready]
  | some a =>
    simp [GroupedProgram.readGraph,old,guard,Option.bind_eq_some_iff] at hit
    exact Option.isSome_iff_ne_none.mpr hit.2

#print axioms Eligible.original
#print axioms GroupedProgram.direct
#print axioms GroupedProgram.checked
#print axioms GroupedProgram.graph_size

-- Read the entire package and retain the selected occurrence of the
-- caller. Its ordinary class view and the path tape use the same graph.
open EventText in
def RefinedProgram.readGraph (r : RefinedProgram snap src) (dag : String) :
    Option Graph :=
  (RefineClosed.read r.request r.certificate dag).map RefineClosed.Reading.graph

open EventText in
theorem RefinedProgram.readGraph_iff (r : RefinedProgram snap src) {dag g} :
    r.readGraph dag = some g ↔
      ∃ (sites : List BodySite) (v : Classes.View r.certificate.registration g sites) (body : Explicit.Raw),
        Classes.readSamples r.certificate.registration r.request.color r.request.points dag = some (g,sites) ∧
        Classes.view r.certificate.registration g sites = some v ∧
        g.expand 256 g.root = some body ∧
        ModuleClassClosed.Scoped r.request.assembly r.certificate.registration g sites body ∧
        body = ModuleClassPath.erase 0 v.checked.caller.term :=
  RefineClosed.graph_iff

theorem RefinedProgram.graph_size (r : RefinedProgram snap src) {dag g}
    (hit : r.readGraph dag = some g) : dag.utf8ByteSize ≤ 262144 := by
  obtain ⟨_,_,_,read,_⟩ := r.readGraph_iff.mp hit
  exact EventText.Classes.samples_size read

#print axioms RefinedProgram.endpoints
#print axioms RefinedProgram.readGraph_iff
#print axioms RefinedProgram.graph_size

-- Check the package at its original bind row before opening its
-- caller against the plan. No graph-selected fallback is permitted.
def MixedProgram.readGraph (m : MixedProgram snap src) (dag : String) : Option EventText.Graph :=
  (MixedClosed.read m.request m.certificate dag).map (·.package.graph)

theorem MixedProgram.readGraph_iff (m : MixedProgram snap src) {dag g} :
    m.readGraph dag = some g ↔ ∃ r, MixedClosed.read m.request m.certificate dag = some r ∧
      r.package.graph = g := Option.map_eq_some_iff

theorem MixedProgram.graph_size (m : MixedProgram snap src) {dag g}
    (hit : m.readGraph dag = some g) : dag.utf8ByteSize ≤ 262144 := by
  obtain ⟨r,_,_⟩ := m.readGraph_iff.mp hit
  obtain ⟨_,_,_,split,_⟩ := r.package.original
  obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp split
  exact (TextRecord.framed_iff.mp rows).1

theorem MixedProgram.direct (m : MixedProgram snap src) {dag g}
    (hit : m.readGraph dag = some g) :
    EventText.ClosedDispatch.check (.inr src) dag = true := by
  obtain ⟨r,loaded,_⟩ := m.readGraph_iff.mp hit
  have claim : RefineSource.hasClaim src = true := by
    obtain ⟨_,draft,_⟩ := Option.bind_eq_some_iff.mp m.parsed
    obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp draft
    exact Option.isSome_iff_exists.mpr ⟨_,yes⟩
  simp [EventText.ClosedDispatch.check,EventText.ClosedDispatch.select,
    EventText.ClosedDispatch.foundation,claim,m.marked,MixedClosed.check,m.parsed,m.prepared,loaded]

#print axioms MixedProgram.readGraph_iff
#print axioms MixedProgram.direct
#print axioms MixedProgram.graph_size

def Front.readGraph : Front snap src → String → Option EventText.Graph
  | .ordinary o => o.readGraph
  | .classes c => c.readGraph
  | .refined r => r.readGraph
  | .grouped c => c.readGraph
  | .mixed m => m.readGraph

abbrev Target.readGraph (t : Target snap) := t.front.readGraph

theorem Target.graph_size (t : Target snap) {dag g} (hit : t.readGraph dag = some g) :
    dag.utf8ByteSize ≤ 262144 := by
  unfold Target.readGraph at hit
  cases eq : t.front with
  | ordinary o => rw [eq] at hit; exact o.graph_size hit
  | classes c | refined c | grouped c | mixed c => rw [eq] at hit; exact c.graph_size hit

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

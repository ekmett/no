import Applications
import ModuleAssembly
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
  a.defs = [] ∧ ∀ x ∈ names a.header, x ∈ a.visible

private def allowed (a : EventText.ModuleAssembly.Assembly) : Bool :=
  let visible := Std.HashSet.ofList a.visible
  a.defs.isEmpty && (names a.header).all visible.contains

private theorem allowed_iff {a} : allowed a = true ↔ Permitted a := by
  simp [allowed,Permitted,List.all_eq_true,Std.HashSet.contains_ofList]

def size (snap : Snapshot) := (Compare.publicWords (ModuleFrame.frame snap)).length

structure Target (snap : Snapshot) where
  src : EventText.ModuleSource.Source
  resolved : EventText.ModuleSnapshot.resolve snap = some src
  imported : src.entry.imports ≠ []
  assembly : EventText.ModuleAssembly.Assembly
  assembled : EventText.ModuleAssembly.assemble src = some assembly
  permitted : Permitted assembly
  program : Applications.Program (ModuleFrame.frame snap) assembly.header
  built : Applications.compile (ModuleFrame.frame snap) assembly.header = some program
  tape : Plan
  valid : ModuleTag.Valid program.tape (size snap)
  tagged : tape = ModuleTag.tag program.tape (size snap)
  recovered : ModuleFrame.recover tape.slots = some snap
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

def target (snap : Snapshot) : Option (Target snap) := do
  let ⟨src,resolved⟩ ← (EventText.ModuleSnapshot.resolve snap).attach
  let ⟨a,assembled⟩ ← (EventText.ModuleAssembly.assemble src).attach
  if ok : src.entry.imports ≠ [] ∧ allowed a then
    let frame := ModuleFrame.frame snap
    let ⟨p,built⟩ ← (Applications.compile frame a.header).attach
    let n := (Compare.publicWords frame).length
    let tape := ModuleTag.tag p.tape n
    let text := Compare.render tape
    if pass : ModuleTag.Valid p.tape n ∧ TextRecord.decodePlan text = some tape then
      have recovered : ModuleFrame.recover tape.slots = some snap := by
        obtain ⟨front,h⟩ := p.bound
        rw [ModuleTag.slots,h]
        exact ModuleFrame.recover_tagged front snap
      return ⟨src,resolved,ok.1,a,assembled,allowed_iff.mp ok.2,p,built,
        tape,pass.1,rfl,recovered,text,rfl,pass.2⟩
  failure

def planText (snap : Snapshot) := (target snap).map Target.text

variable {snap : Snapshot}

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

theorem Target.visible (t : Target snap) :
    ∀ x ∈ names t.assembly.header, EventText.ModuleAssembly.Visible t.src x :=
  fun x hit => EventText.ModuleAssembly.assembled t.assembled x (t.permitted.2 x hit)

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

def Target.record (t : Target snap) (dag : String) : Option String := do
  let g ← EventText.readGraph t.assembly.header dag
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
      let g ← EventText.readGraph t.assembly.header text
      let projected ← t.program.openGraph g
      return decide (inputs = projected.words)
  result == some true

-- Full and compact texts agree precisely at the reconstructed input
-- vector. The graph itself does not participate in selecting the plan.
theorem graph_iff {tape record dag} :
    linkText snap tape record (some dag) = true ↔
    ∃ t : Target snap, target snap = some t ∧ tape = t.text ∧
      ∃ g, EventText.readGraph t.assembly.header dag = some g ∧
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
      EventText.readGraph t.assembly.header dag = some g ∧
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

#print axioms Target.checked
#print axioms Target.sound
#print axioms Target.visible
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

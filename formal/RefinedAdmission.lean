import FlowAdmission
import SyncWidth
import GoldModulesProducer

/- Admission of actual, successfully compiled class refinements. The size
   and width conclusions depend only on the public source. Projection is
   used only to supply a checked assignment for the writer. -/
namespace No.FlowBound
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram)

variable {snap : Snapshot}

theorem framed (t : Target snap) (r : RefinedProgram snap t.src)
    (hit : t.front = .refined r) :
    ∃ b, SyncPath.buildForm r.inventory.d.ctors.length r.inventory.horizon
        r.inventory.samples.pairs r.inventory.edges r.inventory.labels 0 = some b ∧
      t.tape.slots = b.slots ++ Compare.publicWords (ModuleFrame.frame snap) ++
        [some (ModuleApplications.size snap), some 1] ∧
      t.tape.gates = b.gates ∧ t.tape.width = 256 := by
  obtain ⟨b,built,slots,gates,_⟩ := ModuleClassPath.compile_ok r.built
  refine ⟨b,built,?_⟩
  rw [t.tagged,hit]
  change (ModuleTag.tag (r.typed.q.plan (ModuleFrame.frame snap)) _).slots = _ ∧
    (ModuleTag.tag (r.typed.q.plan (ModuleFrame.frame snap)) _).gates = _ ∧ _
  rw [ModuleTag.slots,ModuleTag.gates,PlanTree.Program.plan,slots,gates]
  exact ⟨rfl,rfl,rfl⟩

-- Count from the end of the tagged tape. Every operand and destination
-- lies strictly before the first public source word and both tag cells.
theorem before_frame (t : Target snap) (r : RefinedProgram snap t.src)
    (hit : t.front = .refined r) :
    ∀ g ∈ t.tape.gates, ∀ i ∈ g.reads,
      i + ModuleApplications.size snap + 2 < t.tape.slots.length := by
  obtain ⟨b,built,slots,gates,_⟩ := framed t r hit
  intro g mem i atGate
  have inside := isolated (p := t.tape) built gates g mem i atGate
  rw [slots]
  simp only [ModuleApplications.size,List.length_append,List.length_cons,List.length_nil]
  omega

#print axioms framed
#print axioms before_frame

variable {t : Target snap}

/-- Geometry of the local form suffices for admission of the tagged,
    framed target. Neither the labels nor the state space need be total. -/
structure Admission (t : Target snap) : Prop where
  sizes : Compare.supported t.tape = true ∧ ProtectedSetup.Limits t.tape
  bits : RetainedBound.bits (Compare.compile t.tape) (CompareWidths.profile t.tape) ≤ 253

theorem Admission.of_form {n H B D : Nat} {pairs : SyncPath.Points}
    {rows : List UnitFlow.Edge} {labels : List Nat} {b : PathTape.FormBlock}
    (built : SyncPath.buildForm n H pairs rows labels 0 = some b)
    (slots : t.tape.slots = b.slots ++ Compare.publicWords (ModuleFrame.frame snap) ++
      [some (ModuleApplications.size snap), some 1])
    (gates : t.tape.gates = b.gates) (width : t.tape.width = 256)
    (shape : SyncPath.Geometry b B D) (small : B+7+D+1 ≤ 253) : Admission t := by
  have kind : Simple t.tape.gates := by rw [gates]; exact shape.simple
  have ok := supported (p := t.tape) kind (by rw [← t.rendered]; exact t.decoded)
  refine ⟨⟨ok,limits ok width⟩,?_⟩
  have slot (j) (h : j < b.slots.length) : t.tape.slots[j]? = b.slots[j]? := by
    rw [slots,List.append_assoc,List.getElem?_append_left h]
  have closed : Closed b.gates (honest t.tape) (free t.tape) := by
    rw [← gates]
    exact honest_closed _
  have fixed (j k) (hx : b.slots[j]? = some (some k)) : honest t.tape j ≤ 1 :=
    honest_pin ((slot j (List.getElem?_eq_some_iff.mp hx).choose).trans hx)
      (shape.pins j k hx)
  have room (j) (hx : b.slots[j]? = some none) : free t.tape j :=
    (slot j (List.getElem?_eq_some_iff.mp hx).choose).trans hx
  obtain ⟨bound,drive⟩ := shape.bounds closed fixed room
  refine Nat.le_trans (retained_bits (depth := D) kind
    (isolated (p := t.tape) built gates) ?_ ?_ bound ?_) small
  · simp [slots]
  · intro j k hj hx
    exact shape.pins j k ((slot j hj).symm.trans hx)
  · intro prices orig
    rw [gates] at orig ⊢
    exact drive prices orig

theorem Admission.cap (h : Admission t) : GoldTrial.cap t.tape = 0 := zero_cap h.bits

theorem Admission.padded_source (h : Admission t) (fuel : Nat) :
    ∃ src : SingleRelease.Source t.tape,
      GoldPaddedWriter.source fuel t.text = some ⟨t.tape,src⟩ ∧
      src.text = t.text ∧ src.fuel = fuel := by
  obtain ⟨ok,size⟩ := h.sizes
  have zero : GoldRequest.zeroCap t.tape = true := beq_iff_eq.mpr h.cap
  let src : SingleRelease.Source t.tape := ⟨t.text,fuel,t.decoded,ok,zero,size⟩
  exact ⟨src,GoldPaddedWriter.source_ok src,rfl,rfl⟩

/-- A checked assignment passes both input readers. A prepared job can
    still fail later during sampling. -/
theorem Admission.padded_inputs (h : Admission t) {xs : List Nat} (checked : Record.check t.tape xs = true)
    (hash : NativeFri.Suite) (fuel : Nat) :
    (∃ job, GoldWriterInput.prepare hash fuel .padded t.text.toUTF8
      (GoldValues.encode xs) = .ok job) ∧
    (∃ words, GoldPaddedPrior.prepare t.tape xs = some words) := by
  refine ⟨?_,GoldPaddedPrior.ready t.decoded checked⟩
  have parsed := GoldValues.accepted (GoldValues.plan_size t.decoded) (Utf8.roundtrip _)
    t.decoded checked
  obtain ⟨src,source,_⟩ := h.padded_source fuel
  simp [GoldWriterInput.prepare,parsed,source]

theorem Admission.padded_graph (h : Admission t) (built : ModuleApplications.target snap = some t)
    (graph : ByteArray)
    (hash : NativeFri.Suite) (fuel : Nat) :
    (∃ job, GoldModulesWriter.prepare hash fuel .padded snap graph = .ok job) ↔
    (∃ text full, GoldModulesWriter.project snap graph = some (text,full)) := by
  cases projected : GoldModulesWriter.project snap graph with
  | none => simp [GoldModulesWriter.prepare,projected]
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨_,_,plan,values⟩ := GoldModulesWriter.project_iff.mp projected
    have eq : text = t.text := by simpa [ModuleApplications.planText,built,eq_comm] using plan
    subst text
    obtain ⟨_,_,p⟩ := GoldModules.projected values
    cases Option.some.inj (built.symm.trans p.built)
    constructor
    · exact fun _ => ⟨_,_,rfl⟩
    · intro _
      simp only [GoldModulesWriter.prepare,projected,p.spelling]
      exact (h.padded_inputs p.checked hash fuel).1

section
variable {snap : Snapshot} (t : Target snap) (r : RefinedProgram snap t.src)
  (hit : t.front = .refined r)

include hit

theorem refined_admission : Admission t := by
  obtain ⟨_,built,slots,gates,width⟩ := framed t r hit
  obtain ⟨_,_,shape,small⟩ := SyncPath.geometry r.inventory built
  exact Admission.of_form built slots gates width shape small

theorem refined_sizes :
    Compare.supported t.tape = true ∧ ProtectedSetup.Limits t.tape :=
  (refined_admission t r hit).sizes

theorem refined_bits :
    RetainedBound.bits (Compare.compile t.tape) (CompareWidths.profile t.tape) ≤ 253 :=
  (refined_admission t r hit).bits

theorem refined_cap : GoldTrial.cap t.tape = 0 :=
  (refined_admission t r hit).cap

theorem padded_source (fuel : Nat) :
    ∃ src : SingleRelease.Source t.tape,
      GoldPaddedWriter.source fuel t.text = some ⟨t.tape,src⟩ ∧
      src.text = t.text ∧ src.fuel = fuel :=
  (refined_admission t r hit).padded_source fuel

theorem padded_inputs {xs : List Nat} (checked : Record.check t.tape xs = true)
    (hash : NativeFri.Suite) (fuel : Nat) :
    (∃ job, GoldWriterInput.prepare hash fuel .padded t.text.toUTF8
      (GoldValues.encode xs) = .ok job) ∧
    (∃ words, GoldPaddedPrior.prepare t.tape xs = some words) :=
  (refined_admission t r hit).padded_inputs checked hash fuel

omit hit

theorem certified (label : GoldModules.classify t = .refined) :
    Nonempty (GoldShared.PaddedSource t.tape t.text) := by
  obtain ⟨q,h⟩ := (GoldModules.classify_refined t).mp label
  obtain ⟨src,_,fields⟩ := padded_source t q h 256
  exact ⟨⟨src,fields⟩⟩

/-- For a compiled refinement, graph projection is sufficient and necessary
    to prepare a padded job. The later sampler may still refuse. -/
theorem padded_graph (built : ModuleApplications.target snap = some t)
    (label : GoldModules.classify t = .refined) (graph : ByteArray)
    (hash : NativeFri.Suite) (fuel : Nat) :
    (∃ job, GoldModulesWriter.prepare hash fuel .padded snap graph = .ok job) ↔
    (∃ text full, GoldModulesWriter.project snap graph = some (text,full)) := by
  obtain ⟨q,h⟩ := (GoldModules.classify_refined t).mp label
  exact (refined_admission t q h).padded_graph built graph hash fuel

#print axioms refined_admission
#print axioms refined_sizes
#print axioms refined_bits
#print axioms refined_cap
#print axioms padded_source
#print axioms padded_inputs
#print axioms certified
#print axioms padded_graph
end
end No.FlowBound

import FlowAdmission
import ModuleClassLimits
import GoldModulesProducer

/- Admission of actual, successfully compiled class refinements. The size
   and width conclusions depend only on the public source. Projection is
   used only to supply a checked assignment for the writer. -/
namespace No.FlowBound
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram)

variable {snap : Snapshot} (t : Target snap) (r : RefinedProgram snap t.src)
  (hit : t.front = .refined r)

include hit

theorem refined_sizes :
    Compare.supported t.tape = true ∧ ProtectedSetup.Limits t.tape := by
  obtain ⟨_,built,_,gates,width⟩ := framed t r hit
  have kind : Simple t.tape.gates := by rw [gates]; exact PathTape.simpleForm built
  have ok := supported kind (by rw [← t.rendered]; exact t.decoded)
  exact ⟨ok,limits ok width⟩

theorem refined_bits :
    RetainedBound.bits (Compare.compile t.tape) (CompareWidths.profile t.tape) ≤ 253 := by
  obtain ⟨b,built,slots,gates,_⟩ := framed t r hit
  obtain ⟨D,depth,outgoing,incoming,small⟩ := r.inventory.depth built
  have slot (j) (h : j < b.slots.length) : t.tape.slots[j]? = b.slots[j]? := by
    rw [slots,List.append_assoc,List.getElem?_append_left h]
  have closed : Closed b.gates (honest t.tape) (free t.tape) := by
    rw [← gates]
    exact honest_closed _
  have fixed (j k) (hx : b.slots[j]? = some (some k)) : honest t.tape j ≤ 1 :=
    honest_pin ((slot j (List.getElem?_eq_some_iff.mp hx).choose).trans hx)
      (PathTape.pinsForm built j k hx)
  have room (j) (hx : b.slots[j]? = some none) : free t.tape j :=
    (slot j (List.getElem?_eq_some_iff.mp hx).choose).trans hx
  have bound := PathTape.spanForm built depth outgoing incoming closed fixed room
  have kind : Simple t.tape.gates := by rw [gates]; exact PathTape.simpleForm built
  refine Nat.le_trans (retained_bits (depth := D) kind
    (isolated (p := t.tape) built gates) ?_ ?_ bound ?_) small
  · simp [slots]
  · intro j k hj hx
    exact PathTape.pinsForm built j k ((slot j hj).symm.trans hx)
  · intro prices orig
    rw [gates] at orig ⊢
    exact PathTape.drivenForm built depth outgoing incoming bound orig

theorem refined_cap : GoldTrial.cap t.tape = 0 := zero_cap (refined_bits t r hit)

theorem padded_source (fuel : Nat) :
    ∃ src : SingleRelease.Source t.tape,
      GoldPaddedWriter.source fuel t.text = some ⟨t.tape,src⟩ ∧
      src.text = t.text ∧ src.fuel = fuel := by
  obtain ⟨ok,size⟩ := refined_sizes t r hit
  have zero : GoldRequest.zeroCap t.tape = true := beq_iff_eq.mpr (refined_cap t r hit)
  let src : SingleRelease.Source t.tape := ⟨t.text,fuel,t.decoded,ok,zero,size⟩
  exact ⟨src,GoldPaddedWriter.source_ok src,rfl,rfl⟩

/-- A checked assignment passes both input readers. A prepared job can
    still fail later during sampling. -/
theorem padded_inputs {xs : List Nat} (checked : Record.check t.tape xs = true)
    (hash : NativeFri.Suite) (fuel : Nat) :
    (∃ job, GoldWriterInput.prepare hash fuel .padded t.text.toUTF8
      (GoldValues.encode xs) = .ok job) ∧
    (∃ words, GoldPaddedPrior.prepare t.tape xs = some words) := by
  refine ⟨?_,GoldPaddedPrior.ready t.decoded checked⟩
  have parsed := GoldValues.accepted (GoldValues.plan_size t.decoded) (Utf8.roundtrip _)
    t.decoded checked
  obtain ⟨src,source,_⟩ := padded_source t r hit fuel
  simp [GoldWriterInput.prepare,parsed,source]

omit hit

-- The existing module producer takes this public certificate separately
-- from a successful projection. Every refined target supplies it.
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
  cases projected : GoldModulesWriter.project snap graph with
  | none => simp [GoldModulesWriter.prepare,projected]
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨_,_,rfl,values,_⟩ := GoldModulesWriter.project_direct built label projected
    obtain ⟨_,_,p⟩ := GoldModules.projected values
    cases Option.some.inj (built.symm.trans p.built)
    obtain ⟨q,h⟩ := (GoldModules.classify_refined t).mp label
    constructor
    · exact fun _ => ⟨_,_,rfl⟩
    · intro _
      simp only [GoldModulesWriter.prepare,projected,p.spelling]
      exact (padded_inputs t q h p.checked hash fuel).1

#print axioms refined_sizes
#print axioms refined_bits
#print axioms refined_cap
#print axioms padded_source
#print axioms padded_inputs
#print axioms certified
#print axioms padded_graph
end No.FlowBound

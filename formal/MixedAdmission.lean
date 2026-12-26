import RefinedAdmission
import MixedWidth

namespace No.FlowBound
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target MixedProgram)

variable {snap : Snapshot} (t : Target snap) (r : MixedProgram snap t.src)
  (hit : t.front = .mixed r)

include hit

theorem mixed_admission : Admission t := by
  obtain ⟨b,built,slots,gates,_⟩ := MixedPath.compile_ok r.built
  obtain ⟨_,_,shape,small⟩ := r.inventory.geometry built
  refine Admission.of_form built ?_ ?_ ?_ shape small
  · rw [t.tagged,hit]
    change (ModuleTag.tag (r.typed.q.plan (ModuleFrame.frame snap)) _).slots = _
    rw [ModuleTag.slots,PlanTree.Program.plan,slots]
  · rw [t.tagged,hit]
    change (ModuleTag.tag (r.typed.q.plan (ModuleFrame.frame snap)) _).gates = _
    rw [ModuleTag.gates,PlanTree.Program.plan,gates]
  · rw [t.tagged,hit]; rfl

theorem mixed_sizes :
    Compare.supported t.tape = true ∧ ProtectedSetup.Limits t.tape :=
  (mixed_admission t r hit).sizes

theorem mixed_bits :
    RetainedBound.bits (Compare.compile t.tape) (CompareWidths.profile t.tape) ≤ 253 :=
  (mixed_admission t r hit).bits

theorem mixed_cap : GoldTrial.cap t.tape = 0 :=
  (mixed_admission t r hit).cap

theorem mixed_padded_source (fuel : Nat) :
    ∃ src : SingleRelease.Source t.tape,
      GoldPaddedWriter.source fuel t.text = some ⟨t.tape,src⟩ ∧
      src.text = t.text ∧ src.fuel = fuel :=
  (mixed_admission t r hit).padded_source fuel

theorem mixed_padded_inputs {xs : List Nat} (checked : Record.check t.tape xs = true)
    (hash : NativeFri.Suite) (fuel : Nat) :
    (∃ job, GoldWriterInput.prepare hash fuel .padded t.text.toUTF8
      (GoldValues.encode xs) = .ok job) ∧
    (∃ words, GoldPaddedPrior.prepare t.tape xs = some words) :=
  (mixed_admission t r hit).padded_inputs checked hash fuel

omit hit

theorem mixed_certified (label : GoldModules.classify t = .mixed) :
    Nonempty (GoldShared.PaddedSource t.tape t.text) := by
  obtain ⟨q,h⟩ := (GoldModules.classify_mixed t).mp label
  obtain ⟨src,_,fields⟩ := mixed_padded_source t q h 256
  exact ⟨⟨src,fields⟩⟩

/-- For a compiled mixed refinement, graph projection is sufficient and necessary
    to prepare a padded job. The later sampler may still refuse. -/
theorem mixed_padded_graph (built : ModuleApplications.target snap = some t)
    (label : GoldModules.classify t = .mixed) (graph : ByteArray)
    (hash : NativeFri.Suite) (fuel : Nat) :
    (∃ job, GoldModulesWriter.prepare hash fuel .padded snap graph = .ok job) ↔
    (∃ text full, GoldModulesWriter.project snap graph = some (text,full)) := by
  obtain ⟨q,h⟩ := (GoldModules.classify_mixed t).mp label
  exact (mixed_admission t q h).padded_graph built graph hash fuel

#print axioms mixed_admission
#print axioms mixed_sizes
#print axioms mixed_bits
#print axioms mixed_cap
#print axioms mixed_padded_source
#print axioms mixed_padded_inputs
#print axioms mixed_certified
#print axioms mixed_padded_graph
end No.FlowBound

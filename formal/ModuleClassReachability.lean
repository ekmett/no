import ModuleApplications
import PathShortening
import PlanLayout

/- The refined module compiler fixes the transition table, the two
   requested constructor positions and the public snapshot. The only
   remaining choice here is a private filling of its actual tape. -/
namespace No.ModuleClassPath
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram)

theorem snapshot_iff {snap : Snapshot} {t : Target snap} {r : RefinedProgram snap t.src}
    (front : t.front = .refined r) :
    (∃ full, Record.check t.tape full = true) ↔
      ∃ xs, PathTape.Path r.inventory.edges r.request.input xs r.request.output ∧ xs ≠ [] := by
  obtain ⟨b,built,slots,gates,_⟩ := compile_ok r.built
  let data := Compare.publicData (ModuleFrame.frame snap)
  have shape : t.program.tape = PathTape.framed 256 [] b data := by
    unfold Target.program
    rw [front]
    change r.typed.q.plan (ModuleFrame.frame snap) = _
    rw [PlanTree.Program.plan,slots,gates]
    rfl
  have width : t.tape.width = 256 := by
    rw [t.tagged]
    change t.program.tape.width = _
    rw [shape]
    rfl
  have fit : ∀ x ∈ [] ++ data, x < 2^256 := by
    obtain ⟨_,frame⟩ := t.bound
    intro x mem
    rw [← width]
    apply TextRecord.decoded_literal t.decoded
    rw [frame]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  obtain ⟨_,_,start,finish⟩ := r.endpoints
  rw [← start,← finish]
  simp only [t.checked,shape]
  exact PathTape.reachable_iff (pre:=[]) built (by decide) fit

#print axioms snapshot_iff
end No.ModuleClassPath

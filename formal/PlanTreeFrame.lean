import PlanTree
import ModuleFrameRound

namespace No.PlanTree
set_option autoImplicit false

-- The public frame contributes only fixed slots. The original record
-- still supplies all inputs, and its gates read the same prefix.
theorem frame_ok {h : EventText.Header} (p : Program h) {words xs : List Nat}
    (binding : Record.Binds p.tree.slots words xs)
    (fit : ∀ x ∈ xs, x < 2^256)
    (locality : ∀ g ∈ p.tree.gates, ∀ j ∈ g.reads, j < p.tree.slots.length)
    (ok : ∀ v, Compare.Stores v 0 xs → Accept p.tree.gates v) (frame : String) :
    Record.prepare (p.plan frame) words = some (xs ++ Compare.publicData frame) ∧
    Record.check (p.plan frame) words = true := by
  have bound : Record.Binds (p.plan frame).slots words (xs ++ Compare.publicData frame) := by
    simpa [Program.plan,Compare.publicWords] using
      Compare.append_binding binding (Compare.publicData frame) []
  have range : Record.InRange (p.plan frame) (xs ++ Compare.publicData frame) := by
    refine ⟨List.forall_mem_append.mpr ⟨fit,fun x hx =>
      Nat.lt_trans (ModuleFrame.public_bound frame x hx) (show 2^249 < 2^256 by decide)⟩,?_⟩
    intro g hg j hj
    rw [List.length_append,binding.width]
    exact Nat.lt_of_lt_of_le (locality g hg j hj) (Nat.le_add_right ..)
  refine ⟨Record.prepare_iff.mpr ⟨bound,range⟩,
    Record.check_iff.mpr ⟨_,bound,range,ok _ ?_⟩⟩
  rw [Compare.stores_values]
  intro j hj
  simp [Record.values,List.getElem?_append_left hj,hj]

#print axioms frame_ok
end No.PlanTree

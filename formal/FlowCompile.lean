import FlowBound
import CompareText
import SyncPath
import CompareWidths

/- A plan with only ring gates is unchanged by integer comparison
   lowering. No new bound on its source or compiled size is needed. -/
namespace No.Compare
open Record
set_option autoImplicit false

theorem compile_ring {p : Plan} (all : ∀ g ∈ p.gates, Ring g) : compile p = p := by
  have keep : basis p.gates = p.gates := by
    apply basis_fixed
    intro g hg
    have ring := all g hg
    cases g <;> first | rfl | contradiction
  have empty : extra p.gates = 0 := by
    rw [← witness_length (fun _ => 0)]
    change ((basis p.gates).flatMap (aux (fun _ => 0))).length = 0
    rw [keep]
    suffices (p.gates.flatMap (aux (fun _ => 0))) = [] by rw [this]; rfl
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨g,hg,used⟩ := List.mem_flatMap.mp hx
    have ring := all g hg
    cases g <;> simp [Ring,aux] at ring used
  rw [no_aux empty,keep]

end No.Compare

namespace No.FlowBound
open Record
set_option autoImplicit false

variable {p : Plan}

theorem compiled (simple : Simple p.gates) : Compare.compile p = p := by
  apply Compare.compile_ring
  intro g mem
  have valid := simple g mem
  cases g <;> first | trivial | contradiction

-- No new cells means that the entire byte policy agrees, including
-- the default zero outside the table.
theorem byte_policy (simple : Simple p.gates) :
    CompareWidths.compiled p = HonestWidths.bytes p := by
  funext i
  by_cases inside : i < p.slots.length
  · exact CompareWidths.old _ inside
  have len := CompareWidths.size p (HonestWidths.bytes p)
  rw [compiled simple] at len
  have noCell : (CompareWidths.table p (HonestWidths.bytes p))[i]? = none :=
    List.getElem?_eq_none (by omega)
  have noFact : (HonestWidths.facts p)[i]? = none :=
    Array.getElem?_eq_none (by rw [(HonestWidths.fixed p).1]; omega)
  simp only [CompareWidths.compiled,CompareWidths.bytes,List.getElem?_toArray,noCell,Option.getD_none]
  simp [HonestWidths.bytes,HonestWidths.get_caps,WidthFlow.read,noFact]

theorem supported (simple : Simple p.gates)
    (decoded : TextRecord.decodePlan (Compare.render p) = some p) : Compare.supported p := by
  obtain ⟨_,_,_,_,slots,gates⟩ := TextRecord.decoded_layout decoded
  simp [Compare.supported,compiled simple,slots,gates,decoded]

-- All reads remain within the path block, before the packed snapshot,
-- frame length and module tag. This includes the form selection gate.
theorem isolated {n H : Nat} {pairs : SyncPath.Points} {edges : List UnitFlow.Edge}
    {labels : List Nat} {b : PathTape.FormBlock}
    (built : SyncPath.buildForm n H pairs edges labels 0 = some b)
    (gates : p.gates = b.gates) :
    ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < b.slots.length := by
  rw [gates]
  exact SyncPath.addressesForm built

#print axioms Compare.compile_ring
#print axioms compiled
#print axioms byte_policy
#print axioms supported
#print axioms isolated
end No.FlowBound

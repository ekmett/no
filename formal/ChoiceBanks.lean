import ChoiceLower
import ChoiceRelationSound

/- Direct singleton equations and general marginals express the same
   equality of counts. Only the latter allocate fresh targets. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open UnitFlow (cost scratch emit)

variable {cs : List Clause} {c : Clause} {v : Values} {i : Nat} {g : Gate}

theorem direct_exact (hit : direct c = some g) : g.holds v ↔ Same v c := by
  unfold direct at hit
  split at hit <;> cases hit <;> simp [Same,Gate.holds,eq_comm]

theorem direct_before (ok : Before i c) (hit : direct c = some g) : ∀ k ∈ g.reads, k < i := by
  unfold direct at hit
  split at hit <;> cases hit <;> simp [Before,Gate.reads] at * <;> grind

theorem direct_no_sum (hit : direct c = some g) :
    (∃ x y, g = .eq x y) ∨ (∃ x, g = .add x x x) := by
  unfold direct at hit
  split at hit <;> cases hit <;> simp

theorem bank_iff {b : List (List Nat)} :
    b ∈ banks cs ↔ ∃ c ∈ cs, direct c = none ∧ b = [c.1,c.2] := by
  simp [banks,List.mem_filterMap]; grind

theorem inputs_before (ok : ∀ c ∈ cs, Before i c) :
    ∀ x, Marginal.Reads (banks cs) x → x < i := by
  rintro x ⟨b,hit,a,ha,hx⟩
  obtain ⟨c,mem,_,rfl⟩ := bank_iff.mp hit
  rcases List.mem_cons.mp ha with rfl | rest
  · exact (ok _ mem).1 x hx
  cases List.mem_singleton.mp rest
  exact (ok _ mem).2 x hx

theorem bank_small (small : ∀ c ∈ cs, Small v c) : Marginal.Small (banks cs) v := by
  intro b hit
  obtain ⟨c,mem,_,rfl⟩ := bank_iff.mp hit
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact small c mem

theorem aligned_iff :
    Accept (cs.filterMap direct) v ∧ Marginal.Aligned (banks cs) v ↔
      ∀ c ∈ cs, Same v c := by
  constructor
  · rintro ⟨quick,shared⟩ c hc
    cases hit : direct c with
    | none =>
      exact shared [c.1,c.2] (bank_iff.mpr ⟨c,hc,hit,rfl⟩) c.1 (by simp) c.2 (by simp)
    | some g =>
      exact (direct_exact hit).mp (quick _ (List.mem_filterMap.mpr ⟨_,hc,hit⟩))
  · intro all
    constructor
    · intro g h
      obtain ⟨c,mem,hit⟩ := List.mem_filterMap.mp h
      exact (direct_exact hit).mpr (all _ mem)
    · intro b h
      obtain ⟨c,mem,_,rfl⟩ := bank_iff.mp h
      simpa [Same,eq_comm] using all c mem

theorem length_two (cs : List Clause) :
    ((banks cs).map List.length).sum = 2*(banks cs).length := by
  have same : (banks cs).map List.length = (banks cs).map (fun _ => 2) := by
    apply List.map_congr_left
    intro b h
    obtain ⟨_,_,_,rfl⟩ := bank_iff.mp h
    rfl
  rw [same,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

#print axioms direct_no_sum
#print axioms aligned_iff
#print axioms inputs_before
end No.ChoiceRelation

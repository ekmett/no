import HonestFlow

/- A positive pinned product bounds both free factors at the actual
   fixed point. Rounding up to bytes preserves the 120-bit limit. -/
namespace No.FlowBound
set_option autoImplicit false
open Record

theorem factor_bytes {p : Plan} {x y z k : Nat}
    (row : Gate.mul x y z ∈ p.gates)
    (xslot : free p x) (yslot : free p y)
    (pin : p.slots[z]? = some (some k)) (nz : 0 < k) (small : k < 2^120) :
    8 * HonestWidths.bytes p x ≤ 120 ∧ 8 * HonestWidths.bytes p y ≤ 120 := by
  have pos : (WidthFlow.read (HonestWidths.facts p) z).pos = true := by
    apply ((HonestWidths.fixed p).2.2.1 z).2
    simp [WidthFlow.read,HonestWidths.start,pin,Nat.ne_of_gt nz]
  have cap : honest p z ≤ 120 := by
    apply Nat.le_trans (honest_literal pin)
    rw [FirstFailure.bitlen,if_neg (Nat.ne_of_gt nz)]
    exact (Nat.log2_lt (Nat.ne_of_gt nz)).mpr small
  have bounds := (HonestWidths.fixed p).2.1 _ row
  simp only [WidthFlow.Obeys,WidthFlow.proposals,List.forall_mem_cons,List.getElem?_toArray,
    pos,Bool.true_or,if_true] at bounds
  have left := (bounds.1 xslot).1
  have right := (bounds.2.1 yslot).1
  unfold honest at cap
  simp only [HonestWidths.bytes,HonestWidths.get_caps]
  by_cases same : x = y <;> simp only [same,↓reduceIte] at left right ⊢ <;> omega

#print axioms factor_bytes
end No.FlowBound

import FlowBound

/- Read the fixed point of the public source plan. These are width
   constraints for packing an honest assignment. They say nothing
   about the truth of any gate on incoming bytes. -/
namespace No.FlowBound
set_option autoImplicit false
open HonestWidths (fixed)
open Record (Plan)

variable {p : Plan} {x y z : Nat}

private theorem equalities (gate : Gate.eq x y ∈ p.gates) :
    (free p x → honest p x ≤ honest p y) ∧ (free p y → honest p y ≤ honest p x) := by
  have bounds := (fixed p).2.1 _ gate
  simp only [WidthFlow.Obeys,WidthFlow.proposals,List.forall_mem_cons,List.getElem?_toArray] at bounds
  exact ⟨fun hx => (bounds.1 hx).1,fun hy => (bounds.2.1 hy).1⟩

-- Repeated inputs give a strictly sharper backwards bound for any
-- positive width. In particular an empty row z + z = z forces zero.
private theorem additions (gate : Gate.add x y z ∈ p.gates) :
    let cap := if x = y then honest p z - 1 else honest p z
    (free p x → honest p x ≤ cap) ∧ (free p y → honest p y ≤ cap) ∧
    (free p z → honest p z ≤ FirstFailure.add (honest p x) (honest p y)) := by
  have bounds := (fixed p).2.1 _ gate
  simp only [WidthFlow.Obeys,WidthFlow.proposals,List.forall_mem_cons,List.getElem?_toArray] at bounds
  exact ⟨fun hx => (bounds.1 hx).1,fun hy => (bounds.2.1 hy).1,fun hz => (bounds.2.2.1 hz).1⟩

theorem honest_closed (p : Plan) : Closed p.gates (honest p) (free p) where
  eqL _ _ gate := (equalities gate).1
  eqR _ _ gate := (equalities gate).2
  addL _ _ _ gate hx := Nat.le_trans ((additions gate).1 hx) (by split <;> omega)
  addR _ _ _ gate hy := Nat.le_trans ((additions gate).2.1 hy) (by split <;> omega)
  add _ _ _ gate hz := Nat.le_trans ((additions gate).2.2 hz) (by unfold FirstFailure.add; split <;> omega)
  zero x gate hx := by
    have le := (additions gate).1 hx
    simp only [if_true] at le
    omega

theorem honest_literal {j k : Nat} (slot : p.slots[j]? = some (some k)) :
    honest p j ≤ FirstFailure.bitlen k := by
  apply Nat.le_trans ((fixed p).2.2.1 j).1
  simp only [WidthFlow.read,HonestWidths.start,Array.getElem?_mapIdx,List.getElem?_toArray,slot,
    Option.map_some,Option.getD_some]
  apply List.foldlRecOn (motive := fun b => FirstFailure.get b j ≤ FirstFailure.bitlen k)
  · simp only [FirstFailure.get,FirstFailure.initial,Array.getElem?_map,List.getElem?_toArray,
      slot,Option.map_some,Option.getD_some]
    exact Nat.min_le_right ..
  · intro b ih g _
    unfold HonestWidths.seed
    split
    · exact Nat.le_trans (FirstFailure.next_le ..) ih
    · exact ih

theorem honest_pin {j k : Nat} (slot : p.slots[j]? = some (some k)) (small : k ≤ 1) :
    honest p j ≤ 1 := by
  apply Nat.le_trans (honest_literal slot)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl|rfl <;> decide

theorem honest_bytes (p : Plan) (j : Nat) :
    8 * HonestWidths.bytes p j ≤ honest p j + 7 := by
  simp only [HonestWidths.bytes,HonestWidths.get_caps,honest]
  omega

#print axioms honest_closed
#print axioms honest_literal
#print axioms honest_pin
#print axioms honest_bytes
end No.FlowBound

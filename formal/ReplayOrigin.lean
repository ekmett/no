import FlowBound

/- A retained slot takes its width from a literal or its input capacity.
   A replayed slot takes the estimate of its definition, with operands
   already at their final widths. This uses no facts about gate truth. -/
namespace No.AffineWidth
open AffineTape (Def Ordered)
open Record (Plan)
set_option autoImplicit false

private theorem origin {ds : List Def} (ordered : Ordered ds)
    (w : Nat) (cap : Nat → Nat) (t : Table) :
    let out := scan w cap t ds
    (∀ i, i ∉ ds.map Def.z → out[i]? = t[i]?) ∧
    ∀ i k, out[i]? = some (some k) → t[i]? = some (some k) ∨
      ∃ d ∈ ds, i = d.z ∧ d.x ≠ i ∧ d.y ≠ i ∧ k = estimate w cap out d := by
  induction ds generalizing t with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ hit => .inl hit⟩
  | cons d ds ih =>
    obtain ⟨fresh,x,y,tail⟩ := ordered
    simp only [List.map_cons,List.mem_cons,not_or] at x y
    let next := step w cap t d
    let out := scan w cap next ds
    obtain ⟨stable,source⟩ := ih tail next
    have same (i : Nat) (ne : i ≠ d.z) : next[i]? = t[i]? := by
      unfold next
      rw [step,Array.getElem?_setIfInBounds,if_neg ne.symm]
    constructor
    · intro i unused
      simp only [List.map_cons,List.mem_cons,not_or] at unused
      exact (stable _ unused.2).trans (same _ unused.1)
    · intro i k hit
      by_cases eq : i = d.z
      · subst i
        have written : next[d.z]? = some (some k) := (stable _ fresh).symm.trans hit
        unfold next at written
        rw [step,Array.getElem?_setIfInBounds,if_pos rfl] at written
        split at written
        · split at written <;> cases written
          refine .inr ⟨d,List.mem_cons_self,rfl,x.1,y.1,?_⟩
          change estimate w cap t d = estimate w cap out d
          have left : out[d.x]? = t[d.x]? := (stable _ x.2).trans (same _ x.1)
          have right : out[d.y]? = t[d.y]? := (stable _ y.2).trans (same _ y.1)
          simp only [estimate,width,left,right]
        contradiction
      rcases source i k hit with kept | ⟨b,mem,rest⟩
      · exact .inl ((same _ eq).symm.trans kept)
      · exact .inr ⟨b,List.mem_cons_of_mem _ mem,rest⟩

theorem propagated_origin (p : Plan) (cap : Nat → Nat) (j : Nat) :
    let r := propagated p cap
    r j ≤ cap j ∨
      (∃ k, p.slots[j]? = some (some k) ∧ r j ≤ FirstFailure.bitlen k) ∨
      ∃ d : Def, d.gate ∈ p.gates ∧ j = d.z ∧ d.x ≠ j ∧ d.y ≠ j ∧
        r j ≤ (if d.op = .add then FirstFailure.add (r d.x) (r d.y)
          else FirstFailure.mul (r d.x) (r d.y)) := by
  let out := scan p.width cap (initial p) (Boundary.definitions .affine p)
  let r := width p.width cap out
  have small : r j ≤ (out[j]?.join).getD (cap j) := Nat.min_le_right ..
  cases hit : out[j]?.join with
  | none => rw [hit] at small; exact .inl small
  | some k =>
    have le : r j ≤ k := by rw [hit] at small; exact small
    rcases (origin (Boundary.ordered .affine p) p.width cap (initial p)).2 j k
        (Option.join_eq_some_iff.mp hit) with lit | ⟨d,mem,eq,x,y,est⟩
    · simp [initial] at lit
      obtain ⟨_,slot,v,rfl,rfl⟩ := lit
      exact .inr (.inl ⟨v,slot,le⟩)
    · have fromPlan := Boundary.included .affine p d.gate (List.mem_map_of_mem mem)
      refine .inr (.inr ⟨d,fromPlan,eq,x,y,?_⟩)
      apply Nat.le_trans le
      rw [est]
      cases op : d.op <;> simp [estimate,op,propagated]

#print axioms propagated_origin
end No.AffineWidth

namespace No.FlowBound
set_option autoImplicit false

-- The seven spare bits account for byte rounding only. Capacities
-- and literal bounds are needed solely on the stated interval.
theorem replay_origin {p : Record.Plan} {lo hi : Nat} (simple : Simple p.gates) (cap h : Nat → Nat)
    (bound : ∀ i, lo ≤ i → i < hi → cap i ≤ h i + 7)
    (literal : ∀ i k, lo ≤ i → i < hi → p.slots[i]? = some (some k) → FirstFailure.bitlen k ≤ h i + 7) :
    Origin p.gates h (AffineWidth.propagated p cap) lo hi := by
  intro i lower upper
  rcases AffineWidth.propagated_origin p cap i with small | ⟨k,atSlot,le⟩ | ⟨d,mem,rfl,x,y,le⟩
  · exact .inl (Nat.le_trans small (bound i lower upper))
  · exact .inl (Nat.le_trans le (literal i k lower upper atSlot))
  have ok := simple _ mem
  cases op : d.op <;> simp [AffineTape.Def.gate,op,FlowBound.simple] at ok mem le
  refine .inr ⟨_,_,mem,x,y,?_⟩
  exact Nat.le_trans le (by unfold FirstFailure.add; split <;> omega)

#print axioms replay_origin
end No.FlowBound

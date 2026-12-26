import FlowAdmission

/- The retained width uses byte-rounded estimates and affine replay.
   Read-only factors inherit their limits from pins or complement sums.
   Neither step requires that an actual assignment satisfies the plan. -/
namespace No.LimbWidth
set_option autoImplicit false
open Record (Plan)

def Written (gs : List Gate) (z : Nat) : Prop :=
  ∃ x y, Gate.add x y z ∈ gs ∨ Gate.mul x y z ∈ gs

def ReadOnly (p : Plan) (i : Nat) : Prop :=
  ¬Written p.gates i

def Limit (p : Plan) (j : Nat) : Prop :=
  ∃ k, p.slots[j]? = some (some k) ∧ k < 2^120

def Protected (p : Plan) (i : Nat) : Prop :=
  ReadOnly p i ∧ (Limit p i ∨ (FlowBound.free p i ∧
    ∃ c k, Gate.add i c k ∈ p.gates ∧ Limit p k))

private theorem bits {k : Nat} (small : k < 2^120) : FirstFailure.bitlen k ≤ 120 := by
  unfold FirstFailure.bitlen
  split
  · exact Nat.zero_le _
  · exact (Nat.log2_lt (by assumption)).mpr small

private theorem pinned {p : Plan} {j : Nat} (l : Limit p j) : FlowBound.honest p j ≤ 120 := by
  obtain ⟨k,slot,small⟩ := l
  exact Nat.le_trans (FlowBound.honest_literal slot) (bits small)

private theorem narrow {p : Plan} {j : Nat} (prot : Protected p j)
    (inside : j < p.slots.length) :
    AffineWidth.propagated p (CompareWidths.capacity p) j ≤ 120 := by
  obtain ⟨read,guarded⟩ := prot
  have small : FlowBound.honest p j ≤ 120 := by
    rcases guarded with direct | ⟨slot,x,k,gate,cap⟩
    · exact pinned direct
    · exact Nat.le_trans ((FlowBound.honest_closed p).addL j x k gate slot) (pinned cap)
  rcases AffineWidth.propagated_origin p (CompareWidths.capacity p) j with direct | literal | driven
  · have le := FlowBound.honest_bytes p j
    simp only [CompareWidths.capacity,CompareWidths.compiled,CompareWidths.old _ inside] at direct
    exact Nat.le_trans direct (by omega)
  · obtain ⟨k,slot,le⟩ := literal
    rcases guarded with ⟨v,hit,bound⟩ | ⟨free,_⟩
    · cases Option.some.inj (Option.some.inj (slot.symm.trans hit))
      exact Nat.le_trans le (bits bound)
    · simp [FlowBound.free,slot] at free
  · obtain ⟨d,gate,eq,_⟩ := driven
    apply False.elim
    apply read
    rw [eq]
    cases d with
    | mk op x y z =>
      cases op with
      | add => exact ⟨x,y,.inl gate⟩
      | scaleLeft => exact ⟨y,x,.inr gate⟩
      | mul => exact ⟨x,y,.inr gate⟩

theorem retained_bits {p : Plan} (width : p.width = 240)
    (all : ∀ g ∈ p.gates, Compare.Ring g)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (mul : ∀ x y z, Gate.mul x y z ∈ p.gates → Protected p x ∧ Protected p y) :
    RetainedBound.bits (Compare.compile p) (CompareWidths.profile p) ≤ 241 := by
  have fixed := Compare.compile_ring all
  let q := Compare.compile p
  let c := CompareWidths.profile p
  let f := FirstFailure.get (RetainedBound.exponents q c)
  have use (i) (hi : i < p.slots.length) :
      f i = AffineWidth.propagated p (CompareWidths.capacity p) i := by
    simp only [f,q,c,RetainedBound.exponents,FirstFailure.get,List.getElem?_toArray,
      List.getElem?_map,CompareWidths.profile,CompareWidths.capacity,fixed,
      List.getElem?_range hi,Option.map_some,Option.getD_some]
  have full (g) (hg : g ∈ p.gates) : FirstFailure.cost (RetainedBound.exponents q c) g ≤ 241 := by
    have le (i) (h : i ∈ g.reads) : f i ≤ 240 := by
      rw [use i (scope g hg i h),← width]
      exact Nat.min_le_left ..
    cases g with
    | add x y z =>
      simp only [Gate.reads,List.forall_mem_cons] at le
      change max (FirstFailure.add (f x) (f y)) (f z) ≤ _
      unfold FirstFailure.add
      split <;> omega
    | eq x y =>
      simp only [Gate.reads,List.forall_mem_cons] at le
      change max (f x) (f y) ≤ _
      omega
    | mul x y z =>
      have a : f x ≤ 120 := by
        rw [use x (scope _ hg _ (by simp [Gate.reads]))]
        exact narrow (mul _ _ _ hg).1 (scope _ hg _ (by simp [Gate.reads]))
      have b : f y ≤ 120 := by
        rw [use y (scope _ hg _ (by simp [Gate.reads]))]
        exact narrow (mul _ _ _ hg).2 (scope _ hg _ (by simp [Gate.reads]))
      have d := le z (by simp [Gate.reads])
      change max (FirstFailure.mul (f x) (f y)) (f z) ≤ _
      unfold FirstFailure.mul
      split <;> try split
      all_goals omega
    | _ => exact Nat.zero_le _
  change RetainedBound.bits q c ≤ 241
  dsimp only [RetainedBound.bits]
  cases h : ((AffinePartition.residuals q c.allow).map
      (FirstFailure.cost (RetainedBound.exponents q c))).max? with
  | none => exact Nat.zero_le _
  | some n =>
    obtain ⟨g,mem,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
    have hit := FlowBound.residual_subset (AffinePartition.partition q c.allow) mem
    rw [show q = p from fixed] at hit
    exact full g hit

#print axioms retained_bits
end No.LimbWidth

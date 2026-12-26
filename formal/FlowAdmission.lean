import FlowCompile
import HonestFlow
import ReplayOrigin
import GoldValues

/- The retained reader uses byte capacities and its own replayed
   expressions. The public width calculation does not assume that an
   arbitrary submitted record satisfies any of the equations. -/
namespace No.FlowBound
open Record
set_option autoImplicit false

private theorem residual_subset {gs ds rs} (split : Boundary.Split gs ds rs) : rs ⊆ gs := by
  induction split with
  | nil => exact fun _ h => h
  | «omit» d _ ih => exact fun _ h => List.mem_cons_of_mem _ (ih h)
  | emit g _ ih => exact List.cons_subset_cons g ih

theorem replay_span {gs : List Gate} {h r : Nat → Nat} {size bits depth : Nat}
    (seed : Span h 0 size bits) (origin : Origin gs h r 0 size)
    (driven : Driven gs r (bits+7+depth)) :
    Span r 0 size (bits+7+depth) := by
  intro i lo hi
  have start := seed i lo hi
  rcases origin i lo hi with bound | ⟨x,y,g,xne,yne,bound⟩
  · omega
  · exact Nat.le_trans bound (driven x y i g xne yne)

private theorem gate_cost {r : FirstFailure.Widths} {limit : Nat} {g : Gate}
    (ok : simple g) (small : ∀ i ∈ g.reads, FirstFailure.get r i ≤ limit) :
    FirstFailure.cost r g ≤ limit+1 := by
  cases g with
  | add =>
    simp [Gate.reads] at small
    simp only [FirstFailure.cost,FirstFailure.add]
    split <;> omega
  | eq =>
    simp [Gate.reads] at small
    simp only [FirstFailure.cost]
    omega
  | _ => contradiction

variable {p : Plan} {size bits depth : Nat}

-- Prices for the packed source and its two tags are deliberately
-- unrestricted. Only addresses mentioned by a gate need a bound.
theorem retained_bits (kind : Simple p.gates)
    (used : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < size)
    (inside : size ≤ p.slots.length)
    (pins : ∀ i k, i < size → p.slots[i]? = some (some k) → k ≤ 1)
    (seed : Span (honest p) 0 size bits)
    (drive : ∀ r, Origin p.gates (honest p) r 0 size → Driven p.gates r (bits+7+depth)) :
    RetainedBound.bits (Compare.compile p) (CompareWidths.profile p) ≤ bits+7+depth+1 := by
  have price (q : Plan) (c : RetainedRecord.Profile q) (plan : q = p)
      (width : c.bytes = HonestWidths.bytes p) : RetainedBound.bits q c ≤ bits+7+depth+1 := by
    subst q
    let cap := fun i => 8 * c.bytes i
    have orig : Origin p.gates (honest p) (AffineWidth.propagated p cap) 0 size := by
      apply replay_origin kind
      · intro i _ _
        rw [show cap i = 8 * HonestWidths.bytes p i by simp [cap,width]]
        exact honest_bytes p i
      · intro i k _ hi slot
        have small := pins i k hi slot
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl|rfl <;> simp [FirstFailure.bitlen,show Nat.log2 1 = 0 by decide] <;> omega
    have replay := replay_span seed orig (drive _ orig)
    dsimp only [RetainedBound.bits]
    cases h : ((AffinePartition.residuals p c.allow).map (FirstFailure.cost (RetainedBound.exponents p c))).max? with
    | none => exact Nat.zero_le _
    | some n =>
      obtain ⟨g,mem,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
      have hit := residual_subset (AffinePartition.partition p c.allow) mem
      apply gate_cost (kind g hit)
      intro i addr
      have lo := used g hit i addr
      simpa only [RetainedBound.exponents,FirstFailure.get,List.getElem?_toArray,
        List.getElem?_map,List.getElem?_range (Nat.lt_of_lt_of_le lo inside),Option.map_some,
        Option.getD_some] using replay i (Nat.zero_le _) lo
  exact price _ _ (compiled kind) (byte_policy kind)


-- The first-failure bound can only improve this estimate.
theorem zero_cap (small :
    RetainedBound.bits (Compare.compile p) (CompareWidths.profile p) ≤ 253) :
    GoldTrial.cap p = 0 := by
  unfold GoldTrial.cap RetainedBound.cap
  omega

private theorem packed (ns : List Nat) (small : ∀ n ∈ ns, n ≤ 32) :
    ns.sum ≤ ns.length * 32 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp small
    rw [List.sum_cons,List.length_cons]
    have := ih later
    omega

-- Neither size bound relies on the cap or on a witness. Count only
-- active residual gates and at most one retained value per slot.
theorem limits (ok : Compare.supported p = true) (width : p.width = 256) :
    ProtectedSetup.Limits p := by
  simp only [Compare.supported,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨size,count⟩,_⟩ := ok
  have active : GoldRequest.active p ≤ 16384 :=
    Nat.le_trans (AffinePartition.active_order (Compare.compile p)
      (CompareWidths.profile p).allow).1.length_le (Nat.le_trans (List.length_filterMap_le ..) count)
  refine ⟨(FriSize.padded_to (k:=15) (by decide) (GoldRequest.active p + 2049) (by omega)).2,?_⟩
  let widths := RetainedRecord.widths (Compare.compile p) (CompareWidths.profile p)
  have small (n : Nat) (hit : n ∈ widths) : n ≤ 32 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    have bound := CompareWidths.fits_width (p:=p) (by omega) (by omega) i
    change 8 * CompareWidths.compiled p i ≤ p.width at bound
    change CompareWidths.compiled p i ≤ 32
    omega
  have len : widths.length ≤ 4096 := by
    simp only [widths,RetainedRecord.widths,List.length_map,RetainedRecord.idsFor,RetainedRecord.indices]
    apply Nat.le_trans (List.length_filter_le ..)
    simpa only [List.length_range,Boundary.mask,List.length_mapIdx] using size
  change widths.sum + 192 + 2048 < 2^18
  have := packed widths small
  omega

#print axioms replay_span
#print axioms retained_bits
#print axioms limits
#print axioms zero_cap
end No.FlowBound

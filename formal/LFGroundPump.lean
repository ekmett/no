import LFGroundOpen

/- Along a branch, a proper decrease of the ordered read list can
   happen at most once per read. Between decreases, revisiting the same
   output would offer a shorter derivation with precisely the same reads. -/
namespace No.LFRelative.Ground.Open
set_option autoImplicit false
open Explicit (Raw)
open Std (HashSet)

variable {rs : List Rule} {cut k h H : Nat} {t : Raw} {xs : List Nat}

private theorem replace_args {ks : List Nat} {ts : List Raw}
    (hit : PaidArgs rs cut h ks ts xs)
    (replace : ∀ j u ys, Paid rs cut j h u ys → ys.Sublist xs →
      ∃ v, Paid rs cut j H v ys) :
    ∃ us, PaidArgs rs cut H ks us xs := by
  induction hit using PaidArgs.rec (motive_1 := fun _ _ _ _ _ => True) with
  | node => trivial
  | nil => exact ⟨[],.nil⟩
  | cons arg _ _ ih =>
    obtain ⟨_,left⟩ := replace _ _ _ arg (List.sublist_append_left ..)
    obtain ⟨_,right⟩ := ih fun j u ys typed sub =>
      replace j u ys typed (sub.trans (List.sublist_append_right ..))
    exact ⟨_,.cons left right⟩

private abbrev outputs (rs : List Rule) := HashSet.ofList (rs.map Rule.out)

-- At the current read list, keep only the possible output keys of
-- derivations up to this height. Each smaller list gets the full set.
private def Covers (rs : List Rule) (cut h : Nat) (xs : List Nat) (available : HashSet Nat) :=
  ∀ j m u, m ≤ h → Paid rs cut j m u xs → j ∈ available

private theorem full : Covers rs cut h xs (outputs rs) := by
  intro j m u _ hit
  cases hit with
  | node member _ =>
    exact HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr (List.mem_map_of_mem member))

private theorem shorten (hit : Paid rs cut k h t xs) {available : HashSet Nat}
    (cover : Covers rs cut h xs available)
    (room : xs.length * (outputs rs).size + available.size ≤ H) :
    ∃ u, Paid rs cut k H u xs := by
  induction h using Nat.strongRecOn generalizing k t xs H available with
  | ind h ih =>
    by_cases shorter : ∃ m < h, ∃ u, Paid rs cut k m u xs
    · obtain ⟨m,lt,u,ok⟩ := shorter
      exact ih m lt ok (fun j n v le => cover j n v (Nat.le_trans le (Nat.le_of_lt lt))) room
    have here := cover k h t (Nat.le_refl h) hit
    have pos : 0 < available.size := by
      rw [← HashSet.length_toList]
      exact List.length_pos_of_mem (HashSet.mem_toList.mpr here)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H ≠ 0 by omega)
    cases hit with
    | @node r d ts reads member args =>
      have reduced : Covers rs cut d (charge cut r.out r.head ++ reads)
          (available.erase r.out) := by
        intro j m u le paid
        apply HashSet.mem_erase.mpr
        refine ⟨beq_eq_false_iff_ne.mpr ?_,cover j m u (by omega) paid⟩
        rintro rfl
        exact shorter ⟨m,Nat.lt_succ_of_le le,u,paid⟩
      suffices ∃ us, PaidArgs rs cut n r.needs us reads by
        obtain ⟨_,ok⟩ := this
        exact ⟨_,.node member ok⟩
      apply replace_args args
      intro j u ys child sub
      have within := sub.trans (List.sublist_append_right (charge cut r.out r.head) reads)
      rcases Nat.lt_or_eq_of_le within.length_le with less | same
      · apply ih d (Nat.lt_succ_self _) child full
        have smaller := Nat.mul_le_mul_right (outputs rs).size less
        rw [Nat.succ_mul] at smaller
        omega
      · rw [within.eq_of_length same] at child ⊢
        apply ih d (Nat.lt_succ_self _) child reduced
        rw [HashSet.size_erase,if_pos here]
        omega

/-- Preserve the exact ordered charges. The new term may differ from
    the witness, and the public search may use a smaller horizon. -/
theorem pump_at (hit : Paid rs cut k h t xs) (high : bound rs xs.length ≤ H) :
    ∃ u, Paid rs cut k H u xs := by
  apply shorten hit full
  rwa [bound,Nat.succ_mul] at high

theorem pump (hit : Paid rs cut k h t xs) :
    ∃ u, Paid rs cut k (bound rs xs.length) u xs :=
  pump_at hit (Nat.le_refl _)

-- At a sufficient horizon, a negative answer also rules out proofs
-- of arbitrary height with the same exact linear resources.
theorem pump_iff {n : Nat} (high : bound rs n ≤ H) :
    (∃ d u ys, Paid rs cut k d u ys ∧ ys.Perm (List.range n)) ↔
      ∃ u ys, Paid rs cut k H u ys ∧ ys.Perm (List.range n) := by
  constructor
  · rintro ⟨d,u,ys,paid,perm⟩
    have len : ys.length = n := by simpa using perm.length_eq
    obtain ⟨term,proof⟩ := pump_at paid (len.symm ▸ high)
    exact ⟨term,_,proof,perm⟩
  · rintro ⟨u,ys,paid,perm⟩
    exact ⟨H,u,ys,paid,perm⟩

#print axioms pump_at
#print axioms pump
#print axioms pump_iff
end No.LFRelative.Ground.Open

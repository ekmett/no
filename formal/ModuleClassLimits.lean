import ModuleClassTransitions
import PathTape

/- A high-degree state needs internal additions in every real layer.
   Use the actual slot budget to trade branching against path length. -/
namespace No.ModuleClassTransitions.Inventory
set_option autoImplicit false
open UnitFlow (Edge)
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)

-- These witnesses budget one binary sum depth per layer and one
-- extra depth in the final bound. Larger state counts leave fewer
-- slots for each row. The first two ranges use edge counts alone,
-- and the last two also charge repeated partial sums.
private def levels (n : Nat) :=
  if n ≤ 18 then 12 else if n ≤ 28 then 8 else if n ≤ 38 then 6 else 5

private theorem width {n len : Nat} (total : n ≤ len)
    (bound : (n+2)*(n+1) + n*len + 2*n ≤ 4096) : n ≤ 44 := by
  apply Nat.le_of_not_gt
  intro over
  have lo : 45 ≤ n := by omega
  have base := Nat.mul_le_mul (show 47 ≤ n+2 by omega) (show 46 ≤ n+1 by omega)
  have arcs := Nat.mul_le_mul lo (Nat.le_trans lo total)
  omega

-- Two extra edges suffice for both padding sources and the sink.
private theorem row {n len d : Nat} (pos : 0 < n) (total : n ≤ len) (degree : d ≤ len)
    (bound : (n+2)*(n+1) + n*len + 2*n + n*(d-2) ≤ 4096) :
    d+2 ≤ 2^(levels n) := by
  unfold levels
  split
  · have base := Nat.mul_le_mul (show 3 ≤ n+2 by omega) (show 2 ≤ n+1 by omega)
    have arcs := Nat.le_mul_of_pos_left len pos
    omega
  split
  · have arcs := Nat.mul_le_mul_right len (show 19 ≤ n by omega)
    omega
  split
  · have lo : 29 ≤ n := by omega
    have base := Nat.mul_le_mul (show 31 ≤ n+2 by omega) (show 30 ≤ n+1 by omega)
    have arcs := Nat.mul_le_mul lo degree
    have scratch := Nat.mul_le_mul_right (d-2) lo
    omega
  · have lo : 39 ≤ n := by omega
    have base := Nat.mul_le_mul (show 41 ≤ n+2 by omega) (show 40 ≤ n+1 by omega)
    have arcs := Nat.mul_le_mul lo (Nat.le_trans lo total)
    have scratch := Nat.mul_le_mul_right (d-2) lo
    omega

private theorem levels_ok {n : Nat} (bound : n ≤ 44) :
    1 ≤ levels n ∧ 1+(n+1)*levels n+7+levels n+1 ≤ 253 := by
  unfold levels
  repeat' first | split | omega

variable {a : Assembly} {c : Certificate a.probe}

theorem edge_count (inv : Inventory a c) :
    inv.edges.length = inv.d.ctors.length * inv.labels.length := by
  have count (m : Nat) : (pairs m inv.labels).length = m * inv.labels.length := by
    induction m with
    | zero => simp [pairs]
    | succ m ih =>
      unfold pairs at *
      simp [List.range_succ,ih,Nat.succ_mul]
  simpa only [List.length_map,count] using congrArg List.length inv.keys

theorem depth (inv : Inventory a c) {b : PathTape.FormBlock}
    (built : PathTape.buildForm inv.d.ctors.length inv.start inv.target inv.edges 0 = some b) :
    ∃ D : Nat, 1 ≤ D ∧
      (∀ k, (inv.edges.map Edge.src).count k + 2 ≤ 2^D) ∧
      (∀ k, (inv.edges.map Edge.dst).count k + 2 ≤ 2^D) ∧
      1+(inv.d.ctors.length+1)*D+7+D+1 ≤ 253 := by
  have pos := Nat.zero_lt_of_lt inv.first
  have total : inv.d.ctors.length ≤ inv.edges.length := by
    rw [inv.edge_count]
    exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr inv.active)
  have size := inv.size
  rw [← inv.edge_count] at size
  obtain ⟨positive,small⟩ := levels_ok (width total size)
  have side (f : Edge → Nat) (which : f = Edge.src ∨ f = Edge.dst) (k : Nat) :
      (inv.edges.map f).count k + 2 ≤ 2^(levels inv.d.ctors.length) := by
    apply row pos total (by simpa only [List.length_map] using
      (List.count_le_length (l:=inv.edges.map f) (a:=k)))
    by_cases inside : k < inv.d.ctors.length
    · exact PathTape.form_cost built f which k inside
    have absent : k ∉ inv.edges.map f := by
      intro hit
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
      rcases which with rfl | rfl
      · exact inside (inv.bounds e mem).1
      · exact inside (inv.bounds e mem).2
    simpa [List.count_eq_zero_of_not_mem absent] using size
  exact ⟨_,positive,side _ (.inl rfl),side _ (.inr rfl),small⟩

#print axioms edge_count
#print axioms depth
end No.ModuleClassTransitions.Inventory

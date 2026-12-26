import SyncWidth

/- One physical lane uses a horizon equal to the size of the state
   space. A label can be defined on only a subset of those states. -/
namespace No.SyncPath
set_option autoImplicit false
open UnitFlow (Edge)

-- A row of degree d needs at least d real edges and d-2 scratch
-- cells in each real layer. More layers force smaller degrees.
private theorem single_depth {n e : Nat} (positive : 0 < n) (nonempty : 0 < e)
    (fit : (n+2)*(n+1)+n*e+2*n ≤ 4096) :
    ∃ D : Nat, 1 ≤ D ∧ 11+n*D ≤ 253 ∧ ∀ d : Nat, d ≤ e →
      (n+2)*(n+1)+n*e+2*n+n*(d-2) ≤ 4096 → d+1 ≤ 2^D := by
  have floor (a : Nat) (lo : a ≤ n) :
      (a+2)*(a+1) ≤ (n+2)*(n+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have narrow (a b : Nat) (lo : a ≤ n) (over : 4096 < (a+2)*(a+1)+a*b+2*a+a*(b-2))
      (d : Nat) (row : d ≤ e)
      (budget : (n+2)*(n+1)+n*e+2*n+n*(d-2) ≤ 4096) : d+1 ≤ b := by
    apply Nat.le_of_not_gt
    intro high
    have := floor a lo
    have := Nat.mul_le_mul lo (by omega : b ≤ e)
    have := Nat.mul_le_mul lo (by omega : b-2 ≤ d-2)
    omega
  by_cases small : n ≤ 20
  · refine ⟨12, by decide, by omega, ?_⟩
    exact narrow 1 4096 positive (by decide)
  by_cases few : n ≤ 30
  · exact ⟨8, by decide, by omega, narrow 21 256 (by omega) (by decide)⟩
  by_cases mid : n ≤ 40
  · exact ⟨6, by decide, by omega, narrow 31 64 (by omega) (by decide)⟩
  by_cases many : n ≤ 48
  · exact ⟨5, by decide, by omega, narrow 41 32 (by omega) (by decide)⟩
  by_cases large : n ≤ 60
  · exact ⟨4, by decide, by omega, narrow 49 16 (by omega) (by decide)⟩
  have bound : n ≤ 61 := by
    apply Nat.le_of_not_gt
    intro big
    have := floor 62 big
    have := Nat.le_mul_of_pos_right n nonempty
    omega
  exact ⟨3, by decide, by omega, narrow 61 8 (by omega) (by decide)⟩

theorem partial_single {n s t : Nat} {rows : List Edge} {f : PathTape.FormBlock}
    (built : PathTape.buildForm n s t rows 0 = some f) :
    ∃ B D, Geometry f B D ∧ B+7+D+1 ≤ 253 := by
  obtain ⟨pos,nonempty,valid⟩ := PathTape.form_rows built
  have fit := PathTape.form_cost built Edge.src (.inl rfl) 0 pos
  obtain ⟨D,depth,small,row⟩ := single_depth pos nonempty (by omega)
  have side (key : Edge → Nat) (which : key = Edge.src ∨ key = Edge.dst) (k : Nat) :
      (rows.map key).count k + 1 ≤ 2^D := by
    apply row _ (by simpa using List.count_le_length (l:=rows.map key) (a:=k))
    by_cases inside : k < n
    · exact PathTape.form_cost built key which k inside
    have absent : k ∉ rows.map key := by
      intro hit
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
      rcases which with rfl|rfl
      · exact inside (valid e mem).1
      · exact inside (valid e mem).2
    rw [List.count_eq_zero_of_not_mem absent]
    simp only [Nat.zero_sub,Nat.mul_zero,Nat.add_zero]
    omega
  exact ⟨1+n*D+1,1,⟨PathTape.simpleForm built,PathTape.pinsForm built,
    PathTape.jointForm built depth (side _ (.inl rfl))
      (fun k => Nat.le_of_succ_le (side _ (.inr rfl) k))⟩,by omega⟩

#print axioms partial_single
end No.SyncPath

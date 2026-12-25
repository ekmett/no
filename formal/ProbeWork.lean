import RunProfiles

/- Count the endpoint comparisons and cached midpoint evaluations
   separately from the legal ranks sent to the LF witness checker. -/
namespace No.RunProfiles
open RankedRuns

variable {α : Type} [DecidableEq α]

-- The depth bounds bisection of rank distance n-1. Two adjacent
-- endpoints need a comparison but no middle value.
def depth (n : Nat) := if n ≤ 2 then 0 else (n-2).log2+1

theorem distance (n : Nat) : n-1 ≤ 2^depth n := by
  unfold depth
  split
  · simp; omega
  · have := Nat.lt_log2_self (n:=n-2)
    omega

private theorem visits (observe : Nat → α) (d lo hi : Nat) (room : hi-lo ≤ 2^d) :
    let t := search observe lo hi
    t.comparisons = 1 + 2*t.midpoints ∧ t.midpoints ≤ hi-lo-1 ∧
    t.midpoints ≤ d * t.ranks.length ∧ (t.ranks = [] → observe lo = observe hi) := by
  induction d generalizing lo hi with
  | zero =>
    simp at room
    rw [search_step]
    split
    · simp [*]
    · rw [if_neg (by omega : ¬lo+1 < hi)]
      simp
  | succ d ih =>
    rw [search_step]
    split
    · simp [*]
    next different =>
      split
      · next range =>
        let mid := lo+(hi-lo)/2
        rw [Nat.pow_succ] at room
        obtain ⟨lc,ls,ld,le⟩ := ih lo mid (by unfold mid; omega)
        obtain ⟨rc,rs,rd,re⟩ := ih mid hi (by unfold mid; omega)
        have changed : 0 < (search observe lo mid).ranks.length +
            (search observe mid hi).ranks.length := by
          by_cases a : (search observe lo mid).ranks = []
          · have b : (search observe mid hi).ranks ≠ [] := fun h =>
              different ((le a).trans (re h))
            simpa [a] using List.length_pos_iff.mpr b
          · have h := List.length_pos_iff.mpr a
            omega
        have left : lo < mid := by unfold mid; omega
        have right : mid < hi := by unfold mid; omega
        unfold mid at *
        simp only [List.length_append,Nat.succ_mul,Nat.mul_add]
        refine ⟨by omega,by omega,by omega,?_⟩
        intro empty
        have := congrArg List.length empty
        simp only [List.length_append,List.length_nil] at this
        omega
      · simp

theorem accounting (observe : Nat → α) (n : Nat) :
    let t := search observe 0 (n-1)
    t.comparisons = 1 + 2*t.midpoints ∧
    t.midpoints ≤ min (n-2) (depth n * t.ranks.length) := by
  obtain ⟨eq,bound,steps,_⟩ := visits observe (depth n) 0 (n-1) (by simpa using distance n)
  exact ⟨eq,Nat.le_min.mpr ⟨by omega,steps⟩⟩

private theorem ordered (observe : Nat → α) (lo hi : Nat) (le : lo ≤ hi) :
    (cuts observe lo hi).Pairwise (· < ·) ∧
      ∀ i ∈ cuts observe lo hi, lo < i ∧ i ≤ hi := by
  rw [cuts_step]
  split
  · simp
  next diff =>
    split
    · let mid := lo+(hi-lo)/2
      have left : lo < mid := by unfold mid; omega
      have right : mid < hi := by unfold mid; omega
      obtain ⟨l,ls⟩ := ordered observe lo mid (by omega)
      obtain ⟨r,rs⟩ := ordered observe mid hi (by omega)
      refine ⟨List.pairwise_append.mpr ⟨l,r,?_⟩,?_⟩
      · exact fun i a j b => Nat.lt_of_le_of_lt (ls i a).2 (rs j b).1
      · intro i h
        rcases List.mem_append.mp h with a|b
        · have := ls i a; omega
        · have := rs i b; omega
    · have : lo ≠ hi := fun eq => diff (congrArg observe eq)
      simp; omega
termination_by hi-lo
decreasing_by all_goals omega

-- Each transition enters a new observation. A repeated value would
-- force equality through its immediately preceding legal rank.
theorem fresh {runs} {view : Int → α} (normal : Normal runs) (constant : Convex view) :
    let obs := atRank runs view
    ((0 :: cuts obs 0 (size runs-1)).map obs).Nodup := by
  let obs := atRank runs view
  have order := ordered obs 0 (size runs-1) (Nat.zero_le _)
  have all : (0 :: cuts obs 0 (size runs-1)).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun i h => (order.2 i h).1,order.1⟩
  dsimp only
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply all.imp_of_mem
  intro i j _ hj earlier equal
  have cut := (List.mem_cons.mp hj).resolve_left (by omega)
  obtain ⟨_,bound,changed⟩ := (transition normal constant j).mp cut
  exact changed ((between normal constant (show i ≤ j-1 by omega) (by omega) bound equal).symm.trans equal)

omit [DecidableEq α] in
theorem size_le {xs ys : List α} (distinct : xs.Nodup) (inside : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (inside List.mem_cons_self)
    have smaller : xs ⊆ left ++ right := by
      intro y hy
      have mem := inside (List.mem_cons_of_mem _ hy)
      have ne : y ≠ x := fun eq => unused (eq ▸ hy)
      simpa [ne] using mem
    have := ih tail smaller
    simp at this ⊢
    omega

theorem finite {runs} {view : Int → α} (normal : Normal runs) (live : 0 < size runs)
    (constant : Convex view) (options : List α)
    (possible : ∀ x ∈ values runs, view x ∈ options) :
    (search (atRank runs view) 0 (size runs-1)).ranks.length + 1 ≤ options.length := by
  suffices h : ((0 :: cuts (atRank runs view) 0 (size runs-1)).map (atRank runs view)) ⊆
      options.map some by
    simpa [cuts] using size_le (fresh normal constant) h
  intro y mem
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
  have valid : i < (values runs).length := by
    rw [length]
    rcases List.mem_cons.mp hit with rfl | h
    · exact live
    · exact ((transition normal constant i).mp h).2.1
  simp only [atRank,select_eq,List.getElem?_eq_getElem valid,Option.map_some]
  exact List.mem_map_of_mem (possible _ (List.getElem_mem valid))

theorem rank_limit {obs : Nat → α} {i n} (hit : i ∈ (search obs 0 (n-1)).ranks) : i < n := by
  obtain ⟨a,b⟩ := (ordered obs 0 (n-1) (Nat.zero_le _)).2 i hit
  omega

#print axioms accounting
#print axioms fresh
#print axioms finite
end No.RunProfiles

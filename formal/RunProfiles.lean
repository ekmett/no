import RunEnvelope

/- Bisect legal ranks, never the gaps between runs. An observation
   may be pruned exactly when equality at the ends implies equality
   in between. Adjacent changes are recorded at their right rank. -/
namespace No.RunProfiles
open RankedRuns

variable {α : Type} [DecidableEq α]

def cuts (observe : Nat → α) (lo hi : Nat) : List Nat :=
  if observe lo = observe hi then []
  else if lo+1 < hi then
    let mid := lo+(hi-lo)/2
    cuts observe lo mid ++ cuts observe mid hi
  else [hi]
termination_by hi-lo
decreasing_by all_goals omega

def Convex (view : Int → α) :=
  ∀ {a x b}, a ≤ x → x ≤ b → view a = view b → view a = view x

private theorem cuts_iff (observe : Nat → α) (lo hi : Nat) (order : lo ≤ hi)
    (steady : ∀ i j k, lo ≤ i → i ≤ j → j ≤ k → k ≤ hi →
      observe i = observe k → observe i = observe j) (i : Nat) :
    i ∈ cuts observe lo hi ↔ lo < i ∧ i ≤ hi ∧ observe (i-1) ≠ observe i := by
  rw [cuts]
  split
  · next same =>
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨left,right,change⟩
    exact change ((steady lo (i-1) hi (Nat.le_refl _) (by omega) (by omega) (by omega) same).symm.trans
      (steady lo i hi (Nat.le_refl _) (by omega) right (by omega) same))
  next diff =>
    split
    · let mid := lo+(hi-lo)/2
      have a : lo < mid := by unfold mid; omega
      have b : mid < hi := by unfold mid; omega
      rw [List.mem_append,cuts_iff observe lo mid (by omega) (fun i j k h m n k' =>
        steady i j k h m n (by omega)) i,
        cuts_iff observe mid hi (by omega) (fun i j k h m n k' =>
        steady i j k (by omega) m n k') i]
      grind only
    · have gap : hi = lo+1 := by
        have : lo ≠ hi := fun eq => diff (congrArg observe eq)
        omega
      subst hi
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        simpa using diff
      · intro h
        omega
termination_by hi-lo
decreasing_by all_goals omega

def atRank (runs : List Span) (view : Int → α) (i : Nat) :=
  (select runs i).map view

def probes (runs : List Span) (view : Int → α) :=
  let last := size runs-1
  let ranks := 0 :: last :: cuts (atRank runs view) 0 last
  (Std.HashSet.ofList (ranks.filterMap (select runs))).toList

theorem probed {runs x} {view : Int → α} :
    x ∈ probes runs view ↔ ∃ i ∈ 0 :: (size runs-1) :: cuts (atRank runs view) 0 (size runs-1),
      select runs i = some x := by
  simp [probes,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.mem_filterMap]

theorem legal {runs view x} (hit : x ∈ probes (α := α) runs view) : x ∈ values runs := by
  obtain ⟨_,_,sel⟩ := probed.mp hit
  rw [select_eq] at sel
  exact List.mem_of_getElem? sel

theorem transition {runs} {view : Int → α}
    (normal : Normal runs) (constant : Convex view) (i : Nat) :
    i ∈ cuts (atRank runs view) 0 (size runs-1) ↔
      0 < i ∧ i < size runs ∧ atRank runs view (i-1) ≠ atRank runs view i := by
  by_cases any : 0 < size runs
  · rw [cuts_iff _ _ _ (Nat.zero_le _)]
    · rw [show i ≤ size runs-1 ↔ i < size runs by omega]
    intro i j k _ left right bound same
    have hk : k < (values runs).length := by rw [length]; omega
    have hj : j < (values runs).length := by omega
    have hi : i < (values runs).length := by omega
    simp only [atRank,select_eq,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hk,Option.map_some,Option.some.injEq] at same ⊢
    exact constant (RunEnvelope.sorted_at normal hj left) (RunEnvelope.sorted_at normal hk right) same
  · rw [show size runs = 0 by omega,cuts]
    simp

theorem representative {runs x} {view : Int → α}
    (normal : Normal runs) (constant : Convex view) (mem : x ∈ values runs) :
    ∃ y ∈ probes runs view, view x = view y := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  rw [← select_eq] at hit
  induction i generalizing x with
  | zero => exact ⟨x,probed.mpr ⟨0,List.mem_cons_self,hit⟩,rfl⟩
  | succ i ih =>
    have bound : i+1 < size runs := by
      rw [← length]
      rw [select_eq] at hit
      exact (List.getElem?_eq_some_iff.mp hit).choose
    by_cases same : atRank runs view i = atRank runs view (i+1)
    · have lt : i < (values runs).length := by rw [length]; omega
      have before : select runs i = some (values runs)[i] := by
        rw [select_eq,List.getElem?_eq_getElem lt]
      obtain ⟨y,test,eq⟩ := ih (List.mem_of_getElem (i:=i) (h:=lt) rfl) before
      simp only [atRank,before,hit,Option.map_some,Option.some.injEq] at same
      exact ⟨_,test,same.symm.trans eq⟩
    · exact ⟨x,probed.mpr ⟨i+1,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        ((transition normal constant (i+1)).mpr ⟨Nat.succ_pos _,bound,same⟩)),hit⟩,rfl⟩

theorem test_iff {runs} {view : Int → α} (normal : Normal runs) (constant : Convex view)
    (test : Int → Bool)
    (stable : ∀ x ∈ values runs, ∀ y ∈ values runs, view x = view y → test x = test y) :
    (probes runs view).all test = true ↔ ∀ x ∈ values runs, test x = true := by
  rw [List.all_eq_true]
  constructor
  · intro ok x mem
    obtain ⟨y,hit,eq⟩ := representative normal constant mem
    exact (stable x mem y (legal hit) eq).trans (ok y hit)
  · exact fun ok x hit => ok x (legal hit)

#print axioms transition
#print axioms representative
#print axioms test_iff
end No.RunProfiles

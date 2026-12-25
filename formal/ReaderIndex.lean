import FactorLabels
import Grouped

/- Group one registration per distinct port of each factor. Equal
   factors at different positions keep their original identities. -/
namespace No.Separator.Incidence

abbrev Readers := Std.HashMap Nat (List (Nat × Nat))

private def entries (ports : α → List Nat) (fs : List α) :=
  fs.zipIdx.flatMap fun (f,j) => (distinct (ports f)).map (·,j)

def buildIndex (ports : α → List Nat) (fs : List α) : Readers :=
  (entries ports fs).groupByKey Prod.fst

def posted (idx : Readers) (i : Nat) : List Nat :=
  (idx[i]?.getD []).map Prod.snd

private theorem one (i : Nat) {xs : List Nat} (nd : xs.Nodup) :
    xs.filter (· == i) = if i ∈ xs then [i] else [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases same : x = i
    · subst x
      simp [ih tail,fresh]
    · simp [same,Ne.symm same,ih tail]

theorem posted_eq (ports : α → List Nat) (fs : List α) (i : Nat) :
    posted (buildIndex ports fs) i = subscribers ports fs i := by
  have positions : fs.zipIdx.map Prod.snd = List.range fs.length := by
    simp [List.zipIdx_map_snd,List.range'_eq_map_range]
  rw [posted,buildIndex,Grouped.lookup,entries,List.filter_flatMap,List.map_flatMap,
    subscribers,← positions,List.map_eq_flatMap (l:=fs.zipIdx) (f:=Prod.snd),List.filter_flatMap]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨f,j⟩ mem
  obtain ⟨_,_,atSlot⟩ := List.mem_zipIdx mem
  have found : fs[j]? = some f := by
    simp [atSlot]
  simp only [List.filter_map,Function.comp_def,one i (distinct_nodup (ports f)),
    mem_distinct]
  by_cases yes : i ∈ ports f <;> simp [found,yes]

private theorem distinct_length (xs : List Nat) : (distinct xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [distinct,List.length_cons]
    split
    · exact Nat.le.step ih
    · exact Nat.succ_le_succ ih

private theorem entry_bound (ports : α → List Nat) (fs : List α) :
    (entries ports fs).length ≤ (fs.map (fun f => (ports f).length)).sum := by
  simp only [entries,List.length_flatMap,List.length_map]
  change (fs.zipIdx.map ((fun f => (distinct (ports f)).length) ∘ Prod.fst)).sum ≤ _
  rw [← List.map_map,List.zipIdx_map_fst]
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (distinct_length _) ih

-- Reading any set of different slots at most once visits no more
-- entries than there were ports, even for incomplete coverage.
theorem posted_work (ports : α → List Nat) (fs : List α) {keys : List Nat} (unique : keys.Nodup) :
    (keys.map (fun i => (posted (buildIndex ports fs) i).length)).sum ≤
      (fs.map (fun f => (ports f).length)).sum := by
  let all := entries ports fs
  let chosen := all.filter fun t => decide (t.1 ∈ keys)
  have parts := Grouped.gather Prod.fst keys unique chosen
    (fun _ hit => of_decide_eq_true (List.mem_filter.mp hit).2)
  apply Nat.le_trans _ (entry_bound ports fs)
  apply Nat.le_trans _ (List.length_filter_le (fun t => decide (t.1 ∈ keys)) all)
  rw [← parts.length_eq,List.length_flatMap]
  apply Nat.le_of_eq
  apply congrArg List.sum
  apply List.map_congr_left
  intro i mem
  rw [posted,buildIndex,Grouped.lookup,List.length_map]
  unfold chosen
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  by_cases atSlot : t.1 = i <;> simp [atSlot,mem]

#print axioms posted_eq
#print axioms posted_work
end No.Separator.Incidence

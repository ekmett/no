import PublicPropagate

/- A gate that can fill a blank cell is always on the worklist.
   The statement concerns availability, even for contradictory plans.
   A previously fixed cell need not agree with a later proposal. -/
namespace No.PublicPropagate
open Record (Plan)

private theorem insert {i j : Nat} (a : Index) (inside : i < a.size) (reads : List Nat) :
    let b := reads.foldl (fun a k => a.modify k (j :: ·)) a
    i < b.size ∧ ∀ t, t ∈ a[i]?.getD [] ∨ (t = j ∧ i ∈ reads) → t ∈ b[i]?.getD [] := by
  induction reads generalizing a with
  | nil => simp [inside]
  | cons k ks ih =>
    obtain ⟨len,more⟩ := ih (a.modify k (j :: ·)) (by simpa using inside)
    refine ⟨len, fun t hit => more t ?_⟩
    rw [Array.getElem?_modify]
    by_cases eq : k = i
    · subst k
      simp only [if_true,Array.getElem?_eq_getElem inside,Option.map_some,Option.getD_some,
        List.mem_cons] at *
      grind
    · simp only [if_neg eq,List.mem_cons] at *
      grind

private theorem collect {i j : Nat} {g : Gate} (a : Index) (inside : i < a.size)
    (entries : List (Gate × Nat))
    (hit : j ∈ a[i]?.getD [] ∨ ((g,j) ∈ entries ∧ i ∈ triggers g)) :
    j ∈ (entries.foldl (fun a e =>
      (triggers e.1).foldl (fun b k => b.modify k (e.2 :: ·)) a) a)[i]?.getD [] := by
  induction entries generalizing a with
  | nil => simpa using hit
  | cons e es ih =>
    obtain ⟨len,more⟩ := insert (j := e.2) a inside (triggers e.1)
    apply ih _ len
    rcases hit with h | ⟨h,read⟩
    · exact .inl (more j (.inl h))
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (more j (.inr ⟨rfl,read⟩))
    · exact .inr ⟨h,read⟩

variable {P : Plan} {i n j : Nat} {g : Gate} {a : Cells}

-- Indexing is by gate position, including repeated gates and both
-- occurrences of a repeated operand. Membership suffices for waking.
theorem indexed (gate : P.gates[j]? = some g) (inside : i < P.slots.length)
    (trigger : i ∈ triggers g) : j ∈ (index P)[i]?.getD [] :=
  collect (g := g) _ (by simpa using inside) _
    (.inr ⟨List.mem_zipIdx_iff_getElem?.mpr gate,trigger⟩)

private theorem unchanged (away : i ∉ triggers g) :
    candidate (a.setIfInBounds i (some n)) g = candidate a g := by
  cases g <;> simp [triggers,candidate] at * <;> simp_all

private theorem address (found : candidate a g = some (i,n)) : i ∈ g.reads := by
  cases g <;> simp [candidate,Gate.reads,Option.bind_eq_some_iff] at *
  · grind
  · grind
  · split at found
    · cases found; exact .inr rfl
    · obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp found
      cases h
      exact .inl rfl

private def Covered (P : Plan) (a : Cells) (todo : List Nat) :=
  ∀ j i n, P.gates.toArray[j]?.bind (candidate a) = some (i,n) →
    a[i]? = some none → j ∈ todo

variable {todo : List Nat} {final : Cells}

private theorem skip (old : Covered P a (j :: todo))
    (done : ∀ i n, P.gates.toArray[j]?.bind (candidate a) = some (i,n) → a[i]? ≠ some none) :
    Covered P a todo := by
  intro r i n found blank
  exact (List.mem_cons.mp (old r i n found blank)).resolve_left
    (fun same => done i n (same ▸ found) blank)

-- Only gates reading the updated wire can acquire new candidates.
-- Forward and reverse equality propagation use the same two triggers.
private theorem wake (size : a.size = P.slots.length) (old : Covered P a (j :: todo))
    (step : P.gates.toArray[j]?.bind (candidate a) = some (i,n)) (blank : a[i]? = some none) :
    Covered P (a.setIfInBounds i (some n)) ((index P)[i]?.getD [] ++ todo) := by
  intro r d v found empty
  obtain ⟨g,gate,hit⟩ := Option.bind_eq_some_iff.mp found
  by_cases touches : i ∈ triggers g
  · have inside := (Array.getElem?_eq_some_iff.mp blank).choose
    rw [size] at inside
    exact List.mem_append_left _ (indexed (by simpa using gate) inside touches)
  have ne : i ≠ d := by
    intro eq
    subst d
    rw [Array.getElem?_setIfInBounds_self] at empty
    split at empty <;> cases empty
  rw [Array.getElem?_setIfInBounds_ne ne] at empty
  rw [unchanged touches] at hit
  have prior := old r d v (Option.bind_eq_some_iff.mpr ⟨g,gate,hit⟩) empty
  rcases List.mem_cons.mp prior with rfl | left
  · rw [gate,Option.bind_some,hit] at step
    cases step
    exact (ne rfl).elim
  · exact List.mem_append_right _ left

private theorem drain (P : Plan) (bound : Nat) (cells final : Cells) (pending : List Nat)
    (ran : run bound P.gates.toArray (index P) cells pending = some final)
    (size : cells.size = P.slots.length) (ready : Covered P cells pending) :
    final.size = P.slots.length ∧ Covered P final [] := by
  induction cells,pending using run.induct bound P.gates.toArray (index P) with
  | case1 a =>
    rw [run] at ran
    cases ran
    exact ⟨size,ready⟩
  | case2 a j todo idle ih =>
    rw [run,idle] at ran
    apply ih ran size (skip ready ?_)
    intro _ _ hit
    rw [idle] at hit
    contradiction
  | case3 a j todo i n step fresh small ih =>
    rw [run,step] at ran
    simp only [dif_pos fresh,if_pos small] at ran
    exact ih ran (by simpa using size) (wake size ready step fresh)
  | case4 a j todo i n step fresh large =>
    rw [run,step] at ran
    simp only [dif_pos fresh,if_neg large] at ran
    contradiction
  | case5 a j todo i n step busy ih =>
    rw [run,step] at ran
    simp only [dif_neg busy] at ran
    apply ih ran size (skip ready ?_)
    intro k v hit
    rw [step] at hit
    cases hit
    exact busy

-- A successful traversal has no remaining blank destination that
-- the candidate rule could fill. No gate truth assumption is needed.
theorem saturated (scope : ∀ g ∈ P.gates, ∀ i ∈ g.reads, i < P.slots.length)
    (ran : run (2^P.width) P.gates.toArray (index P) P.slots.toArray
      (List.range P.gates.length) = some final)
    (mem : g ∈ P.gates) (found : candidate final g = some (i,n)) :
    ∃ v, final[i]? = some (some v) := by
  have start : Covered P P.slots.toArray (List.range P.gates.length) := by
    intro r _ _ hit _
    obtain ⟨g,atIndex,_⟩ := Option.bind_eq_some_iff.mp hit
    rw [List.getElem?_toArray] at atIndex
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp atIndex).choose
  obtain ⟨size,closed⟩ := drain P _ _ _ _ ran (by simp) start
  have inside : i < final.size := size.symm ▸ scope g mem i (address found)
  rw [Array.getElem?_eq_getElem inside]
  cases val : final[i] with
  | some v => exact ⟨v,rfl⟩
  | none =>
    obtain ⟨r,hit⟩ := List.mem_iff_getElem?.mp mem
    have impossible := closed r i n (by simpa [hit] using found) (by simp [inside,val])
    contradiction

-- The square is visited first, before either equality has fired.
-- The second equality enables the reverse direction of the first.
private def reversePlan : Plan :=
  ⟨8, [none,none,none,some 3], [.mul 1 1 0, .eq 1 2, .eq 3 2]⟩

#guard (index reversePlan)[1]? == some [1,0,0]
#guard infer reversePlan == some [(0,9),(1,3),(2,3)]

#print axioms indexed
#print axioms saturated
end No.PublicPropagate

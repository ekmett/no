import PublicValues

/- Evaluate implications of the public literals before comparison
   lowering. An equality can supply either endpoint. A sum or product
   can supply its destination when both operands are known. No witness
   is consulted and no earlier definition can overwrite a fixed cell. -/
namespace No.PublicPropagate
open Record (Plan)
open PublicValues (Pins Valid Matches)

abbrev Cells := Array (Option Nat)
abbrev Index := Array (List Nat)

def triggers : Gate → List Nat
  | .eq x y | .add x y _ | .mul x y _ => [x,y]
  | _ => []

def index (P : Plan) : Index :=
  P.gates.zipIdx.foldl (fun entries pair =>
    (triggers pair.1).foldl (fun a i => a.modify i (pair.2 :: ·)) entries)
    (Array.replicate P.slots.length [])

def candidate (a : Cells) : Gate → Option (Nat × Nat)
  | .eq x y =>
    match a[x]?.join with
    | some v => some (y,v)
    | none => a[y]?.join.map (x,·)
  | .add x y z => do return (z,(← a[x]?.join) + (← a[y]?.join))
  | .mul x y z => do return (z,(← a[x]?.join) * (← a[y]?.join))
  | _ => none

private theorem fewer {a : Cells} {i n : Nat} (fresh : a[i]? = some none) :
    (a.setIfInBounds i (some n)).toList.count none < a.toList.count none := by
  rw [← Array.getElem?_toList] at fresh
  have pos : 0 < a.toList.count none := List.count_pos_iff.mpr (List.mem_of_getElem? fresh)
  obtain ⟨inside,h⟩ := List.getElem?_eq_some_iff.mp fresh
  rw [Array.toList_setIfInBounds,List.count_set inside,h]
  simp only [beq_self_eq_true,if_true]
  change _ - 1 + 0 < _
  omega

-- Each newly public wire wakes its incidence list once. The worklist
-- starts with all gate IDs, so even a reverse chain needs no rescan.
def run (bound : Nat) (gates : Array Gate) (dependents : Index)
    (cells : Cells) (pending : List Nat) : Option Cells :=
  match pending with
  | [] => some cells
  | j::rest =>
    match gates[j]?.bind (candidate cells) with
    | none => run bound gates dependents cells rest
    | some (i,n) =>
      if _fresh : cells[i]? = some none then
        if n < bound then
          run bound gates dependents (cells.setIfInBounds i (some n))
            ((dependents[i]?.getD []) ++ rest)
        else none
      else run bound gates dependents cells rest
termination_by (cells.toList.count none,pending.length)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (fewer _fresh) | exact Prod.Lex.right _ (Nat.lt_succ_self _)

private def entry (start final : Cells) (bound i : Nat) : Option (Nat × Nat) := do
  guard (start[i]? = some none)
  let n ← final[i]?.join
  guard (n < bound)
  return (i,n)

def infer (P : Plan) : Option Pins := do
  let start := P.slots.toArray
  let bound := 2^P.width
  let known ← run bound P.gates.toArray (index P) start (List.range P.gates.length)
  return (List.range start.size).filterMap (entry start known bound)

variable {P : Plan} {pins : Pins} {xs ws : List Nat}

private theorem entry_ok {start final : Cells} {bound i : Nat} {p : Nat × Nat}
    (hit : entry start final bound i = some p) :
    i = p.1 ∧ start[p.1]? = some none ∧ final[p.1]? = some (some p.2) ∧ p.2 < bound := by
  simp [entry,guard,Option.bind_eq_some_iff,Option.join_eq_some_iff] at hit
  grind

theorem valid (hit : infer P = some pins) : Valid P pins := by
  obtain ⟨final,_,out⟩ := Option.bind_eq_some_iff.mp hit
  cases out
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_filterMap.mpr
    apply List.nodup_range.imp
    intro i j ne a ha b hb same
    exact ne ((entry_ok ha).1.trans (same.trans (entry_ok hb).1.symm))
  · intro p hp
    obtain ⟨i,_,found⟩ := List.mem_filterMap.mp hp
    have good := entry_ok found
    exact ⟨by simpa using good.2.1,good.2.2.2⟩

-- A successful traversal can only change a blank cell to a word in
-- range. In particular all public literals are retained verbatim.
private theorem update {bound : Nat} {gates : Array Gate} {dep : Index}
    {a b : Cells} {todo : List Nat} (ran : run bound gates dep a todo = some b) (i : Nat) :
    b[i]? = a[i]? ∨ (a[i]? = some none ∧ ∃ n < bound, b[i]? = some (some n)) := by
  induction a,todo using run.induct bound gates dep with
  | case1 a =>
    rw [run] at ran
    cases ran
    exact .inl rfl
  | case2 a _ _ found ih =>
    rw [run,found] at ran
    exact ih ran
  | case3 a j rest k n found fresh small ih =>
    rw [run,found] at ran
    simp only [dif_pos fresh,if_pos small] at ran
    have next := ih ran
    rw [Array.getElem?_setIfInBounds] at next
    by_cases same : k = i
    · subst k
      have live := (Array.getElem?_eq_some_iff.mp fresh).choose
      rw [if_pos rfl,if_pos live] at next
      exact .inr ⟨fresh,n,small,next.resolve_right fun bad => by cases bad.1⟩
    · rwa [if_neg same] at next
  | case4 _ _ _ _ _ found fresh large =>
    rw [run,found] at ran
    simp only [dif_pos fresh,if_neg large] at ran
    contradiction
  | case5 _ _ _ _ _ found used ih =>
    rw [run,found] at ran
    simp only [dif_neg used] at ran
    exact ih ran

theorem exported (hit : infer P = some pins) :
    run (2^P.width) P.gates.toArray (index P) P.slots.toArray (List.range P.gates.length) =
      some (PublicValues.specialize P pins).slots.toArray := by
  have ok := valid hit
  obtain ⟨final,ran,found⟩ := Option.bind_eq_some_iff.mp hit
  rw [ran]
  apply congrArg some
  apply Array.ext_getElem?
  intro i
  simp only [List.getElem?_toArray]
  by_cases used : i ∈ pins.map Prod.fst
  · obtain ⟨⟨j,n⟩,mem,rfl⟩ := List.mem_map.mp used
    change final[j]? = (PublicValues.specialize P pins).slots[j]?
    rw [PublicValues.pinned ok mem]
    cases found
    obtain ⟨_,_,e⟩ := List.mem_filterMap.mp mem
    exact (entry_ok e).2.2.1
  · rw [PublicValues.unchanged used]
    rcases update ran i with eq | ⟨fresh,n,small,change⟩
    · simpa using eq
    have hi := (Array.getElem?_eq_some_iff.mp fresh).choose
    apply False.elim
    apply used
    cases found
    exact List.mem_map.mpr ⟨(i,n),List.mem_filterMap.mpr
      ⟨i,List.mem_range.mpr hi,by simp [entry,fresh,change,small,guard]⟩,rfl⟩

theorem idle (fixed : ∀ g ∈ P.gates, candidate P.slots.toArray g = none) :
    infer P = some [] := by
  let a := P.slots.toArray
  have empty (todo : List Nat) :
      run (2^P.width) P.gates.toArray (index P) a todo = some a := by
    induction todo with
    | nil => exact run.eq_1 ..
    | cons i rest ih =>
      rw [run,List.getElem?_toArray]
      cases h : P.gates[i]? with
      | none => exact ih
      | some g => simp [a,fixed g (List.mem_of_getElem? h)] at ih ⊢; exact ih
  dsimp only [infer]
  rw [empty]
  have none (i : Nat) : entry a a (2^P.width) i = Option.none := by
    cases hi : a[i]? with
    | none => simp [entry,hi,guard]
    | some value => cases value <;> simp [entry,hi,guard]
  simp [List.filterMap_eq_nil_iff]
  exact fun i _ => none i

-- Any lookup on a determined slot agrees with every satisfying
-- assignment, even if several defining occurrences target the slot.
def Agrees (a : Cells) (v : Values) := ∀ i n, a[i]? = some (some n) → v i = n

private theorem sound {a : Cells} {v : Values} {g : Gate} {i n : Nat}
    (consistent : Agrees a v) (pass : g.holds v) (prop : candidate a g = some (i,n)) :
    v i = n ∧ i ∈ g.reads := by
  cases g with
  | add x y z | mul x y z =>
    simp [candidate,Option.bind_eq_some_iff,Option.join_eq_some_iff] at prop
    obtain ⟨l,left,r,right,rfl,rfl⟩ := prop
    simp only [Gate.holds,consistent _ _ left,consistent _ _ right] at pass
    exact ⟨pass.symm,by simp [Gate.reads]⟩
  | eq x y =>
    simp only [candidate] at prop
    simp only [Gate.holds] at pass
    split at prop
    · rename_i got
      cases prop
      exact ⟨pass.symm.trans (consistent _ _ (Option.join_eq_some_iff.mp got)),by simp [Gate.reads]⟩
    · obtain ⟨_,got,h⟩ := Option.map_eq_some_iff.mp prop
      cases h
      exact ⟨pass.trans (consistent _ _ (Option.join_eq_some_iff.mp got)),by simp [Gate.reads]⟩
  | _ => contradiction

-- Semantic preservation does not depend on visit order. Each visit
-- fetches an actual gate, and a forced value outside the plan width
-- precludes every satisfying assignment.
private theorem preserve (bound : Nat) (gates : Array Gate) (dep : Index) (v : Values)
    (correct : ∀ {a : Cells} {j i n : Nat}, Agrees a v → gates[j]?.bind (candidate a) = some (i,n) →
      v i = n ∧ n < bound) (a : Cells) (todo : List Nat) (known : Agrees a v) :
    ∃ final, run bound gates dep a todo = some final ∧ Agrees final v := by
  induction a,todo using run.induct bound gates dep with
  | case1 cells => exact ⟨_,run.eq_1 ..,known⟩
  | case2 cells j rest skip ih =>
    rw [run,skip]
    exact ih known
  | case3 cells j rest i n found empty small ih =>
    rw [run,found]
    simp only [dif_pos empty,if_pos small]
    apply ih
    intro k y hit
    rw [Array.getElem?_setIfInBounds] at hit
    split at hit
    · subst k
      split at hit <;> cases hit
      exact (correct known found).1
    · exact known k y hit
  | case4 cells j rest i n found _ large =>
    exact (large (correct known found).2).elim
  | case5 cells j rest i n found used ih =>
    rw [run,found]
    simp only [dif_neg used]
    exact ih known

private theorem evaluate (ready : Record.prepare P xs = some ws)
    (pass : Record.check P xs = true) :
    ∃ pins, infer P = some pins ∧ Matches pins ws := by
  obtain ⟨bind,range⟩ := Record.prepare_iff.mp ready
  have initial : Agrees P.slots.toArray (Record.values ws) :=
    fun i n hit => bind.literal (by simpa using hit)
  have gates : Accept P.gates (Record.values ws) := by
    simpa only [Record.check,ready,List.all_eq_true,Record.test_iff] using pass
  have correct {a : Cells} {j i n : Nat} (known : Agrees a (Record.values ws))
      (found : P.gates.toArray[j]?.bind (candidate a) = some (i,n)) :
      Record.values ws i = n ∧ n < 2^P.width := by
    obtain ⟨g,hit,out⟩ := Option.bind_eq_some_iff.mp found
    have mem : g ∈ P.gates := List.mem_of_getElem? (by simpa using hit : P.gates[j]? = some g)
    obtain ⟨eq,used⟩ := sound known (gates _ mem) out
    have inside := range.2 _ mem _ used
    refine ⟨eq,?_⟩
    rw [← eq]
    simpa [Record.values,inside] using range.1 _ (List.getElem_mem inside)
  obtain ⟨final,done,agree⟩ := preserve _ _ (index P) _ correct _ (List.range P.gates.length) initial
  dsimp only [infer]
  rw [done]
  refine ⟨_,rfl,?_⟩
  intro p mem
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp mem
  exact agree _ _ (entry_ok hit).2.2.1

theorem matches_of (hit : infer P = some pins) (ready : Record.prepare P xs = some ws)
    (pass : Record.check P xs = true) : Matches pins ws := by
  obtain ⟨_,yes,agree⟩ := evaluate ready pass
  exact Option.some.inj (yes.symm.trans hit) ▸ agree

theorem complete (pass : Record.check P xs = true) : ∃ pins, infer P = some pins := by
  obtain ⟨w,bind,range,_⟩ := Record.check_iff.mp pass
  obtain ⟨pins,done,_⟩ := evaluate (Record.prepare_iff.mpr ⟨bind,range⟩) pass
  exact ⟨pins,done⟩

-- Backward equality, a definition visited before its inputs and a
-- repeated operand all feed the same worklist. Keep the mixed product.
#guard Id.run do
  let p : Plan := ⟨16,[none,none,none,some 3,none,none],
    [.mul 0 0 1,.mul 1 4 5,.add 2 3 0,.eq 2 3]⟩
  let some pins := infer p | return false
  let q := PublicValues.specialize p pins
  return q.slots == [some 6,some 36,some 3,some 3,none,none] &&
    (infer ⟨16,[some 256,none],[.mul 0 0 1]⟩).isNone

#print axioms valid
#print axioms matches_of
#print axioms complete
end No.PublicPropagate

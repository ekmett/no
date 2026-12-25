import PlanConnection

/- A partial walk can leave many positions unassigned. Coloring the
   visited names by their slots preserves the independent exchanges of
   every other name. Only singleton colors determine an endpoint. -/
namespace No.Pattern.Forced
open Action (Edges)
open OrderCode (Placed Bijective Pins color pin)

private def singles {α : Type} [DecidableEq α] (key : Nat → α) (xs : List Nat) :=
  let rows := xs.map fun i => (i,key i)
  (rows.filter fun r => rows.all fun s => decide (s.2 = r.2 → s.1 = r.1)).map Prod.fst

private def known (fixed : List Nat) (e : Nat × Nat) :=
  fixed.contains e.1 && fixed.contains e.2

private def inferAt (profile : Nat → List Nat) (xs : List Nat) (src needs : Edges)
    (pins : Pins) : Option Edges := do
  guard (Bijective pins)
  let zs ← pin profile xs pins
  let fixed := singles (color profile pins) xs
  let result := Action.project src zs
  -- A shifted path may wrap too early or contradict an observation
  -- away from this tree. Test only facts whose endpoints are fixed.
  guard (∀ e ∈ needs, known fixed e → e ∈ result)
  return result.filter (known fixed)

-- If every start fails, the orientation is impossible. If starts exist
-- but share no facts, the orientation remains open.
private def common : List Edges → Option Edges
  | [] => none
  | es::rows => some (es.filter fun e => rows.all fun row => row.contains e)

private def inferTree (profile : Nat → List Nat) (xs : List Nat) (src needs : Edges)
    (t : Connection.Tree) : Option Edges :=
  if Connection.Prepared needs t then
    common ((Connection.probes src t).filterMap (inferAt profile xs src needs))
  else some []

private def gather (profile : Nat → List Nat) (xs : List Nat) (src needs : Edges) :
    List Connection.Tree → Option Edges
  | [] => some []
  | t::ts => do
    let found ← inferTree profile xs src needs t
    return found ++ (← gather profile xs src needs ts)

def groups (tree : Option Connection.Tree) (src needs : Edges) : List Connection.Tree :=
  if tree.isNone && needs.length < src.length then Connection.forest needs else []

def extend (profile : Nat → List Nat) (xs : List Nat) (src needs : Edges)
    (trees : List Connection.Tree := groups none src needs) : Option Edges := do
  if needs.length < src.length then
    let inferred ← gather profile xs src needs trees
    return (needs ++ inferred).eraseDups
  else return needs

variable {xs ys zs : List Nat} {i x : Nat} {profile : Nat → List Nat}
  {src needs : Edges} {pins : Pins}

private theorem stable {α : Type} [DecidableEq α] {key : Nat → α}
    (scope : ys ⊆ zs) (same : xs.map key = ys.map key)
    (hit : xs[i]? = some x) (single : x ∈ singles key zs) :
    ys[i]? = some x := by
  obtain ⟨⟨a,k⟩,found,rfl⟩ := List.mem_map.mp single
  obtain ⟨mem,all⟩ := List.mem_filter.mp found
  obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
  cases eq
  have matchAt := congrArg (fun row => row[i]?) same
  simp only [List.getElem?_map,hit,Option.map_some] at matchAt
  obtain ⟨y,h,name⟩ := Option.map_eq_some_iff.mp matchAt.symm
  have known := scope (List.mem_of_getElem? h)
  have yes := List.all_eq_true.mp all (y,key y) (List.mem_map_of_mem known)
  exact h.trans (congrArg some (of_decide_eq_true yes name))

private theorem retained {α : Type} [DecidableEq α] {key : Nat → α} {e}
    (scope : ys ⊆ zs) (same : xs.map key = ys.map key)
    (observed : e ∈ Action.project src xs) (fixed : known (singles key zs) e) :
    e ∈ Action.project src ys := by
  obtain ⟨⟨i,j⟩,arc,endpoint⟩ := List.mem_filterMap.mp observed
  simp only [known,Bool.and_eq_true,List.contains_iff_mem] at fixed
  obtain ⟨x,y⟩ := e
  simp [Option.bind_eq_some_iff] at endpoint
  refine List.mem_filterMap.mpr ⟨(i,j),arc,?_⟩
  simp [stable scope same endpoint.1 fixed.1,stable scope same endpoint.2 fixed.2]

private theorem at_slot (nd : xs.Nodup) (spec : Bijective pins) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) (placed : Placed pins ys)
    (hit : pin profile xs pins = some zs) (facts : needs ⊆ Action.project src ys) :
    ∃ row, inferAt profile xs src needs pins = some row ∧ row ⊆ Action.project src ys := by
  obtain ⟨move,same,seed⟩ := OrderCode.pin_sound nd spec hit
  have perm := move.symm.trans order
  have colors := (OrderCode.color_iff (profile:=profile) (move.nodup nd) perm seed).mpr
    ⟨same.symm.trans labels,placed⟩
  have agree : ∀ e ∈ needs, known (singles (color profile pins) xs) e → e ∈ Action.project src zs :=
    fun _ h => retained move.symm.subset colors.symm (facts h)
  refine ⟨(Action.project src zs).filter (known (singles (color profile pins) xs)),?_,?_⟩
  · simp only [inferAt,guard,if_pos spec,if_pos agree,hit,bind,pure,Option.bind_some]
  intro e mem
  obtain ⟨observed,fixed⟩ := List.mem_filter.mp mem
  exact retained order.symm.subset colors observed fixed

private theorem common_subset {rows : List Edges} {row : Edges} (mem : row ∈ rows) :
    ∃ out, common rows = some out ∧ out ⊆ row := by
  cases rows with
  | nil => contradiction
  | cons es rows =>
    refine ⟨_,rfl,?_⟩
    intro e h
    obtain ⟨inHead,inRest⟩ := List.mem_filter.mp h
    rcases List.mem_cons.mp mem with rfl|later
    · exact inHead
    · exact List.contains_iff_mem.mp (List.all_eq_true.mp inRest _ later)

-- Every actual filling is represented by at least one tested root.
-- Intersect consequences within a tree before combining trees.
private theorem inferred (slots : Bijective src) (nd : xs.Nodup) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) (facts : needs ⊆ Action.project src ys)
    (t : Connection.Tree) :
    ∃ out, inferTree profile xs src needs t = some out ∧ out ⊆ Action.project src ys := by
  unfold inferTree
  split
  · next prepared =>
    obtain ⟨pins,mem,placed,spec,_⟩ := Connection.probe prepared slots (order.nodup nd) facts
    obtain ⟨zs,hit⟩ := Option.isSome_iff_exists.mp ((OrderCode.pin_iff nd spec).mpr
      ⟨ys,order,labels,placed⟩)
    obtain ⟨row,yes,sub⟩ := at_slot nd spec order labels placed hit facts
    obtain ⟨out,ok,keep⟩ := common_subset (rows := (Connection.probes src t).filterMap
      (inferAt profile xs src needs)) (List.mem_filterMap.mpr ⟨_,mem,yes⟩)
    exact ⟨out,ok,List.Subset.trans keep sub⟩
  · exact ⟨[],rfl,List.nil_subset _⟩

private theorem gathered (slots : Bijective src) (nd : xs.Nodup) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) (facts : needs ⊆ Action.project src ys)
    (trees : List Connection.Tree) :
    ∃ out, gather profile xs src needs trees = some out ∧ out ⊆ Action.project src ys := by
  induction trees with
  | nil => exact ⟨[],rfl,List.nil_subset _⟩
  | cons t ts ih =>
    obtain ⟨edges,first,keep⟩ := inferred slots nd order labels facts t
    obtain ⟨more,rest,later⟩ := ih
    exact ⟨edges ++ more,by simp [gather,first,rest],List.append_subset.mpr ⟨keep,later⟩⟩

theorem extend_iff (slots : Bijective src) (nd : xs.Nodup) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) :
    (∃ out, extend profile xs src needs = some out ∧ out ⊆ Action.project src ys) ↔
      needs ⊆ Action.project src ys := by
  unfold extend
  split
  · constructor
    · rintro ⟨extra,h,sub⟩ e hit
      obtain ⟨added,_,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      exact sub (Permutation.mem_eraseDups.mpr (List.mem_append_left _ hit))
    · intro facts
      obtain ⟨extra,h,sub⟩ := gathered slots nd order labels facts (groups none src needs)
      refine ⟨(needs ++ extra).eraseDups,by simp [h],?_⟩
      intro e hit
      exact (List.mem_append.mp (Permutation.mem_eraseDups.mp hit)).elim (fun m => facts m) (fun m => sub m)
  · simp

-- The two possible starts agree on the observation alone.
#guard extend (fun _ => []) [10,20,30] [(0,1),(1,2)] [(10,20)] == some [(10,20)]

-- A three-vertex walk cannot use the same slot twice by wrapping
-- around the smaller cycle. The remaining starts all close at 2.
#guard let source := [(0,1),(1,0),(2,3),(3,4),(4,2)]
       extend (fun _ => []) [0,1,2,3,4] source [(0,1),(1,0),(2,3),(3,4)] == some source

#print axioms extend_iff
end No.Pattern.Forced

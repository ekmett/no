import PlanConnection

/- A partial walk can leave many positions unassigned. Coloring the
   visited names individually preserves the independent exchanges of
   every other name. Only singleton colors determine an endpoint. -/
namespace No.Pattern.Forced
open Action (Edges)
open OrderCode (Placed Bijective Pins color pin)

-- Certify each proposed placement once. Its seed witnesses that
-- the remaining names can still fill their original role classes.
structure Trial (profile : Nat → List Nat) (xs : List Nat) where
  pins : Pins
  seed : List Nat
  unique : Bijective pins
  chosen : pin profile xs pins = some seed

private def trial (profile : Nat → List Nat) (xs : List Nat) (p : Pins) :
    Option (Trial profile xs) :=
  if ok : Bijective p then
    match pick : pin profile xs p with
    | some seed => some ⟨p,seed,ok,pick⟩
    | none => none
  else none

def samples (profile : Nat → List Nat) (xs : List Nat) (src needs : Edges)
    (ts : List Connection.Tree) :=
  (ts.filter fun t => decide (Connection.Prepared needs t)).map fun t =>
    (Connection.probes src t).filterMap (trial profile xs)

abbrev Covered {profile xs} (ys : List Nat) (rows : List (List (Trial profile xs))) :=
  ∀ row ∈ rows, ∃ t ∈ row, Placed t.pins ys

variable {xs ys zs : List Nat} {i x : Nat} {profile : Nat → List Nat} {src needs : Edges}

theorem sampled (slots : Bijective src) (nd : xs.Nodup) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) (facts : needs ⊆ Action.project src ys)
    (ts : List Connection.Tree) : Covered ys (samples profile xs src needs ts) := by
  intro row present
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp present
  have prepared := of_decide_eq_true (List.mem_filter.mp mem).2
  obtain ⟨p,found,placed,spec⟩ := Connection.probe prepared slots (order.nodup nd) facts
  obtain ⟨zs,hit⟩ := Option.isSome_iff_exists.mp ((OrderCode.pin_iff nd spec).mpr
    ⟨ys,order,labels,placed⟩)
  have test : trial profile xs p = some ⟨p,zs,spec,hit⟩ := by
    unfold trial
    rw [dif_pos spec]
    split
    · next k present => cases present.symm.trans hit; rfl
    · next missing => cases missing.symm.trans hit
  exact ⟨⟨p,zs,spec,hit⟩,List.mem_filterMap.mpr ⟨p,found,test⟩,placed⟩

theorem sample_size {ts} {row : List (Trial profile xs)}
    (h : row ∈ samples profile xs src needs ts) : row.length ≤ (Connection.vertices src).length := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_trans (List.length_filterMap_le ..) (Connection.probes_size src t)

private def singles {α : Type} [DecidableEq α] (key : Nat → α) (xs : List Nat) :=
  let rows := xs.map fun i => (i,key i)
  (rows.filter fun r => rows.all fun s => decide (s.2 = r.2 → s.1 = r.1)).map Prod.fst

private def known (fixed : List Nat) (e : Nat × Nat) :=
  fixed.contains e.1 && fixed.contains e.2

private def inferAt (src needs : Edges) (t : Trial profile xs) : Option Edges := do
  let fixed := singles (color profile t.pins) xs
  let result := Action.project src t.seed
  -- A shifted path may wrap too early or contradict an observation
  -- away from this tree. Test only facts whose endpoints are fixed.
  guard (∀ e ∈ needs, known fixed e → e ∈ result)
  return result.filter (known fixed)

-- If every start fails, the orientation is impossible. If starts exist
-- but share no facts, the orientation remains open.
private def common : List Edges → Option Edges
  | [] => none
  | es::rows => some (es.filter fun e => rows.all fun row => row.contains e)

private def gather (src needs : Edges) : List (List (Trial profile xs)) → Option Edges
  | [] => some []
  | row::rows => do
    let found ← common (row.filterMap (inferAt src needs))
    return found ++ (← gather src needs rows)

def groups (tree : Option Connection.Tree) (src needs : Edges) : List Connection.Tree :=
  if tree.isNone && needs.length < src.length then Connection.forest needs else []

def extendWith (src needs : Edges) (rows : List (List (Trial profile xs))) : Option Edges := do
  if needs.length < src.length then
    let inferred ← gather src needs rows
    return (needs ++ inferred).eraseDups
  else return needs

def extend (profile : Nat → List Nat) (xs : List Nat) (src needs : Edges) : Option Edges :=
  extendWith src needs (samples profile xs src needs (groups none src needs))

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

private theorem at_slot (nd : xs.Nodup) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) {t : Trial profile xs}
    (placed : Placed t.pins ys) (facts : needs ⊆ Action.project src ys) :
    ∃ row, inferAt src needs t = some row ∧ row ⊆ Action.project src ys := by
  obtain ⟨move,same,seed⟩ := OrderCode.pin_sound nd t.unique t.chosen
  have perm := move.symm.trans order
  have colors := (OrderCode.color_iff (profile:=profile) (move.nodup nd) perm seed).mpr
    ⟨same.symm.trans labels,placed⟩
  have agree : ∀ e ∈ needs, known (singles (color profile t.pins) xs) e →
      e ∈ Action.project src t.seed :=
    fun _ h => retained move.symm.subset colors.symm (facts h)
  refine ⟨(Action.project src t.seed).filter (known (singles (color profile t.pins) xs)),?_,?_⟩
  · simp only [inferAt,guard,if_pos agree,bind,pure,Option.bind_some]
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
private theorem gathered (nd : xs.Nodup) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) (facts : needs ⊆ Action.project src ys)
    {rows : List (List (Trial profile xs))} (ok : Covered ys rows) :
    ∃ out, gather src needs rows = some out ∧ out ⊆ Action.project src ys := by
  induction rows with
  | nil => exact ⟨[],rfl,List.nil_subset _⟩
  | cons row rows ih =>
    obtain ⟨⟨t,mem,placed⟩,later⟩ := List.forall_mem_cons.mp ok
    obtain ⟨candidate,yes,sub⟩ := at_slot nd order labels (t:=t) placed facts
    obtain ⟨out,hit,keep⟩ := common_subset (rows := row.filterMap (inferAt src needs))
      (List.mem_filterMap.mpr ⟨_,mem,yes⟩)
    obtain ⟨more,rest,retained⟩ := ih later
    exact ⟨out ++ more,by simp [gather,hit,rest],
      List.append_subset.mpr ⟨List.Subset.trans keep sub,retained⟩⟩

theorem extended (nd : xs.Nodup) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) (facts : needs ⊆ Action.project src ys)
    {rows : List (List (Trial profile xs))} (ok : Covered ys rows) :
    ∃ out, extendWith src needs rows = some out ∧ out ⊆ Action.project src ys := by
  unfold extendWith
  split
  · obtain ⟨extra,h,sub⟩ := gathered nd order labels facts ok
    refine ⟨(needs ++ extra).eraseDups,by simp [h],?_⟩
    intro e hit
    exact (List.mem_append.mp (Permutation.mem_eraseDups.mp hit)).elim (fun m => facts m) (fun m => sub m)
  · exact ⟨needs,rfl,facts⟩

theorem extend_iff (slots : Bijective src) (nd : xs.Nodup) (order : xs.Perm ys)
    (labels : xs.map profile = ys.map profile) :
    (∃ out, extend profile xs src needs = some out ∧ out ⊆ Action.project src ys) ↔
      needs ⊆ Action.project src ys := by
  constructor
  · rintro ⟨extra,h,sub⟩
    unfold extend extendWith at h
    split at h
    · obtain ⟨added,_,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      exact fun _ hit => sub (Permutation.mem_eraseDups.mpr (List.mem_append_left _ hit))
    · cases h; exact sub
  · exact fun facts => extended nd order labels facts (sampled slots nd order labels facts _)

#print axioms sampled
#print axioms sample_size

-- The two possible starts agree on the observation alone.
#guard extend (fun _ => []) [10,20,30] [(0,1),(1,2)] [(10,20)] == some [(10,20)]

-- A three-vertex walk cannot use the same slot twice by wrapping
-- around the smaller cycle. The remaining starts all close at 2.
#guard let source := [(0,1),(1,0),(2,3),(3,4),(4,2)]
       extend (fun _ => []) [0,1,2,3,4] source [(0,1),(1,0),(2,3),(3,4)] == some source

#print axioms extend_iff
end No.Pattern.Forced

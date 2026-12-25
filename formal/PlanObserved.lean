import PlanForced
import PlanPaths

/- Only names occurring in a payload can distinguish two completions
   of a partial placement. Each must be pinned or unable to occupy
   any of the remaining moving positions. -/
namespace No.Pattern.Observed
open Index
open OrderCode (Pins Placed)
open Action (Edges edges move)

private def remaining (profile : Nat → List Nat) (names : List Nat) (src : Edges) (pins : Pins) :=
  let forced := pins.map Prod.fst
  (Connection.vertices src).filterMap fun i => if i ∈ forced then none else names[i]?.map profile

abbrev Stable (profile : Nat → List Nat) (names : List Nat) (src : Edges)
    (visible : List Nat) (pins : Pins) :=
  ∀ x ∈ visible, x ∈ names → x ∈ pins.map Prod.snd ∨ profile x ∉ remaining profile names src pins

variable {profile : Nat → List Nat} {names xs ys a b seen : List Nat} {src : Edges}
  {pins : Pins} {i x y : Nat} {p q : Ty}

private theorem tracked (ok : Stable profile names src seen pins)
    (perm : names.Perm xs) (same : names.map profile = xs.map profile)
    (nd : xs.Nodup) (left : Placed pins xs) (right : Placed pins ys)
    (slot : i ∈ Connection.vertices src) (visible : x ∈ seen) (hit : xs[i]? = some x) :
    ys[i]? = some x := by
  rcases ok x visible (perm.mem_iff.mpr (List.mem_of_getElem? hit)) with mark | absent
  · exact OrderCode.tracked nd left right mark hit
  by_cases pinned : i ∈ pins.map Prod.fst
  · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp pinned
    exact (right t mem).trans ((left t mem).symm.trans hit)
  have value := congrArg (fun zs => zs[i]?) same
  simp only [List.getElem?_map,hit,Option.map_some] at value
  exact (absent (List.mem_filterMap.mpr ⟨_,slot,by simpa [pinned] using value⟩)).elim

private abbrev Tracks (xs ys seen : List Nat) (i : Nat) :=
  i < xs.length ∧ i < ys.length ∧ ∀ x ∈ seen, xs[i]? = some x ↔ ys[i]? = some x

private abbrev Follows (xs ys seen : List Nat) (src : Edges) :=
  ∀ e ∈ src, Tracks xs ys seen e.1 ∧ Tracks xs ys seen e.2

private theorem follows (ok : Stable profile names (edges a b) seen pins)
    (valid : Action.Valid a b names)
    (l : names.Perm xs) (r : names.Perm ys)
    (lx : names.map profile = xs.map profile) (ly : names.map profile = ys.map profile)
    (left : Placed pins xs) (right : Placed pins ys) :
    Follows xs ys seen (edges a b) := by
  have here (i : Nat) (slot : i ∈ Connection.vertices (edges a b)) (bound : i < names.length) :
      Tracks xs ys seen i := by
    refine ⟨l.length_eq ▸ bound,r.length_eq ▸ bound,?_⟩
    intro x visible
    have nd := valid.2.2.2.2.2
    exact ⟨tracked ok l lx (l.nodup nd) left right slot visible,
      tracked ok r ly (r.nodup nd) right left slot visible⟩
  rintro ⟨i,j⟩ mem
  obtain ⟨u,v⟩ := List.of_mem_zip (List.mem_filter.mp mem).1
  exact ⟨here i (Permutation.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,mem,by simp⟩))
      (valid.2.2.2.1 i u),
    here j (Permutation.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,mem,by simp⟩))
      (valid.2.2.2.2.1 j v)⟩

private theorem related (ok : Follows xs ys seen src) (hx : x ∈ seen) (hy : y ∈ seen) :
    move (Action.project src xs) x = y ↔ move (Action.project src ys) x = y := by
  induction src with
  | nil => exact Iff.rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨⟨⟨li,ri,first⟩,⟨lj,rj,last⟩⟩,more⟩ := List.forall_mem_cons.mp ok
    have input := first _ hx
    have output := last _ hy
    change i < xs.length at li
    change i < ys.length at ri
    change j < xs.length at lj
    change j < ys.length at rj
    simp [li,ri,lj,rj] at input output
    have tail := ih more
    unfold move Action.project at *
    by_cases hit : x = xs[i]
    · have next := (input.mp hit.symm).symm
      simpa [li,ri,lj,rj,List.lookup_cons,hit.symm,next.symm] using output
    have miss : x ≠ ys[i] := fun eq => hit (input.mpr eq.symm).symm
    simpa [li,ri,lj,rj,List.lookup_cons,beq_eq_false_iff_ne.mpr hit,
      beq_eq_false_iff_ne.mpr miss] using tail

private theorem renames (ok : Follows xs ys seen src) (input : Occurrence.names p ⊆ seen)
    (output : Occurrence.names q ⊆ seen)
    (matchAt : ren (move (Action.project src xs)) id p = q) :
    ren (move (Action.project src ys)) id p = q := by
  refine Eq.trans (Occurrence.agree ?_) matchAt
  intro i h
  have next : move (Action.project src xs) i ∈ Occurrence.names q := by
    rw [← matchAt,Occurrence.names_ren]
    exact List.mem_map_of_mem h
  exact (related ok (input h) (output next)).mp rfl

-- Either observation can determine the other. In both directions
-- preserve exactly the occurrences present in the two payload types.
theorem transfer (ok : Stable profile names (edges a b)
      (Occurrence.names p ++ Occurrence.names q) pins)
    (valid : Action.Valid a b names)
    (l : names.Perm xs) (r : names.Perm ys)
    (lx : names.map profile = xs.map profile) (ly : names.map profile = ys.map profile)
    (left : Placed pins xs) (right : Placed pins ys)
    (fit : Paths.Fits (Action.project (edges a b) xs) p q) :
    Paths.Fits (Action.project (edges a b) ys) p q := by
  have rule := follows ok valid l r lx ly left right
  rcases fit with fw|bw
  · exact .inl (renames rule (List.subset_append_left ..) (List.subset_append_right ..) fw)
  have reverse : Follows xs ys (Occurrence.names p ++ Occurrence.names q)
      ((edges a b).map Prod.swap) := by
    intro e hit
    obtain ⟨f,member,rfl⟩ := List.mem_map.mp hit
    exact (rule _ member).symm
  right
  rw [← Action.project_reverse] at bw ⊢
  exact renames reverse (List.subset_append_right ..) (List.subset_append_left ..) bw

private def safe (profile : Nat → List Nat) (xs : List Nat) (src : Edges)
    (seen : List Nat) (pins : Pins) :=
  let left := remaining profile xs src pins
  let fixed := pins.map Prod.snd
  left.isEmpty || seen.all fun i => fixed.contains i || !left.contains (profile i)

private theorem stable (h : safe profile names src (names.filter seen.contains) pins) :
    Stable profile names src seen pins := by
  intro n mem hit
  unfold safe at h
  rcases Bool.or_eq_true_iff.mp h with empty|present
  · right; rw [List.isEmpty_iff.mp empty]; simp
  simpa using List.all_eq_true.mp present n (List.mem_filter.mpr ⟨hit,List.contains_iff_mem.mpr mem⟩)

open Forced (Trial Covered)

private def layouts (src : Edges) (p q : Ty) (row : List (Trial profile names)) : List Pins :=
  (row.filter fun t => decide (Paths.Fits (Action.project src t.seed) p q)).map (·.pins)

def search (src : Edges) (p q : Ty) (rows : List (List (Trial profile names))) :
    Option Placement := do
  let seen := names.filter (Occurrence.names p ++ Occurrence.names q).contains
  let row ← rows.find? fun rs => rs.all fun t => safe profile names src seen t.pins
  return .pinned (layouts src p q row)

variable {rows : List (List (Trial profile names))} {result : Placement}

private theorem picked (hit : search src p q rows = some result) :
    ∃ row ∈ rows, (∀ t ∈ row, Stable profile names src
        (Occurrence.names p ++ Occurrence.names q) t.pins) ∧
      result = .pinned (layouts src p q row) := by
  obtain ⟨row,found,eq⟩ := Option.bind_eq_some_iff.mp hit
  refine ⟨row,List.mem_of_find?_eq_some found,?_,(Option.some.inj eq).symm⟩
  have every := List.find?_some found
  exact fun t mem => stable (List.all_eq_true.mp every t mem)

theorem count {ts needs} {ps : List Pins}
    (ok : search src p q (Forced.samples profile names src needs ts) = some (.pinned ps)) :
    ps.length ≤ (Connection.vertices src).length := by
  obtain ⟨row,mem,_,eq⟩ := picked ok
  cases eq
  rw [layouts,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (Forced.sample_size mem)

theorem sound (hit : search (edges a b) p q rows = some result)
    (valid : Action.Valid a b names) (order : Placement.Allowed profile names result ys) :
    Paths.Fits (Action.project (edges a b) ys) p q := by
  obtain ⟨row,_,ok,rfl⟩ := picked hit
  obtain ⟨perm,labels,pins,mem,placed⟩ := order
  obtain ⟨t,member,rfl⟩ := List.mem_map.mp mem
  obtain ⟨inside,typed⟩ := List.mem_filter.mp member
  obtain ⟨base,same,done⟩ := OrderCode.pin_sound valid.2.2.2.2.2 t.unique t.chosen
  exact transfer (ok _ inside) valid base perm same labels done placed (of_decide_eq_true typed)

theorem complete (hit : search (edges a b) p q rows = some result)
    (valid : Action.Valid a b names) (order : names.Perm ys)
    (labels : names.map profile = ys.map profile) (covered : Covered ys rows)
    (fit : Paths.Fits (Action.project (edges a b) ys) p q) :
    Placement.Allowed profile names result ys := by
  obtain ⟨row,mem,ok,rfl⟩ := picked hit
  obtain ⟨t,member,placed⟩ := covered row mem
  obtain ⟨base,same,done⟩ := OrderCode.pin_sound valid.2.2.2.2.2 t.unique t.chosen
  have typed := transfer (ok _ member) valid order base labels same placed done fit
  exact ⟨order,labels,t.pins,List.mem_map.mpr ⟨t,List.mem_filter.mpr
    ⟨member,decide_eq_true typed⟩,rfl⟩,placed⟩

#print axioms transfer
#print axioms count
#print axioms sound
#print axioms complete
end No.Pattern.Observed

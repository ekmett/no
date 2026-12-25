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

-- A connected walk may resolve the entire match by itself.
private def layouts (src : Edges) (p q : Ty) (row : List (Trial profile names)) :=
  (row.filter fun t => decide (Paths.Fits (Action.project src t.seed) p q)).map
    (fun t => PinRows.entry t.pins)

-- Otherwise each free occurrence may be determined by a different
-- walk. Every surviving start for that walk must give the same image.
private abbrev Explains (src needs : Edges) (p q : Ty)
    (rows : List (List (Trial profile names))) :=
  ren (move needs) id p = q ∧ ∀ x ∈ Occurrence.names p,
    (x ∉ names ∧ move needs x = x) ∨ ∃ row ∈ rows, ∀ t ∈ row,
      Stable profile names src [x,move needs x] t.pins ∧
      move (Action.project src t.seed) x = move needs x

private abbrev Joint (src needs : Edges) (p q : Ty)
    (rows : List (List (Trial profile names))) :=
  Explains src needs p q rows ∨ Explains (src.map Prod.swap) (needs.map Prod.swap) q p rows

-- Keep only the names whose required image this candidate certifies.
-- Compute the remaining marker classes and movement once per trial,
-- irrespective of how often a name occurs in the payload.
private def facts (src needs : Edges) (seen : List Nat) (t : Trial profile names) :=
  let effect := Action.project src t.seed
  let left := remaining profile names src t.pins
  let fixed := t.pins.map Prod.snd
  let known := fun i => !names.contains i || fixed.contains i || !left.contains (profile i)
  seen.filter fun x =>
    let y := move needs x
    known x && known y && move effect x == y

private theorem facts_size (src needs : Edges) (p : Ty) (t : Trial profile names) :
    (facts src needs (names.filter (Occurrence.names p).contains) t).length ≤ names.length :=
  Nat.le_trans (List.length_filter_le ..) (List.length_filter_le ..)

private theorem facts_iff {needs seen} {t : Trial profile names} (hit : x ∈ seen) :
    x ∈ facts src needs seen t ↔ Stable profile names src [x,move needs x] t.pins ∧
      move (Action.project src t.seed) x = move needs x := by
  unfold facts
  rw [List.mem_filter]
  simp only [hit,true_and,Bool.and_eq_true,beq_iff_eq]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨first,last⟩ n mem present
    rcases List.mem_cons.mp mem with rfl|second
    · simpa [present] using first
    · cases List.mem_singleton.mp second
      simpa [present] using last
  · intro stable
    have known (i) (mem : i ∈ [x,move needs x]) :
        (!names.contains i || (t.pins.map Prod.snd).contains i ||
          !(remaining profile names src t.pins).contains (profile i)) = true := by
      by_cases present : i ∈ names
      · simpa [present] using stable i mem present
      · simp [present]
    exact ⟨known _ List.mem_cons_self,known _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

private def explains (src needs : Edges) (p q : Ty) (rows : List (List (Trial profile names))) :=
  let f := move needs
  let touched := Occurrence.names p
  decide (ren f id p = q) && touched.all (fun i => names.contains i || f i == i) &&
    let seen := names.filter touched.contains
    let probes := rows.map fun row => row.map (facts src needs seen)
    seen.all fun x => probes.any fun rs => rs.all fun proved => proved.contains x

private theorem ambient (order : names.Perm ys) (absent : x ∉ names) (src : Edges) :
    move (Action.project src ys) x = x := by
  have none : (Action.project src ys).lookup x = none := by
    apply List.lookup_eq_none_iff.mpr
    rintro ⟨n,m⟩ h
    obtain ⟨⟨i,j⟩,_,read⟩ := List.mem_filterMap.mp h
    simp [Option.bind_eq_some_iff] at read
    exact bne_iff_ne.mpr (fun eq => absent (eq.symm ▸ order.mem_iff.mpr (List.mem_of_getElem? read.1)))
  simp [move,none]

private theorem justified {needs} {rows : List (List (Trial profile names))}
    (ok : explains src needs p q rows) : Explains src needs p q rows := by
  obtain ⟨first,each⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hit,outside⟩ := Bool.and_eq_true_iff.mp first
  refine ⟨of_decide_eq_true hit,?_⟩
  intro x mem
  by_cases live : x ∈ names
  · have select := List.all_eq_true.mp each x (List.mem_filter.mpr ⟨live,List.contains_iff_mem.mpr mem⟩)
    obtain ⟨tests,atRow,all⟩ := List.any_eq_true.mp select
    obtain ⟨row,here,rfl⟩ := List.mem_map.mp atRow
    refine .inr ⟨row,here,?_⟩
    intro t found
    have certificate := List.all_eq_true.mp all (facts src needs
      (names.filter (Occurrence.names p).contains) t) (List.mem_map_of_mem found)
    exact (facts_iff (List.mem_filter.mpr ⟨live,List.contains_iff_mem.mpr mem⟩)).mp
      (List.contains_iff_mem.mp certificate)
  exact .inl ⟨live,by simpa [live] using List.all_eq_true.mp outside x mem⟩

private def matrix (rows : List (List (Trial profile names))) :=
  -- Narrower rows can have uniform effects on wider rows even when
  -- the reverse order does not. Preserve order within each row.
  (rows.mergeSort (fun r s => r.length ≤ s.length)).map fun r =>
    r.map fun t => PinRows.entry t.pins

def search (src needs : Edges) (p q : Ty) (rows : List (List (Trial profile names))) :
    Option Placement :=
  let seen := names.filter (Occurrence.names p ++ Occurrence.names q).contains
  match rows.find? fun rs => rs.all fun t => safe profile names src seen t.pins with
  | some row => some (.pinned (.fixed [layouts src p q row]))
  | none =>
    if explains src needs p q rows || explains (src.map Prod.swap) (needs.map Prod.swap) q p rows
      then some (.pinned (.fixed (matrix rows))) else none

variable {rows : List (List (Trial profile names))} {result : Placement} {needs : Edges}

private theorem picked (hit : search src needs p q rows = some result) :
    (∃ row ∈ rows, (∀ t ∈ row, Stable profile names src
        (Occurrence.names p ++ Occurrence.names q) t.pins) ∧
      result = .pinned (.fixed [layouts src p q row])) ∨
    (Joint src needs p q rows ∧ result = .pinned (.fixed (matrix rows))) := by
  dsimp only [search] at hit
  split at hit
  · next row found =>
    cases hit
    refine .inl ⟨row,List.mem_of_find?_eq_some found,?_,rfl⟩
    have every := List.find?_some found
    exact fun t mem => stable (List.all_eq_true.mp every t mem)
  · split at hit <;> try contradiction
    next ok =>
      cases hit
      exact .inr ⟨(Bool.or_eq_true_iff.mp ok).imp justified justified,rfl⟩

private theorem accounted : Covered ys rows ↔
    ∀ r ∈ matrix rows, ∃ p ∈ r, Placed p.pins ys := by
  constructor
  · intro cover r mem
    obtain ⟨row,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨t,h,done⟩ := cover row ((List.mergeSort_perm ..).subset hit)
    exact ⟨PinRows.entry t.pins,List.mem_map_of_mem h,done⟩
  · intro cover row hit
    obtain ⟨p,mem,done⟩ := cover _ (List.mem_map_of_mem (f:=fun r => r.map
      (fun t : Trial profile names => PinRows.entry t.pins)) ((List.mergeSort_perm ..).symm.subset hit))
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨t,h,done⟩

private theorem explained (proof : Explains (edges a b) needs p q rows)
    (valid : Action.Valid a b names) (order : names.Perm ys)
    (labels : names.map profile = ys.map profile) (covered : Covered ys rows) :
    ren (move (Action.project (edges a b) ys)) id p = q := by
  refine Eq.trans (Occurrence.agree ?_) proof.1
  intro x seen
  rcases proof.2 x seen with ⟨absent,stay⟩|⟨row,mem,all⟩
  · exact (ambient order absent _).trans stay.symm
  obtain ⟨t,member,placed⟩ := covered row mem
  obtain ⟨safeAt,typed⟩ := all t member
  obtain ⟨base,same,done⟩ := OrderCode.pin_sound valid.2.2.2.2.2 t.unique t.chosen
  have rule := follows safeAt valid base order same labels done placed
  exact (related rule List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)).mp typed

theorem count {ts} {rs : PinRows.Rows}
    (ok : search src needs p q (Forced.samples profile names src needs ts) = some (.pinned (.fixed rs)))
    {r} (inside : r ∈ rs) : r.length ≤ (Connection.vertices src).length := by
  rcases picked ok with ⟨row,mem,_,eq⟩|⟨_,eq⟩
  · cases eq
    cases List.mem_singleton.mp inside
    rw [layouts,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Forced.sample_size mem)
  · cases eq
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp inside
    rw [List.length_map]
    exact Forced.sample_size ((List.mergeSort_perm ..).subset mem)

theorem sound (hit : search (edges a b) needs p q rows = some result)
    (valid : Action.Valid a b names) (order : Placement.Allowed profile names result ys) :
    Paths.Fits (Action.project (edges a b) ys) p q := by
  rcases picked hit with ⟨row,_,ok,rfl⟩|⟨proof,rfl⟩
  · obtain ⟨perm,labels,placed⟩ := order
    obtain ⟨pins,mem,here⟩ := placed _ List.mem_cons_self
    obtain ⟨t,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inside,typed⟩ := List.mem_filter.mp member
    obtain ⟨base,same,done⟩ := OrderCode.pin_sound valid.2.2.2.2.2 t.unique t.chosen
    exact transfer (ok _ inside) valid base perm same labels done here (of_decide_eq_true typed)
  · obtain ⟨perm,labels,placed⟩ := order
    have covered := accounted.mpr placed
    rcases proof with fw|bw
    · exact .inl (explained fw valid perm labels covered)
    · rw [← Action.edges_reverse a b] at bw
      right
      rw [← Action.project_reverse,← Action.edges_reverse a b]
      exact explained bw valid.symm perm labels covered

theorem complete (hit : search (edges a b) needs p q rows = some result)
    (valid : Action.Valid a b names) (order : names.Perm ys)
    (labels : names.map profile = ys.map profile) (covered : Covered ys rows)
    (fit : Paths.Fits (Action.project (edges a b) ys) p q) :
    Placement.Allowed profile names result ys := by
  rcases picked hit with ⟨row,mem,ok,rfl⟩|⟨_,rfl⟩
  · obtain ⟨t,member,placed⟩ := covered row mem
    obtain ⟨base,same,done⟩ := OrderCode.pin_sound valid.2.2.2.2.2 t.unique t.chosen
    have typed := transfer (ok _ member) valid order base labels same placed done fit
    refine ⟨order,labels,?_⟩
    intro r hit
    cases List.mem_singleton.mp hit
    exact ⟨PinRows.entry t.pins,List.mem_map.mpr
      ⟨t,List.mem_filter.mpr ⟨member,decide_eq_true typed⟩,rfl⟩,placed⟩
  · exact ⟨order,labels,accounted.mp covered⟩

#print axioms facts_size
#print axioms facts_iff
#print axioms transfer
#print axioms count
#print axioms sound
#print axioms complete
end No.Pattern.Observed

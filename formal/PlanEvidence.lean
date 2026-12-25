import PlanAction

/- An occurrence mask is computed once per lexical name on either
   side. Only names whose masks changed can be endpoints. -/
namespace No.Pattern.Action
open Index
open Occurrence (mark present)

private abbrev Marked := Nat × Ty × Ty

private def label (p q : Ty) (i : Nat) : Marked :=
  (i,ren (mark i) id p,ren (mark i) id q)

private def observations (names : List Nat) (p q : Ty) :=
  names.filterMap fun i =>
    let t := label p q i
    if t.2.1 = t.2.2 then none else some t

def changed (names : List Nat) (p q : Ty) : List Nat :=
  (observations names p q).map Prod.fst

private def joins (blank : Ty) (x y : Marked) : Option (Nat × Nat) :=
  if x.1 ≠ y.1 ∧ x.2.1 ≠ blank ∧ x.2.1 = y.2.2 then some (x.1,y.1) else none

def demands (names : List Nat) (p q : Ty) : Edges :=
  let xs := observations names p q
  let blank := ren (fun _ => 1) id p
  xs.flatMap fun x => xs.filterMap (joins blank x)

theorem project_reverse (es : Edges) (zs : List Nat) :
    project (es.map Prod.swap) zs = (project es zs).map Prod.swap := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    cases hi : zs[i]? <;> cases hj : zs[j]? <;> simp [project,hi,hj] at ih ⊢ <;> exact ih

theorem edges_reverse (a b : List Nat) :
    edges b a = (edges a b).map Prod.swap := by
  induction a generalizing b with
  | nil => simp [edges]
  | cons i a ih =>
    cases b with
    | nil => simp [edges]
    | cons j b =>
      have tail := ih b
      by_cases same : i = j
      · subst i; simpa [edges] using tail
      · simpa [edges,same,Ne.symm same] using tail

variable {names a b zs : List Nat} {p q : Ty} {x y : Nat}

theorem changed_eq (names : List Nat) (p q : Ty) :
    changed names p q = names.filter (fun i => decide (ren (mark i) id p ≠ ren (mark i) id q)) := by
  induction names with
  | nil => rfl
  | cons i names ih =>
    by_cases same : ren (mark i) id p = ren (mark i) id q <;>
      simp [changed,observations,label,same] at ih ⊢ <;> exact ih

private theorem observations_eq (names : List Nat) (p q : Ty) :
    observations names p q = (changed names p q).map (label p q) := by
  rw [changed_eq]
  induction names with
  | nil => rfl
  | cons i names ih =>
    by_cases same : ren (mark i) id p = ren (mark i) id q <;>
      simp [observations,label,same] at ih ⊢ <;> exact ih

private def pair (p q : Ty) (i j : Nat) :=
  if i ≠ j ∧ present i p ∧ ren (mark i) id p = ren (mark j) id q then some (i,j) else none

private theorem pairs (names : List Nat) (p q : Ty) :
    demands names p q =
      (changed names p q).flatMap fun i => (changed names p q).filterMap (pair p q i) := by
  unfold demands
  rw [observations_eq]
  simp only [List.flatMap_map,List.filterMap_map]
  rfl

theorem mem_demands :
    (x,y) ∈ demands names p q ↔
      x ∈ changed names p q ∧ y ∈ changed names p q ∧ x ≠ y ∧
      present x p ∧ ren (mark x) id p = ren (mark y) id q := by
  rw [pairs]
  constructor
  · intro hit
    obtain ⟨i,left,right⟩ := List.mem_flatMap.mp hit
    obtain ⟨j,mem,eq⟩ := List.mem_filterMap.mp right
    unfold pair at eq
    split at eq <;> try contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨left,mem,by assumption⟩
  · rintro ⟨left,right,ok⟩
    exact List.mem_flatMap.mpr ⟨_,left,List.mem_filterMap.mpr ⟨_,right,if_pos ok⟩⟩

private theorem moved {es : Edges} (diff : x ≠ y) (hit : move es x = y) :
    (x,y) ∈ es := by
  induction es with
  | nil => exact (diff hit).elim
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    by_cases atHead : x = i
    · subst i
      simp [move] at hit
      simp [hit]
    · exact List.mem_cons_of_mem _ (ih (by
        simpa [move,List.lookup_cons,beq_eq_false_iff_ne.mpr atHead] using hit))

private theorem mapped {e : Edges} (diff : x ≠ y) (active : present x p)
    (hit : ren (mark x) id p = ren (mark y) id q)
    (ok : ren (move e) id p = q) : (x,y) ∈ e :=
  moved diff (Occurrence.forced active hit ok)

-- Either direction of a successful normalized observation imposes
-- the same ordered pair of lexical names.
theorem demanded (valid : Action.Valid a b zs) (hp : normal p = p) (hq : normal q = q)
    (evidence : normal (instMany (abstractMotive (Tower.arguments a zs) p)
          ((Tower.arguments b zs).map Ix.var)) = q ∨
      normal (instMany (abstractMotive (Tower.arguments b zs) q)
          ((Tower.arguments a zs).map Ix.var)) = p) :
    demands names p q ⊆ project (edges a b) zs := by
  rintro ⟨x,y⟩ hit
  obtain ⟨_,_,diff,active,same⟩ := mem_demands.mp hit
  rcases evidence with fw | bw
  · rw [substituted valid,normal_ren,hp] at fw
    exact mapped diff active same fw
  · rw [substituted valid.symm,normal_ren,hq] at bw
    have reverse := mapped diff.symm (Occurrence.present_transfer active same) same.symm bw
    rw [edges_reverse,project_reverse] at reverse
    obtain ⟨⟨i,j⟩,mem,eq⟩ := List.mem_map.mp reverse
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact mem

-- Transpose a filtered product without assuming unique names. The
-- two enumerations need not emit their edges in the same order.
private theorem weave (xs : List α) (f : α → Option β) (g : α → List β) :
    (xs.filterMap f ++ xs.flatMap g).Perm
      (xs.flatMap fun x => match f x with
        | none => g x
        | some y => y :: g x) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [List.filterMap_cons,List.flatMap_cons,List.flatMap_cons]
    have step := (List.perm_append_comm (l₁:=xs.filterMap f) (l₂:=g x)).append_right (xs.flatMap g)
    rw [List.append_assoc,List.append_assoc] at step
    have together := step.trans (ih.append_left (g x))
    cases hit : f x
    · exact together
    · exact .cons _ together

private theorem transpose (xs ys : List α) (f : α → α → Option β) :
    (xs.flatMap fun x => ys.filterMap (f x)).Perm
      (ys.flatMap fun y => xs.filterMap (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    apply (ih.append_left _).trans
    simpa only [List.filterMap_cons] using
      weave ys (f x) (fun y => xs.filterMap (fun a => f a y))

private theorem reversed (p q : Ty) (x y : Nat) :
    pair q p y x = (pair p q x y).map Prod.swap := by
  unfold pair
  split <;> split
  · rfl
  · next l r => exact (r ⟨l.1.symm,Occurrence.present_transfer l.2.1 l.2.2,l.2.2.symm⟩).elim
  · next l r => exact (l ⟨r.1.symm,Occurrence.present_transfer r.2.1 r.2.2,r.2.2.symm⟩).elim
  · rfl

theorem demands_flip (names : List Nat) (p q : Ty) :
    (demands names q p).Perm ((demands names p q).map Prod.swap) := by
  have same : changed names q p = changed names p q := by
    rw [changed_eq,changed_eq]
    apply List.filter_congr
    intro i _
    exact decide_eq_decide.mpr ne_comm
  rw [pairs,pairs,same,List.map_flatMap]
  apply (transpose _ _ (pair q p)).trans
  simp only [List.map_filterMap,reversed p q]
  exact .refl _

-- A nonempty occurrence mask can match at most one marker on
-- the opposite side. This holds even for failed observations.
private theorem unique_target {z : Nat} {a b : Nat × Nat}
    (left : pair p q x y = some a) (right : pair p q x z = some b) : y = z := by
  unfold pair at left right
  split at left <;> try contradiction
  split at right <;> try contradiction
  rename_i l r
  have active := Occurrence.present_transfer l.2.1 l.2.2
  exact Occurrence.forced (f:=id) active (l.2.2.symm.trans r.2.2)
    (by simp [ren,renAll_id])

private theorem one_match {ys : List Nat} (nd : ys.Nodup) (x : Nat) (p q : Ty) :
    (ys.filterMap (pair p q x)).length ≤ 1 := by
  induction ys with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    cases hit : pair p q x y with
    | none => exact ih tail
    | some found =>
      have empty : ys.filterMap (pair p q x) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro other mem
        obtain ⟨z,member,matchAt⟩ := List.mem_filterMap.mp mem
        exact fresh ((unique_target hit matchAt).symm ▸ member)
      simp [empty]

theorem demands_size {names : List Nat} (nd : names.Nodup) (p q : Ty) :
    (demands names p q).length ≤ (changed names p q).length := by
  have valid : (changed names p q).Nodup := by
    rw [changed_eq]
    exact List.Pairwise.filter _ nd
  rw [pairs]
  suffices ∀ xs : List Nat,
      (xs.flatMap fun x => (changed names p q).filterMap (pair p q x)).length ≤ xs.length from
    this _
  intro xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add ih (one_match valid x p q)

#print axioms demands_size
#print axioms demands_flip
#print axioms project_reverse
#print axioms edges_reverse
#print axioms mem_demands
#print axioms demanded
end No.Pattern.Action

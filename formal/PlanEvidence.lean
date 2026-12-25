import PlanAction
import Permutation

/- Free occurrences are aligned by their position in the two types.
   Keep every changed occurrence as evidence, including repeated names.
   A spanning schedule needs at most one edge per moving name. -/
namespace No.Pattern.Action
open Index

def observations (p q : Ty) : Edges := edges (Occurrence.names p) (Occurrence.names q)

def changed (names : List Nat) (es : Edges) : List Nat :=
  names.filter fun n => es.any fun t => t.1 == n || t.2 == n

-- Visit sources in lexical order first, so the root and rotation
-- order do not depend on how early a target-only name occurs.
private def claims (es : Edges) (names : List Nat) : Edges :=
  let (sources,sinks) := names.partition fun n => es.any fun t => t.1 == n
  sources.filterMap (fun n => es.find? fun t => t.1 == n) ++
    sinks.filterMap (fun n => es.find? fun t => t.2 == n)

def demands (es : Edges) (names : List Nat) : Edges := (claims es names).eraseDups

private theorem claims_size (es : Edges) (names : List Nat) : (claims es names).length ≤ names.length := by
  unfold claims
  rw [List.partition_eq_filter_filter]
  dsimp only
  rw [List.length_append]
  refine Nat.le_trans (Nat.add_le_add (List.length_filterMap_le ..) (List.length_filterMap_le ..)) ?_
  induction names with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    cases h : es.any (fun t => t.1 == n) <;> simp [h] <;> omega

private theorem short (es : Edges) : es.eraseDups.length ≤ es.length := by
  cases es with
  | nil => exact Nat.le_refl _
  | cons t ts =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (short _) (List.length_filter_le ..))
termination_by es.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem demands_size (es : Edges) (names : List Nat) :
    (demands es names).length ≤ names.length :=
  Nat.le_trans (short _) (claims_size ..)

theorem selected (es : Edges) (names : List Nat) : demands es names ⊆ es := by
  intro t mem
  rcases List.mem_append.mp (Permutation.mem_eraseDups.mp mem) with left | right
  · obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp left
    exact List.mem_of_find?_eq_some hit
  · obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp right
    exact List.mem_of_find?_eq_some hit

-- A terminal name preceding both sources cannot move the root.
example : demands [(1,0),(2,1)] [0,2,1] = [(2,1),(1,0)] := by decide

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

variable {a b zs : List Nat} {p q : Ty} {x y : Nat}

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

-- One complete substitution fixes every pair of aligned names,
-- including incoming edges of a noninvertible substitution.
private theorem mapped {es : Edges} (ok : ren (move es) id p = q) :
    observations p q ⊆ es := by
  subst q
  rw [observations,Occurrence.names_ren]
  generalize Occurrence.names p = ns
  induction ns with
  | nil => exact List.nil_subset _
  | cons i is ih =>
    by_cases same : i = move es i
    · simpa [edges,← same] using ih
    · simp only [edges,List.map_cons,List.zip_cons_cons,List.filter_cons]
      rw [if_pos (by simpa using same)]
      exact List.cons_subset.mpr ⟨moved same rfl,ih⟩

theorem demanded (valid : Action.Valid a b zs) (hp : normal p = p) (hq : normal q = q)
    (evidence : normal (instMany (abstractMotive (Tower.arguments a zs) p)
          ((Tower.arguments b zs).map Ix.var)) = q ∨
      normal (instMany (abstractMotive (Tower.arguments b zs) q)
          ((Tower.arguments a zs).map Ix.var)) = p) :
    observations p q ⊆ project (edges a b) zs := by
  rcases evidence with fw | bw
  · rw [substituted valid,normal_ren,hp] at fw
    exact mapped fw
  · rw [substituted valid.symm,normal_ren,hq] at bw
    intro t mem
    have rev := mapped bw
    rw [observations,edges_reverse,edges_reverse a b,project_reverse] at rev
    obtain ⟨u,hit,eq⟩ := List.mem_map.mp (rev (List.mem_map_of_mem (f:=Prod.swap) mem))
    have same : u = t := by simpa using congrArg Prod.swap eq
    exact same ▸ hit

#print axioms demands_size
#print axioms demanded
end No.Pattern.Action

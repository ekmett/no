import PlanAction

/- A directed path covers its first vertex even when it has no
   outgoing edge. The vertex list retains these isolated names. -/
namespace No.Pattern.Cover

def chain (xs : List Nat) : Action.Edges := xs.zip xs.tail

def graph (bs : List (List Nat)) := bs.flatMap chain

variable {us vs : List (List Nat)}

theorem graph_map (f : Nat → Nat) (us : List (List Nat)) :
    graph (us.map (List.map f)) = (graph us).map (Prod.map f f) := by
  have edge (xs : List Nat) : chain (xs.map f) = (chain xs).map (Prod.map f f) := by
    cases xs with
    | nil => rfl
    | cons i is => exact List.zip_map (l₁:=i::is) (l₂:=is)
  simp only [graph,List.flatMap_map,List.map_flatMap,edge]

theorem graph_perm (p : us.Perm vs) : (graph us).Perm (graph vs) :=
  p.flatMap_right chain

variable {x y : Nat} {xs ys : List Nat}

private theorem endpoints (hit : (x,y) ∈ graph us) :
    x ∈ us.flatten ∧ y ∈ us.flatten := by
  obtain ⟨path,mem,edge⟩ := List.mem_flatMap.mp hit
  have both := List.of_mem_zip edge
  exact ⟨List.mem_flatten.mpr ⟨path,mem,both.1⟩,
    List.mem_flatten.mpr ⟨path,mem,List.mem_of_mem_tail both.2⟩⟩

-- Any occurrence away from a path head has an incoming edge.
private theorem start (live : x ∈ vs.flatten)
    (free : ∀ i, (i,x) ∉ graph vs) : ∃ ys, x::ys ∈ vs := by
  obtain ⟨path,mem,hit⟩ := List.mem_flatten.mp live
  cases path with
  | nil => contradiction
  | cons a xs =>
    rcases List.mem_cons.mp hit with rfl|rest
    · exact ⟨xs,mem⟩
    have incoming : x ∈ (chain (a::xs)).map Prod.snd := by
      rw [chain,List.map_snd_zip (by simp)]
      exact rest
    obtain ⟨⟨i,j⟩,edge,eq⟩ := List.mem_map.mp incoming
    change j = x at eq
    subst j
    exact (free i (List.mem_flatMap.mpr ⟨_,mem,edge⟩)).elim

private theorem no_predecessor (nd : ((x::xs)::us).flatten.Nodup) (i : Nat) :
    (i,x) ∉ graph ((x::xs)::us) := by
  have fresh : x ∉ xs ++ us.flatten := (List.nodup_cons.mp nd).1
  intro hit
  apply fresh
  change (i,x) ∈ chain (x::xs) ++ graph us at hit
  rcases List.mem_append.mp hit with first|rest
  · exact List.mem_append_left _ (List.of_mem_zip first).2
  · exact List.mem_append_right _ (endpoints rest).2

private theorem successor (nd : ((x::xs)::us).flatten.Nodup) (y) :
    (x,y) ∈ graph ((x::xs)::us) ↔ xs.head? = some y := by
  have none : (x,y) ∉ graph (xs::us) :=
    fun edge => (List.nodup_cons.mp nd).1 (endpoints edge).1
  cases xs with
  | nil => exact iff_of_false none (by simp)
  | cons z xs =>
    change (x,y) ∈ (x,z)::graph ((z::xs)::us) ↔ some z = some y
    simp [none,eq_comm]

private theorem following (left : ((x::xs)::us).flatten.Nodup)
    (right : ((x::ys)::vs).flatten.Nodup)
    (same : (graph ((x::xs)::us)).Perm (graph ((x::ys)::vs))) (i) :
    xs.head? = some i ↔ ys.head? = some i :=
  (successor left _).symm.trans (same.mem_iff.trans (successor right _))

-- Strip the common first edge and repeat at its destination. A
-- singleton path stops in both covers because it has no successor.
private theorem same_path (left : ((x::xs)::us).flatten.Nodup)
    (right : ((x::ys)::vs).flatten.Nodup)
    (same : (graph ((x::xs)::us)).Perm (graph ((x::ys)::vs))) : xs = ys := by
  induction xs generalizing x ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact Option.noConfusion ((following left right same y).mpr rfl)
  | cons z xs ih =>
    have seen := (following left right same z).mp rfl
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases seen
      have tail : (graph ((z::xs)::us)).Perm (graph ((z::ys)::vs)) :=
        List.Perm.cons_inv same
      have l : ((z::xs)::us).flatten.Nodup := left.tail
      have r : ((z::ys)::vs).flatten.Nodup := right.tail
      exact congrArg (z :: ·) (ih l r tail)

-- Vertices are necessary in addition to edges: a singleton contributes
-- no edge. Forbidding empty paths rules out completely invisible blocks.
theorem unique (u : [] ∉ us) (v : [] ∉ vs) (nd : us.flatten.Nodup)
    (perm : us.flatten.Perm vs.flatten)
    (edges : (graph us).Perm (graph vs)) : us.Perm vs := by
  induction us generalizing vs with
  | nil =>
    cases vs with
    | nil => exact .nil
    | cons y ys =>
      have empty : (y::ys).flatten = [] := perm.symm.eq_nil
      simp at empty
      exact (v (List.mem_cons.mpr (.inl empty.1.symm))).elim
  | cons path us ih =>
    cases path with
    | nil => exact (u List.mem_cons_self).elim
    | cons x xs =>
      obtain ⟨ys,hit⟩ := start (x:=x) (perm.mem_iff.mp (by simp))
        (fun i present => no_predecessor nd i (edges.mem_iff.mpr present))
      have order := List.perm_cons_erase hit
      have vertices := perm.trans order.flatten
      have arcs := edges.trans (graph_perm order)
      obtain rfl := same_path nd (vertices.nodup nd) arcs
      have empty : [] ∉ vs.erase (x::xs) :=
        fun mem => v (order.mem_iff.mpr (List.mem_cons_of_mem _ mem))
      have later : us.flatten.Nodup := (List.nodup_append.mp nd).2.1
      refine (List.Perm.cons _ (ih (fun m => u (List.mem_cons_of_mem _ m)) empty later ?_ ?_)).trans order.symm
      · exact (List.perm_append_left_iff (x::xs)).mp vertices
      · exact (List.perm_append_left_iff (chain (x::xs))).mp arcs

#print axioms graph_map
#print axioms graph_perm
#print axioms unique
end No.Pattern.Cover

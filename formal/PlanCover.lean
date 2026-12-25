import PlanAction
import PlanSpan

/- A vertex can be the head of an open path only when nothing
   precedes it. On a cycle any cut gives the same directed edges.
   Thus the graph and the full vertex inventory recover the rows
   up to permutation and independent changes of cut. -/
namespace No.Pattern.Cover

abbrev Rows := List Span

private def trail (root : Nat) (closed : Bool) : List Nat → Action.Edges
  | [] => []
  | [x] => if closed then [(x,root)] else []
  | x::y::ys => (x,y) :: trail root closed (y::ys)

def chain (r : Span) : Action.Edges :=
  trail (r.names.headD 0) r.closed r.names

def graph (rs : Rows) := rs.flatMap chain

private theorem trail_map (f : Nat → Nat) (root : Nat) (c : Bool) (xs : List Nat) :
    trail (f root) c (xs.map f) = (trail root c xs).map (Prod.map f f) := by
  match xs with
  | [] => rfl
  | [x] => cases c <;> rfl
  | x::y::ys => exact congrArg ((f x,f y)::·) (trail_map f root c (y::ys))

variable {us vs : Rows} {r t : Span} {x y root : Nat} {xs ys : List Nat} {c d : Bool}

theorem graph_map (f : Nat → Nat) (us : Rows) :
    graph (us.map (Span.map f)) = (graph us).map (Prod.map f f) := by
  have edge (r : Span) : chain (Span.map f r) = (chain r).map (Prod.map f f) := by
    obtain ⟨c,_|⟨x,xs⟩⟩ := r
    · rfl
    exact trail_map f x c (x::xs)
  simp only [graph,List.flatMap_map,List.map_flatMap,edge]

theorem graph_perm (p : us.Perm vs) : (graph us).Perm (graph vs) :=
  p.flatMap_right chain

-- Moving the first vertex past the remaining cycle moves only its
-- outgoing edge, including on a singleton cycle.
private theorem finish (a b : Nat) (xs : List Nat) :
    trail b true (xs ++ [a]) = trail a true xs ++ [(a,b)] := by
  match xs with
  | [] => rfl
  | [x] => rfl
  | x::y::ys => exact congrArg ((x,y)::·) (finish a b (y::ys))

private theorem shift (x : Nat) (xs : List Nat) :
    (chain ⟨true,x::xs⟩).Perm (chain ⟨true,xs++[x]⟩) := by
  cases xs with
  | nil => exact .refl _
  | cons y ys =>
    change ((x,y)::trail x true (y::ys)).Perm (trail y true ((y::ys)++[x]))
    rw [finish]
    exact List.perm_append_comm (l₁:=[(x,y)])

private theorem swap (xs ys : List Nat) :
    (chain ⟨true,xs ++ ys⟩).Perm (chain ⟨true,ys ++ xs⟩) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    apply (shift x (xs ++ ys)).trans
    simpa [List.append_assoc] using ih (ys ++ [x])

theorem variant_graph (hit : t ∈ r.variants) : (chain r).Perm (chain t) := by
  obtain ⟨c,xs⟩ := r
  cases c with
  | false => simp [Span.variants] at hit; subst t; exact .refl _
  | true =>
    simp only [Span.variants,if_true,List.mem_cons,List.mem_map,List.mem_range] at hit
    rcases hit with rfl|⟨i,_,rfl⟩
    · exact .refl _
    have h := swap (xs.take (i+1)) (xs.drop (i+1))
    rw [List.take_append_drop] at h
    exact h

theorem aligned (len : us.length = vs.length)
    (rows : ∀ e ∈ us.zip vs, e.2 ∈ e.1.variants) :
    (graph us).Perm (graph vs) := by
  induction us generalizing vs with
  | nil => cases vs <;> simp_all
  | cons r us ih =>
    cases vs with
    | nil => contradiction
    | cons t vs =>
      obtain ⟨hit,more⟩ := List.forall_mem_cons.mp rows
      exact (variant_graph hit).append (ih (Nat.succ.inj len) more)

private theorem inside (hit : (x,y) ∈ trail root c xs) :
    x ∈ xs ∧ (y ∈ xs ∨ y = root) := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => cases c <;> simp [trail] at hit; grind
    | cons b bs =>
      rcases List.mem_cons.mp hit with eq|h
      · cases eq; simp
      obtain ⟨l,r⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ l,r.imp_left (List.mem_cons_of_mem _)⟩

private theorem endpoints (hit : (x,y) ∈ graph us) :
    x ∈ us.flatMap Span.names ∧ y ∈ us.flatMap Span.names := by
  obtain ⟨⟨c,_|⟨h,hs⟩⟩,mem,edge⟩ := List.mem_flatMap.mp hit
  · contradiction
  obtain ⟨a,b⟩ := inside (root:=h) (c:=c) (xs:=h::hs) edge
  exact ⟨List.mem_flatMap.mpr ⟨_,mem,a⟩,
    List.mem_flatMap.mpr ⟨_,mem,b.elim id (fun h => h.symm ▸ List.mem_cons_self)⟩⟩

private def nextVertex (root : Nat) (c : Bool) : List Nat → Option Nat
  | [] => if c then some root else none
  | x::_ => some x

private theorem outgoing (nd : (x::xs ++ us.flatMap Span.names).Nodup) (y : Nat) :
    (x,y) ∈ trail root c (x::xs) ++ graph us ↔ nextVertex root c xs = some y := by
  have fresh := (List.nodup_cons.mp nd).1
  have miss : (x,y) ∉ graph us := fun h => fresh (List.mem_append_right _ (endpoints h).1)
  cases xs with
  | nil => cases c <;> simp [trail,nextVertex,miss,eq_comm]
  | cons a as =>
    have rest : (x,y) ∉ trail root c (a::as) :=
      fun h => fresh (List.mem_append_left _ (inside h).1)
    simp [trail,nextVertex,miss,rest,eq_comm]

-- The next endpoint is deterministic. Its terminal value is either
-- absent or the same root, which cannot recur inside either row.
private theorem same_from (left : (x::xs ++ us.flatMap Span.names).Nodup)
    (right : (x::ys ++ vs.flatMap Span.names).Nodup)
    (fresh : root ∉ xs) (fresh' : root ∉ ys)
    (same : (trail root c (x::xs) ++ graph us).Perm (trail root d (x::ys) ++ graph vs)) :
    c = d ∧ xs = ys := by
  induction xs generalizing x ys with
  | nil =>
    have follow (y) := (outgoing left y).symm.trans (same.mem_iff.trans (outgoing right y))
    cases ys with
    | nil =>
      have h := follow root
      cases c <;> cases d <;> simp_all [nextVertex]
    | cons y ys =>
      have hit := (follow y).mpr rfl
      cases c <;> simp [nextVertex] at hit
      exact (fresh' (List.mem_cons.mpr (.inl hit))).elim
  | cons z xs ih =>
    have eq := (outgoing left z).symm.trans (same.mem_iff.trans (outgoing right z))
    have hit := eq.mp rfl
    cases ys with
    | nil =>
      cases d <;> simp [nextVertex] at hit
      exact (fresh (List.mem_cons.mpr (.inl hit))).elim
    | cons y ys =>
      simp only [nextVertex,Option.some.injEq] at hit
      subst y
      obtain ⟨closed,tail⟩ := ih left.tail right.tail
        (fun m => fresh (List.mem_cons_of_mem _ m)) (fun m => fresh' (List.mem_cons_of_mem _ m))
        (List.Perm.cons_inv same)
      exact ⟨closed,congrArg (z::·) tail⟩

private theorem same_start (nd : (us.flatMap Span.names).Nodup)
    (perm : (us.flatMap Span.names).Perm (vs.flatMap Span.names))
    (edges : (graph us).Perm (graph vs))
    (left : (⟨c,x::xs⟩ : Span) ∈ us) (right : (⟨d,x::ys⟩ : Span) ∈ vs) :
    c = d ∧ xs = ys := by
  have u := List.perm_cons_erase left
  have v := List.perm_cons_erase right
  have a := u.flatMap_right Span.names |>.nodup nd
  have b := v.flatMap_right Span.names |>.nodup (perm.nodup nd)
  exact same_from (root:=x) (xs:=xs) (ys:=ys)
    (us:=us.erase _) (vs:=vs.erase _) a b (fun h => (List.nodup_cons.mp a).1 (List.mem_append_left _ h))
      (fun h => (List.nodup_cons.mp b).1 (List.mem_append_left _ h)) ((graph_perm u).symm.trans (edges.trans (graph_perm v)))

private theorem targets (x root : Nat) (c : Bool) (xs : List Nat) :
    (trail root c (x::xs)).map Prod.snd = if c then xs ++ [root] else xs := by
  induction xs generalizing x with
  | nil => cases c <;> rfl
  | cons y ys ih =>
    change y :: (trail root c (y::ys)).map Prod.snd = _
    rw [ih]
    cases c <;> rfl

private theorem exclusive (nd : (us.flatMap Span.names).Nodup)
    (first : r ∈ us) (second : t ∈ us) (a : x ∈ r.names) (b : x ∈ t.names) :
    r = t := by
  have order := List.perm_cons_erase first
  rcases List.mem_cons.mp (order.mem_iff.mp second) with eq|rest
  · exact eq.symm
  have disjoint := (List.nodup_append.mp ((order.flatMap_right Span.names).nodup nd)).2.2
  exact (disjoint x a x (List.mem_flatMap.mpr ⟨_,rest,b⟩) rfl).elim

private theorem start (live : x ∈ vs.flatMap Span.names)
    (free : ∀ i, (i,x) ∉ graph vs) : ∃ ys, (⟨false,x::ys⟩ : Span) ∈ vs := by
  obtain ⟨⟨c,_|⟨a,as⟩⟩,hit,mem⟩ := List.mem_flatMap.mp live
  · contradiction
  have absent : x ∉ (trail a c (a::as)).map Prod.snd := by
    intro h
    obtain ⟨⟨i,j⟩,e,eq⟩ := List.mem_map.mp h
    change j = x at eq
    subst j
    exact free i (List.mem_flatMap.mpr ⟨_,hit,e⟩)
  rw [targets] at absent
  cases c <;> simp at absent
  · have eq := (List.mem_cons.mp mem).resolve_right absent
    subst x; exact ⟨_,hit⟩
  · exact ((List.mem_cons.mp mem).elim absent.2 absent.1).elim

private theorem open_row (nd : (us.flatMap Span.names).Nodup)
    (perm : (us.flatMap Span.names).Perm (vs.flatMap Span.names))
    (edges : (graph us).Perm (graph vs)) (hit : (⟨false,x::xs⟩ : Span) ∈ us) :
    (⟨false,x::xs⟩ : Span) ∈ vs := by
  have order := List.perm_cons_erase hit
  have vertices := (order.flatMap_right Span.names).nodup nd
  have free (i : Nat) : (i,x) ∉ graph vs := by
    intro e
    have both := ((graph_perm order).mem_iff.mp (edges.mem_iff.mpr e))
    apply (List.nodup_cons.mp vertices).1
    rcases List.mem_append.mp both with h|m
    · have dest := List.mem_map_of_mem (f:=Prod.snd) h
      change x ∈ (trail x false (x::xs)).map Prod.snd at dest
      rw [targets] at dest
      exact List.mem_append_left _ dest
    · exact List.mem_append_right _ (endpoints m).2
  obtain ⟨ys,right⟩ := start
    (perm.mem_iff.mp (List.mem_flatMap.mpr ⟨_,hit,List.mem_cons_self⟩)) free
  obtain ⟨_,rfl⟩ := same_start nd perm edges hit right
  exact right

private theorem hit (live : t.names ≠ []) (nd : (us.flatMap Span.names).Nodup)
    (perm : (us.flatMap Span.names).Perm (vs.flatMap Span.names))
    (edges : (graph us).Perm (graph vs)) (occurs : t ∈ vs) :
    ∃ r ∈ us, t ∈ r.variants := by
  obtain ⟨d,_|⟨x,xs⟩⟩ := t
  · contradiction
  obtain ⟨⟨c,ns⟩,old,mem⟩ := List.mem_flatMap.mp
    (perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨_,occurs,(show x ∈ x::xs from List.mem_cons_self)⟩))
  cases c with
  | false =>
    cases ns with
    | nil => contradiction
    | cons y ys =>
      have same := exclusive (perm.nodup nd) (open_row nd perm edges old) occurs mem List.mem_cons_self
      rw [← same]
      exact ⟨_,old,Span.self _⟩
  | true =>
    obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
    change ns = _ at eq
    subst ns
    have variant := Span.cut pre (x::post)
    have order := List.perm_cons_erase old
    have whole := (order.flatMap_right Span.names).trans
      ((Span.variant_perm variant).append_right ((us.erase _).flatMap Span.names))
    have arcs := (graph_perm order).trans
      ((variant_graph variant).append_right (graph (us.erase _)))
    obtain ⟨rfl,rfl⟩ := same_start (us:=⟨true,x::(post ++ pre)⟩::us.erase _)
      (whole.nodup nd) (whole.symm.trans perm) (arcs.symm.trans edges) List.mem_cons_self occurs
    exact ⟨_,old,variant⟩

theorem unique (u : ∀ r ∈ us, r.names ≠ []) (v : ∀ r ∈ vs, r.names ≠ [])
    (nd : (us.flatMap Span.names).Nodup)
    (perm : (us.flatMap Span.names).Perm (vs.flatMap Span.names))
    (edges : (graph us).Perm (graph vs)) :
    ∃ ws, us.Perm ws ∧ ws.length = vs.length ∧ ∀ e ∈ ws.zip vs, e.2 ∈ e.1.variants := by
  induction vs generalizing us with
  | nil =>
    cases us with
    | nil => exact ⟨[],.nil,rfl,by simp⟩
    | cons r us =>
      have empty : (r::us).flatMap Span.names = [] := perm.eq_nil
      rw [List.flatMap_cons,List.append_eq_nil_iff] at empty
      exact (u r List.mem_cons_self empty.1).elim
  | cons t vs ih =>
    obtain ⟨r,mem,variant⟩ := hit (v t List.mem_cons_self) nd perm edges List.mem_cons_self
    have order := List.perm_cons_erase mem
    have first := order.flatMap_right Span.names
    have tail := (List.nodup_append.mp (first.nodup nd)).2.1
    have later := (List.perm_append_left_iff t.names).mp
      (((Span.variant_perm variant).symm.append_right _).trans (first.symm.trans perm))
    have arcs := (List.perm_append_left_iff (chain t)).mp
      (((variant_graph variant).symm.append_right _).trans ((graph_perm order).symm.trans edges))
    obtain ⟨ws,moved,size,all⟩ := ih (us:=us.erase r)
      (fun s h => u s (List.mem_of_mem_erase h)) (fun s h => v s (List.mem_cons_of_mem _ h))
      tail later arcs
    exact ⟨r::ws,order.trans (.cons _ moved),congrArg Nat.succ size,
      List.forall_mem_cons.mpr ⟨variant,all⟩⟩

#print axioms graph_map
#print axioms graph_perm
#print axioms aligned
#print axioms unique
end No.Pattern.Cover

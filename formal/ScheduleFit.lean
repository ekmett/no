import ScheduleGroup

/- The first matching clause supplies exactly the observed lexical
   levels. A returned constructor extends those bindings without
   changing earlier assignments or guessing any future ones. -/
namespace No.Coverage.Schedule.Fold

def extend (s u : Sub) : Sub := fun i =>
  match s i with
  | .var _ => u i
  | known => known

def select (xs : Row) (rs : List Clause) :=
  rs.findSome? fun r => (fit xs r.inputs).map (r,·)

-- Execution.apply establishes the match itself. This records that
-- no earlier clause admits any substitution for the same row.
def First (xs : Row) (rs : List Clause) (r : Clause) :=
  ∃ pre post, rs = pre ++ r :: post ∧ ∀ a ∈ pre, ∀ u : Sub, request u a.inputs ≠ xs

def Tracks (s t : Sub) (ks : List Nat) :=
  Filled s ks ∧ Agree s t ks ∧ ∀ i, i ∉ ks → t i = .var i

-- On an actual instance every occurrence of a repeated variable gives
-- the same binding, irrespective of which occurrence was seen first.
private theorem bound_pairs (s : Sub) (p : P) :
    bindings p (act s p) = (vars p).map (fun i => (i,s i)) := by
  induction p <;> simp_all [bindings,act,vars]

private theorem row_pairs (s : Sub) (xs : Row) :
    ((xs.zip (request s xs)).flatMap fun (p,t) => bindings p t) =
      (learn xs).map (fun i => (i,s i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [request,learn,bound_pairs] at ih ⊢; exact ih

private def extent (ks : List Nat) (s : Sub) (start := 0) :=
  (ks.map (fun i => (i,s i))).foldl (fun n b => max n (b.1+1)) start

private theorem extent_le (ks : List Nat) (s : Sub) (n start : Nat) :
    extent ks s start ≤ n ↔ start ≤ n ∧ ∀ i ∈ ks, i < n := by
  induction ks generalizing start with
  | nil => simp [extent]
  | cons i ks ih =>
    change extent ks s (max start (i+1)) ≤ n ↔ _
    rw [ih,List.forall_mem_cons,Nat.max_le,Nat.succ_le_iff, and_assoc]

private theorem candidates (ks : List Nat) (s : Sub) (i : Nat) :
    (ks.map fun j => (j,s j)).lookup i = if i ∈ ks then some (s i) else none := by
  induction ks with
  | nil => simp
  | cons j ks ih =>
    by_cases same : i = j
    · simp [same]
    · simp [List.lookup_cons,same,ih,beq_eq_false_iff_ne.mpr same]

private def proposal (ks : List Nat) (s : Sub) : List P :=
  (List.range (extent ks s)).map fun i =>
    ((ks.map fun j => (j,s j)).lookup i).getD (.var i)

private theorem assigned (ks : List Nat) (s : Sub) (i : Nat) :
    assignment (proposal ks s) i = if i ∈ ks then s i else .var i := by
  unfold assignment proposal
  rw [List.getElem?_map]
  by_cases seen : i ∈ ks
  · have hi := ((extent_le ks s (extent ks s) 0).mp (Nat.le_refl _)).2 i seen
    simp [List.getElem?_range hi,candidates,seen]
  · by_cases inside : i < extent ks s
    · simp [List.getElem?_range inside,candidates,seen]
    · simp [List.getElem?_eq_none (show (List.range (extent ks s)).length ≤ i by simpa using inside),seen]

theorem fit_exact (s : Sub) (xs : Row) (bound : ∀ i ∈ learn xs, i < 4096) :
    ∃ args, fit (request s xs) xs = some args ∧ Agree s (assignment args) (learn xs) ∧
      ∀ i, i ∉ learn xs → assignment args i = .var i := by
  have ok : Agree s (assignment (proposal (learn xs) s)) (learn xs) :=
    fun i seen => by rw [assigned,if_pos seen]
  refine ⟨proposal (learn xs) s,?_,ok,fun i unseen => by rw [assigned,if_neg unseen]⟩
  have limit := (extent_le (learn xs) s 4096 0).mpr ⟨by decide,bound⟩
  have same := request_eq ok
  simp only [fit,row_pairs]
  simp [guard,Option.bind_eq_some_iff]
  exact ⟨limit,same,rfl⟩

-- The checked level bound precludes skipping an earlier semantic match
-- just because its substitution array exceeded the executable limit.
private theorem selection {xs rs r args}
    (bound : ∀ r ∈ rs, ∀ i ∈ learn r.inputs, i < 4096)
    (hit : select xs rs = some (r,args)) :
    First xs rs r ∧ r ∈ rs ∧ fit xs r.inputs = some args := by
  obtain ⟨pre,_,post,eq,here,prior⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨_,found,ident⟩ := Option.map_eq_some_iff.mp here
  cases ident
  refine ⟨⟨pre,post,eq,?_⟩,by simp [eq],found⟩
  intro a mem s same
  obtain ⟨_,existsMatch,_⟩ := fit_exact s _ (bound a (by simp [eq,mem]))
  have miss := prior a mem
  rw [same] at existsMatch
  simp [existsMatch] at miss

theorem selected_first {xs rs r args}
    (bound : ∀ r ∈ rs, ∀ i ∈ learn r.inputs, i < 4096)
    (hit : select xs rs = some (r,args)) :
    First xs rs r ∧ r ∈ rs ∧ request (assignment args) r.inputs = xs := by
  obtain ⟨first,mem,found⟩ := selection bound hit
  exact ⟨first,mem,fit_ok found⟩

theorem first_match {xs rs} (closed : ∀ x ∈ xs, Closed x)
    (bound : ∀ r ∈ rs, ∀ i ∈ learn r.inputs, i < 4096)
    (cover : ∃ r ∈ rs, ∃ s, request s r.inputs = xs) :
    ∃ r args, select xs rs = some (r,args) ∧ First xs rs r ∧ r ∈ rs ∧
      request (assignment args) r.inputs = xs ∧
      Tracks (assignment args) (assignment args) (learn r.inputs) := by
  cases hit : select xs rs with
  | none =>
    obtain ⟨r,mem,s,rfl⟩ := cover
    have miss := List.findSome?_eq_none_iff.mp hit r mem
    obtain ⟨_,found,_⟩ := fit_exact s _ (bound r mem)
    simp [found] at miss
  | some pair =>
    obtain ⟨r,args⟩ := pair
    obtain ⟨first,member,found⟩ := selection bound hit
    have matched : request (assignment args) r.inputs = xs := fit_ok found
    have ground : Filled (assignment args) (learn r.inputs) :=
      Schedule.filled (by rw [matched]; exact closed)
    obtain ⟨_,ok,_,rest⟩ := fit_exact (assignment args) _ (bound r member)
    rw [matched,found] at ok
    cases ok
    exact ⟨_,_,rfl,first,member,matched,ground,fun _ _ => rfl,rest⟩

theorem Tracks.advance {s t ks u y v} (track : Tracks s t ks) (old : Agree s u ks)
    (returned : act u y = v) (closed : Closed v) (bound : ∀ i ∈ vars y, i < 4096) :
    ∃ args, fit [v] [y] = some args ∧ act (extend t (assignment args)) y = v ∧
      Tracks u (extend t (assignment args)) (observed ks y) := by
  subst v
  obtain ⟨args,hit,read,fresh⟩ := fit_exact u [y] (by simpa [learn] using bound)
  simp only [learn,List.flatMap_cons,List.flatMap_nil,List.append_nil] at read fresh
  have fixed : Agree u (extend t (assignment args)) ks := by
    intro i mem
    have ground := track.1 i mem
    rw [extend,track.2.1 i mem,old i mem]
    cases eq : s i <;> first | rfl | simp [Closed,vars,eq] at ground
  have matched : Agree u (extend t (assignment args)) (vars y) := by
    intro i mem
    by_cases prior : i ∈ ks
    · exact fixed i prior
    · rw [extend,track.2.2 i prior]
      exact read i mem
  refine ⟨args,hit,agree matched,?_,List.forall_mem_append.mpr ⟨fixed,matched⟩,?_⟩
  · refine List.forall_mem_append.mpr ⟨?_,Schedule.closed.mp closed⟩
    intro i mem
    rw [old i mem]
    exact track.1 i mem
  · intro i absent
    simp [observed] at absent
    rw [extend,track.2.2 i absent.1]
    exact fresh i absent.2

#print axioms fit_exact
#print axioms selected_first
#print axioms first_match
#print axioms Tracks.advance
end No.Coverage.Schedule.Fold

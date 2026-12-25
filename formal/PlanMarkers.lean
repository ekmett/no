import PlanTelescope

/- A marker is a unary application to a bare lexical index. A source
   reference names the marker family and a slot of the erased telescope.
   Several references may name the same slot, including the same family. -/
namespace No.Pattern.Markers
open Index

-- References are in premise order. The declaration check bounds the
-- slots, so no reference is omitted when reconstructing a valid head.
def project (refs : List (Nat × Nat)) (xs : List α) :=
  refs.filterMap fun r => xs[r.2]?.map (r.1, ·)

theorem project_map (f : α → β) (refs xs) :
    project refs (xs.map f) = (project refs xs).map (Prod.map id f) := by
  induction refs with
  | nil => rfl
  | cons r refs ih =>
    unfold project at *
    simp only [List.filterMap_cons,ih]
    rw [List.getElem?_map]
    cases xs[r.2]? <;> rfl

-- A multiset of attached marker families. Order is irrelevant within
-- this comparison, multiplicity and the original lexical index are not.
def profile (rs : List (Nat × Nat)) (i : Nat) :=
  ((rs.filter (·.2 == i)).map Prod.fst).mergeSort

theorem projected {refs xs} {r : Nat × Nat} (hit : r ∈ project refs xs) :
    r.1 ∈ refs.map Prod.fst ∧ r.2 ∈ xs := by
  obtain ⟨p,mem,atSlot⟩ := List.mem_filterMap.mp hit
  obtain ⟨i,read,rfl⟩ := Option.map_eq_some_iff.mp atSlot
  exact ⟨List.mem_map.mpr ⟨p,mem,rfl⟩,List.mem_of_getElem? read⟩

theorem length {refs : List (Nat × Nat)} {xs : List α}
    (valid : ∀ r ∈ refs, r.2 < xs.length) : (project refs xs).length = refs.length := by
  induction refs with
  | nil => rfl
  | cons r refs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    simpa [project,List.getElem?_eq_getElem head] using ih tail

private theorem exact_support {xs ys : List Nat} (nd : xs.Nodup) (size : xs.length = ys.length)
    (covered : xs ⊆ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons i xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have perm := List.perm_cons_erase (covered List.mem_cons_self)
    have len : xs.length = (ys.erase i).length := Nat.succ.inj (size.trans perm.length_eq)
    refine (List.Perm.cons i (ih rest len ?_)).trans perm.symm
    intro j mem
    exact (List.mem_erase_of_ne (show j ≠ i by rintro rfl; contradiction)).mpr
      (covered (List.mem_cons_of_mem _ mem))

theorem coordinates {refs : List (Nat × Nat)} {xs : List Nat} {i}
    (covered : ∀ j < xs.length, j ∈ refs.map Prod.snd) :
    i ∈ (project refs xs).map Prod.snd ↔ i ∈ xs := by
  constructor
  · intro hit
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
    exact (projected mem).2
  intro mem
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨⟨key,slot⟩,hit,rfl⟩ := List.mem_map.mp
    (covered j (List.getElem?_eq_some_iff.mp read).choose)
  have left : (key,i) ∈ project refs xs :=
    List.mem_filterMap.mpr ⟨(key,slot),hit,Option.map_eq_some_iff.mpr ⟨_,read,rfl⟩⟩
  exact List.mem_map.mpr ⟨_,left,rfl⟩

-- If every formal is observed then any realization of the same
-- markers necessarily permutes the original lexical positions.
theorem support {refs : List (Nat × Nat)} {xs ys : List Nat}
    (covered : ∀ j < xs.length, j ∈ refs.map Prod.snd)
    (nd : xs.Nodup) (size : xs.length = ys.length)
    (same : (project refs xs).Perm (project refs ys)) : xs.Perm ys := by
  apply exact_support nd size
  intro i mem
  obtain ⟨r,left,rfl⟩ := List.mem_map.mp ((coordinates covered).mpr mem)
  exact (projected (same.mem_iff.mp left)).2

def render (r : Nat × Nat) := Ty.pred r.1 (.var r.2)

def get (keys : List Nat) : Ty → Option (Nat × Nat)
  | .family k (.nat (.var i) .nil) => if k ∈ keys then some (k,i) else none
  | _ => none

theorem get_iff {keys r t} :
    get keys t = some r ↔ r.1 ∈ keys ∧ t = render r := by
  constructor
  · intro found
    unfold get at found
    split at found
    · split at found
      · cases found; exact ⟨by assumption,rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨mem,rfl⟩
    simp [render,get,mem]

def split (keys : List Nat) : List Ty → List (Nat × Nat) × List Ty
  | [] => ([],[])
  | t::ts =>
    let (xs,rest) := split keys ts
    match get keys t with
    | some i => (i::xs,rest)
    | none => (xs,t::rest)

private theorem classified (keys : List Nat) (supply : List Ty) :
    supply.Perm (((split keys supply).1.map render) ++ (split keys supply).2) ∧
    supply.filterMap (get keys) = (split keys supply).1 := by
  induction supply with
  | nil => exact ⟨.refl _,rfl⟩
  | cons t ts ih =>
    cases h : get keys t with
    | some i =>
      simp only [split,h,List.map_cons,List.cons_append,List.filterMap_cons,ih.2]
      exact ⟨(get_iff.mp h).2 ▸ ih.1.cons _,trivial⟩
    | none =>
      simp only [split,h,List.filterMap_cons,ih.2]
      exact ⟨(ih.1.cons _).trans List.perm_middle.symm,trivial⟩

theorem characterize (keys : List Nat) (supply : List Ty) :
    supply.Perm (((split keys supply).1.map render) ++ (split keys supply).2) :=
  (classified keys supply).1

private theorem direct {keys : List Nat} {rs : List (Nat × Nat)}
    (valid : ∀ r ∈ rs, r.1 ∈ keys) :
    (rs.map render).filterMap (get keys) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    simp [get_iff.mpr (show r.1 ∈ keys ∧ render r = render r from ⟨head,rfl⟩),ih tail]

theorem render_perm {xs ys : List (Nat × Nat)} :
    (xs.map render).Perm (ys.map render) ↔ xs.Perm ys := by
  let keys := (xs ++ ys).map Prod.fst
  have left := direct (keys:=keys) (rs:=xs) fun r hit =>
    List.mem_map.mpr ⟨r,List.mem_append_left _ hit,rfl⟩
  have right := direct (keys:=keys) (rs:=ys) fun r hit =>
    List.mem_map.mpr ⟨r,List.mem_append_right _ hit,rfl⟩
  exact ⟨fun h => by simpa only [left,right] using h.filterMap (get keys),fun h => h.map render⟩

-- At full marker arity no marker can hide in the residual supply.
-- This implication uses length alone, without a distinctness premise.
theorem orders {keys : List Nat} {supply other : List Ty} {rs : List (Nat × Nat)}
    (valid : ∀ r ∈ rs, r.1 ∈ keys)
    (bound : rs.length = (split keys supply).1.length) :
    supply.Perm (rs.map render ++ other) ↔
      (split keys supply).1.Perm rs ∧ (split keys supply).2.Perm other := by
  obtain ⟨shape,reads⟩ := classified keys supply
  constructor
  · intro perm
    have selected := perm.filterMap (get keys)
    rw [reads,List.filterMap_append,direct valid] at selected
    have none : other.filterMap (get keys) = [] := by
      have len := selected.length_eq
      rw [List.length_append] at len
      apply List.length_eq_zero_iff.mp
      omega
    rw [none,List.append_nil] at selected
    refine ⟨selected,?_⟩
    have aligned := shape.trans ((selected.map render).append_right _)
    exact (List.perm_append_left_iff _).mp (aligned.symm.trans perm)
  · rintro ⟨selected,rest⟩
    exact shape.trans ((selected.map _).append rest)

#guard split [7,2] [Ty.pred 7 (.var 9),Ty.pred 2 (.var 9),Ty.pred 7 (.var 9),
    Ty.pred 7 (.lit 9)] = ([(7,9),(2,9),(7,9)],[Ty.pred 7 (.lit 9)])

#print axioms get_iff
#print axioms characterize
#print axioms support
#print axioms orders
end No.Pattern.Markers

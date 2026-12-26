import Std

/- Read publication markers only in the argument suffix of a scalar
   query. A parenthesized argument occupies exactly one displayed slot.
   The ordinary arithmetic reader still validates every expression. -/
namespace No.QueryMarks

-- Enter with the outer parenthesis already consumed. Parentheses
-- cannot cross a declaration boundary or contain another marker.
private def close (depth : Nat) : List String → Option (List String)
  | [] => none
  | x::xs =>
    if x = "public" ∨ x = ";" then none
    else if x = "(" then close (depth+1) xs
    else if x ≠ ")" then close depth xs
    else if depth = 0 then some xs else close (depth-1) xs

private def argument : List String → Option (List String)
  | [] => none
  | x::xs =>
    if x ∈ ["public",";",")","{","}"] then none
    else if x = "(" then close 0 xs else some xs

private def positions : Nat → Nat → List String → Option (List Nat)
  | 0, _, xs => if xs = [";"] then some [] else none
  | n+1, i, xs => do
    let marked := xs.head? == some "public"
    let tail ← argument (if marked then xs.tail else xs)
    let ids ← positions n (i+1) tail
    return if marked then i::ids else ids

def read (arity : Nat) (fields : List String) : Option (List String × List Nat) := do
  let ids ← positions arity 0 fields
  return (fields.filter (· != "public"),ids)

-- Existing unmarked queries allow a caller-chosen subset. A marked
-- query requires each designated argument exactly once, in any order.
def required (marks : List Nat) (claims : List (Nat × Int)) : Bool :=
  marks.isEmpty || decide ((claims.map Prod.fst).Perm marks)

theorem required_iff {marks : List Nat} {claims : List (Nat × Int)} :
    required marks claims = true ↔ marks = [] ∨ (claims.map Prod.fst).Perm marks := by
  simp [required]

variable {n i : Nat} {xs ys : List String} {ids : List Nat}

private theorem count_close (h : close n xs = some ys) :
    xs.count "public" = ys.count "public" := by
  induction xs generalizing n with
  | nil => simp [close] at h
  | cons x xs ih =>
    by_cases pub : x = "public"
    · simp [close,pub] at h
    rw [List.count_cons_of_ne pub]
    rw [close] at h
    repeat' first | exact ih h | cases h; rfl | contradiction | split at h

private theorem count_arg (h : argument xs = some ys) :
    xs.count "public" = ys.count "public" := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    by_cases pub : x = "public"
    · simp [pub,argument] at h
    rw [List.count_cons_of_ne pub]
    rw [argument] at h
    repeat' first | exact count_close h | cases h; rfl | contradiction | split at h

private theorem ordered (got : positions n i xs = some ids) :
    ids.Pairwise (· < ·) ∧ ∀ j ∈ ids, i ≤ j ∧ j < i + n := by
  induction n generalizing i xs ids with
  | zero =>
    simp [positions] at got
    simp [got.2]
  | succ n ih =>
    rw [positions] at got
    obtain ⟨tail,_,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨js,step,ok⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨seq,inside⟩ := ih step
    have bounds : ∀ j ∈ js, i ≤ j ∧ j < i + (n+1) := by
      intro j mem
      have := inside j mem
      omega
    split at ok <;> cases ok
    · exact ⟨List.pairwise_cons.mpr ⟨fun j h => (inside j h).1,seq⟩,
        List.forall_mem_cons.mpr ⟨by omega,bounds⟩⟩
    · exact ⟨seq,bounds⟩

theorem read_ok (got : read n xs = some (ys,ids)) :
    ys = xs.filter (· != "public") ∧ ids.Pairwise (· < ·) ∧ ∀ j ∈ ids, j < n := by
  obtain ⟨js,h,eq⟩ := Option.bind_eq_some_iff.mp got
  cases eq
  obtain ⟨seq,inside⟩ := ordered h
  exact ⟨rfl,seq,fun j mem => by simpa using (inside j mem).2⟩

private theorem counted (got : positions n i xs = some ids) :
    ids.length = xs.count "public" := by
  induction n generalizing i xs ids with
  | zero =>
    simp [positions] at got
    simp [got.1,got.2]
  | succ n ih =>
    rw [positions] at got
    obtain ⟨tail,accepted,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨js,step,ok⟩ := Option.bind_eq_some_iff.mp rest
    have size := ih step
    rw [← count_arg accepted] at size
    split at ok <;> cases ok
    · rename_i mark
      cases xs <;> simp at mark
      simp [size,mark]
    · rename_i skip
      simpa [skip] using size

theorem count (got : read n xs = some (ys,ids)) : ids.length = xs.count "public" := by
  obtain ⟨js,h,eq⟩ := Option.bind_eq_some_iff.mp got
  cases eq
  exact counted h

#guard required [0,2] [(2,12),(0,-1)] && !required [0,2] [(0,1)] &&
  !required [0,2] [(2,1),(2,1)] && !required [0] [(0,1),(1,2)]

#print axioms required_iff
#print axioms read_ok
#print axioms count
end No.QueryMarks

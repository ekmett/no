namespace No.Pattern

-- Each digit selects a position in the remaining list. Selecting the
-- first still available occurrence of a type keeps repeats in order.
namespace Exchange

def align [BEq α] (xs : List α) : List α → Option (List Nat)
  | [] => if xs.isEmpty then some [] else none
  | y::ys => do
    let i ← xs.idxOf? y
    return i :: (← align (xs.eraseIdx i) ys)

def move : List Nat → List α → List α
  | [], xs => xs
  | i::is, xs =>
    match xs[i]? with
    | some x => x :: move is (xs.eraseIdx i)
    | none => xs

def undo : List Nat → List α → List α
  | [], xs => xs
  | _::_, [] => []
  | i::is, x::xs =>
    if i ≤ xs.length then (undo is xs).insertIdx i x else x::xs

private theorem restore {xs : List α} {i x} (hit : xs[i]? = some x) :
    (xs.eraseIdx i).insertIdx i x = xs := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons a as ih =>
    cases i with
    | zero => simp at hit; simp [hit]
    | succ i =>
      change as[i]? = some x at hit
      simp [ih hit]

theorem perm (ns : List Nat) (xs : List α) : xs.Perm (move ns xs) := by
  induction ns generalizing xs with
  | nil => simp [move]
  | cons i is ih =>
    rw [move]
    split
    next x hit =>
      have inside := (List.getElem?_eq_some_iff.mp hit).choose
      have bound : i ≤ (xs.eraseIdx i).length := by
        rw [List.length_eraseIdx_of_lt inside]; omega
      have first := List.perm_insertIdx x (xs.eraseIdx i) bound
      rw [restore hit] at first
      exact first.trans (.cons x (ih _))
    · exact .refl _

@[simp] theorem undo_move (ns : List Nat) (xs : List α) : undo ns (move ns xs) = xs := by
  induction ns generalizing xs with
  | nil => rfl
  | cons i is ih =>
    rw [move]
    split
    next x hit =>
      have inside := (List.getElem?_eq_some_iff.mp hit).choose
      rw [undo,← (perm is _).length_eq,List.length_eraseIdx_of_lt inside,
        if_pos (by omega),ih,restore hit]
    next hit =>
      have := List.getElem?_eq_none_iff.mp hit
      cases xs with
      | nil => rfl
      | cons x xs =>
        rw [undo,if_neg (by simp at this; omega)]

@[simp] theorem move_undo (ns : List Nat) (xs : List α) : move ns (undo ns xs) = xs := by
  induction ns generalizing xs with
  | nil => rfl
  | cons i is ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have len := (perm is (undo is xs)).length_eq
      rw [ih] at len
      rw [undo]
      split
      next ok =>
        rw [move,List.getElem?_insertIdx_self,len,if_pos ok,List.eraseIdx_insertIdx_self,ih]
      next bad =>
        have large : (x::xs).length ≤ i := by simp; omega
        rw [move,List.getElem?_eq_none_iff.mpr large]

theorem move_map (ns : List Nat) (xs : List α) (f : α → β) :
    move ns (xs.map f) = (move ns xs).map f := by
  induction ns generalizing xs with
  | nil => rfl
  | cons i is ih =>
    have drop : (xs.map f).eraseIdx i = (xs.eraseIdx i).map f := by
      simp [List.eraseIdx_eq_take_drop_succ]
    rw [move,move,List.getElem?_map,drop,ih]
    cases xs[i]? <;> rfl

private theorem first [BEq α] [LawfulBEq α] {xs : List α} {i x}
    (hit : xs.idxOf? x = some i) : xs[i]? = some x := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons a as ih =>
    rw [List.idxOf?_cons] at hit
    split at hit
    next he => simp at he hit; subst i; simp [he]
    · obtain ⟨j,got,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih got

theorem aligned [BEq α] [LawfulBEq α] {xs ys : List α} {ns}
    (ok : align xs ys = some ns) : move ns xs = ys := by
  induction ys generalizing xs ns with
  | nil => cases xs <;> simp_all [align,move]
  | cons y ys ih =>
    simp [align,Option.bind_eq_some_iff] at ok
    obtain ⟨i,hit,order,next,rfl⟩ := ok
    rw [move,first hit]
    exact congrArg (List.cons y) (ih next)

theorem align_iff [BEq α] [LawfulBEq α] {xs ys : List α} :
    (align xs ys).isSome ↔ xs.Perm ys := by
  constructor
  · intro ok
    obtain ⟨ns,found⟩ := Option.isSome_iff_exists.mp ok
    exact aligned found ▸ perm ns xs
  · intro p
    induction ys generalizing xs with
    | nil => cases xs <;> simp_all [align]
    | cons y ys ih =>
      have inside : y ∈ xs := p.mem_iff.mpr (by simp)
      have found : (xs.idxOf? y).isSome := by simp [Option.isSome_iff_ne_none,inside]
      obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp found
      have prev := (List.perm_cons_erase inside).symm.trans p
      rw [List.erase_eq_eraseIdx,hit] at prev
      obtain ⟨ns,next⟩ := Option.isSome_iff_exists.mp (ih prev.cons_inv)
      simp [align,hit,next]

#print axioms perm
#print axioms undo_move
#print axioms move_undo
#print axioms move_map
#print axioms aligned
#print axioms align_iff
end Exchange
end No.Pattern

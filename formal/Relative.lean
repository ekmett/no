import ChoiceTape

/- An additive sibling can reorder a selected list of addresses even if
   it is only part of the surrounding linear context. Each digit chooses
   one remaining position with the required label. Move the old head to
   that position and remove the chosen address. The tail therefore has
   the same labels regardless of which address was selected. -/
namespace No.Relative
open Permutation
open ChoiceTape (Within)

variable {α : Type} {supply labels : List α} {js ys cs : List Nat}

private def pop : Nat → List Nat → List Nat
  | 0, _::js => js
  | i+1, x::js => js.set i x
  | _, [] => []

private theorem exchange {a : α} {x i y : Nat}
    (h : Matches supply labels js) (head : supply[x]? = some a)
    (same : labels[i]? = some a) (read : js[i]? = some y) :
    Matches supply labels (js.set i x) ∧ (x::js).Perm (y::js.set i x) := by
  induction h generalizing i with
  | nil => contradiction
  | cons found rest ih =>
    cases i with
    | zero =>
      cases same
      cases read
      exact ⟨.cons head rest,.swap ..⟩
    | succ i =>
      obtain ⟨tail,order⟩ := ih (i:=i) same read
      exact ⟨.cons found tail,(List.Perm.swap ..).trans ((order.cons _).trans (.swap ..))⟩

private theorem step {a : α} {i y : Nat}
    (h : Matches supply (a::labels) js)
    (same : (a::labels)[i]? = some a) (read : js[i]? = some y) :
    Matches supply labels (pop i js) ∧ js.Perm (y :: pop i js) := by
  cases h with
  | cons head tail =>
    cases i with
    | zero => cases read; exact ⟨tail,.refl _⟩
    | succ i => exact exchange (i:=i) tail head same read

variable [DecidableEq α]

def bases : List α → List Nat
  | [] => []
  | a::xs => (positions (a::xs) a).length :: bases xs

def select : List α → List Nat → List Nat → List Nat
  | a::xs,js,c::cs =>
    let i := (positions (a::xs) a)[c]?.getD 0
    js[i]?.getD 0 :: select xs (pop i js) cs
  | _,_,_ => []

def rank : List α → List Nat → List Nat → Option (List Nat)
  | [],[],[] => some []
  | a::xs,js,y::ys => do
    let i ← js.idxOf? y
    let c ← (positions (a::xs) a).idxOf? i
    return c :: (← rank xs (pop i js) ys)
  | _,_,_ => none

-- Distinctness is about the addresses, not their possibly repeated
-- labels. It makes each chosen position recoverable from the sibling.
theorem run (h : Matches supply labels js) (nd : js.Nodup)
    (pick : Within (bases labels) cs) :
    Matches supply labels (select labels js cs) ∧ js.Perm (select labels js cs) ∧
      rank labels js (select labels js cs) = some cs := by
  induction labels generalizing js cs with
  | nil => cases h; cases pick; exact ⟨.nil,.refl _,rfl⟩
  | cons a xs ih =>
    rw [bases] at pick
    cases pick with
    | @cons c _ _ cs inside more =>
      have slot := List.getElem?_eq_getElem inside
      have same := mem_positions.mp (List.mem_of_getElem? slot)
      have valid := positions_subset (List.mem_of_getElem? slot)
      rw [← h.length_eq] at valid
      have read := List.getElem?_eq_getElem valid
      obtain ⟨rest,order⟩ := step h same read
      obtain ⟨tail,perm,back⟩ := ih rest (List.nodup_cons.mp (order.nodup nd)).2 more
      have head := h.hit same
      rw [read,Option.getD_some] at head
      simp only [select,slot,read,Option.getD_some]
      refine ⟨.cons head tail,order.trans (perm.cons _),?_⟩
      simp [rank,ChoiceTape.rank nd read,ChoiceTape.rank (positions_nodup _ _) slot,back]

-- Every well-typed order of exactly these addresses is representable.
-- Equal counts of each type alone would permit a different capture set.
theorem complete (h : Matches supply labels js) (k : Matches supply labels ys)
    (nd : js.Nodup) (perm : js.Perm ys) :
    ∃ cs, Within (bases labels) cs ∧ select labels js cs = ys := by
  induction k generalizing js with
  | nil => cases h; exact ⟨[],.nil,rfl⟩
  | @cons y a xs ys head tail ih =>
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp (perm.mem_iff.mpr List.mem_cons_self)
    have same : (a::xs)[i]? = some a := by
      have eq := congrArg (fun l => l[i]?) (matches_iff.mp h)
      simp only [List.getElem?_map,read,Option.map_some,head] at eq
      simpa using eq.symm
    obtain ⟨c,slot⟩ := List.mem_iff_getElem?.mp (mem_positions.mpr same)
    obtain ⟨rest,order⟩ := step h same read
    obtain ⟨cs,pick,back⟩ :=
      ih rest (List.nodup_cons.mp (order.nodup nd)).2 (order.symm.trans perm).cons_inv
    refine ⟨c::cs,.cons (List.getElem?_eq_some_iff.mp slot).choose pick,?_⟩
    simp [select,slot,read,back]

private theorem found {i y} (nd : js.Nodup) (hit : js.idxOf? y = some i) :
    js[i]? = some y := by
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp
    (List.isSome_idxOf?.mp (Option.isSome_iff_exists.mpr ⟨i,hit⟩))
  rw [ChoiceTape.rank nd read] at hit
  cases hit
  exact read

theorem rank_iff (h : Matches supply labels js) (nd : js.Nodup) :
    rank labels js ys = some cs ↔ Within (bases labels) cs ∧ select labels js cs = ys := by
  constructor
  · intro ok
    induction labels generalizing js ys cs with
    | nil =>
      cases h
      cases ys with
      | nil => cases ok; exact ⟨.nil,rfl⟩
      | cons => contradiction
    | cons a xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp [rank,Option.bind_eq_some_iff] at ok
        obtain ⟨i,atHead,c,atSlot,cs,more,rfl⟩ := ok
        have read := found nd atHead
        have slot := found (positions_nodup _ _) atSlot
        obtain ⟨rest,order⟩ := step h (mem_positions.mp (List.mem_of_getElem? slot)) read
        obtain ⟨pick,eq⟩ := ih rest (List.nodup_cons.mp (order.nodup nd)).2 more
        exact ⟨.cons (List.getElem?_eq_some_iff.mp slot).choose pick,by simp [select,slot,read,eq]⟩
  · rintro ⟨pick,rfl⟩
    exact (run h nd pick).2.2

theorem rankable (h : Matches supply labels js) (nd : js.Nodup) :
    (rank labels js ys).isSome ↔ Matches supply labels ys ∧ js.Perm ys := by
  simp only [Option.isSome_iff_exists,rank_iff h nd]
  constructor
  · rintro ⟨cs,pick,rfl⟩
    have ok := run h nd pick
    exact ⟨ok.1,ok.2.1⟩
  · exact fun ok => complete h ok.1 nd ok.2

-- Equal labels can swap their original addresses. Another capture of
-- the same type, a duplicated read or an exchange of types all fail.
#guard (rank [1,2,1] [2,9,5] [5,9,2]).isSome
#guard (rank [1,2,1] [2,9,5] [5,9,7]).isNone
#guard (rank [1,2,1] [2,9,5] [5,9,5]).isNone
#guard (rank [1,2,1] [2,9,5] [2,5,9]).isNone

#print axioms rank_iff
#print axioms rankable
#print axioms run
#print axioms complete
end No.Relative

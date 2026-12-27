import LFSequenceNumeral
import LFSequenceSchemaSound

namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)
open LFRelative.Sequence (History scope)
open EventText (Join)

abbrev Satisfied (ds : Array Entry) (past : History) (start stop : Nat) (xs : Requests) :=
  ∀ p ∈ xs, start+p.1 < stop → p.2 < stop+3 →
    EventText.Join (scope ds past).env (.atom (start+3+p.1)) (.atom p.2)

abbrev Literals (ds : Array Entry) (past : History) (start stop : Nat) (xs : Requests) :=
  ∀ p ∈ xs, start+p.1 < stop → p.2 < 2^256 →
    Join (scope ds past).env (.atom (start+3+p.1)) (.num p.2)

variable {ds : Array Entry} {start stop i j n : Nat} {goal ty : Raw} {xs ys ls : Requests}

-- Alias.compare keeps the selected binding on the left of a request.
-- Reverse its join when that binding came from the offered type.
private theorem names (past : History)
    (hit : Alias.compare (start+3) (stop-start) i j xs = some ys)
    (sat : Satisfied ds past start stop ys) :
    Satisfied ds past start stop xs ∧ Join (scope ds past).env (.atom i) (.atom j) := by
  by_cases eq : i = j
  · subst j; simp [Alias.compare] at hit; subst ys
    exact ⟨sat,_,.refl,.refl⟩
  simp [Alias.compare,eq,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨bounds,rest⟩ := hit
  split at rest
  · cases rest
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp sat
    have current := h (by dsimp; omega) (by dsimp; omega)
    dsimp only at current
    rw [Nat.add_sub_of_le (by omega : start+3 ≤ i)] at current
    exact ⟨t,current⟩
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨le,rfl⟩ := rest
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp sat
    have current := h (by dsimp; omega) (by dsimp; omega)
    dsimp only at current
    rw [Nat.add_sub_of_le le] at current
    obtain ⟨m,l,r⟩ := current
    exact ⟨t,m,r,l⟩

private theorem mixed (past : History) (window : start+3 ≤ i ∧ i < stop+3 ∧ n < 2^256)
    (nums : Literals ds past start stop ((i-(start+3),n)::ls)) :
    Literals ds past start stop ls ∧ Join (scope ds past).env (.atom i) (.num n) := by
  obtain ⟨h,t⟩ := List.forall_mem_cons.mp nums
  have current := h (by dsimp; omega) window.2.2
  dsimp only at current
  rw [Nat.add_sub_of_le window.1] at current
  exact ⟨t,current⟩

theorem numeralMatch_ok (past : History)
    (ok : numeralMatch start stop goal ty = some (xs,ls))
    (sat : Satisfied ds past start stop xs) (nums : Literals ds past start stop ls) :
    Join (scope ds past).env goal ty := by
  induction goal,ty using numeralMatch.induct generalizing xs ls with
  | case1 i j =>
    simp [numeralMatch,guard,Option.bind_eq_some_iff] at ok
    cases ok.1.1
    exact ⟨_,.refl,.refl⟩
  | case2 f i g j ih =>
    simp [numeralMatch,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,hit,_,ask,rfl,rfl⟩ := ok
    obtain ⟨rest,_,a,b⟩ := names past ask sat
    obtain ⟨_,l,r⟩ := ih hit rest nums
    exact ⟨_,.app l a,.app r b⟩
  | case3 f m g n ih =>
    simp [numeralMatch,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨rfl,_⟩,hit⟩ := ok
    obtain ⟨_,l,r⟩ := ih hit sat nums
    exact ⟨_,.app l .refl,.app r .refl⟩
  | case4 f i g n ih =>
    simp [numeralMatch,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨bounds,_,_,hit,rfl,rfl⟩ := ok
    obtain ⟨rest,_,a,b⟩ := mixed past bounds nums
    obtain ⟨_,l,r⟩ := ih hit sat rest
    exact ⟨_,.app l a,.app r b⟩
  | case5 f n g i ih =>
    simp [numeralMatch,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨bounds,_,_,hit,rfl,rfl⟩ := ok
    obtain ⟨rest,_,a,b⟩ := mixed past bounds nums
    obtain ⟨_,l,r⟩ := ih hit sat rest
    exact ⟨_,.app l b,.app r a⟩
  | case6 t x a b c d e => rw [numeralMatch.eq_6 _ _ _ _ a b c d e] at ok; contradiction

-- The same number can be a declaration address and a literal.
-- Changing orientation keeps the live slot on the left in both lists.
private def pair (x y : Raw) := Raw.app (.app (.atom 3) x) y
#guard numeralMatch 2 5 (pair (.atom 6) (.atom 5)) (pair (.atom 4) (.num 4))
    == some ([(1,4)],[(0,4)])
#guard numeralMatch 2 5 (pair (.atom 4) (.num 4)) (pair (.atom 6) (.atom 5))
    == some ([(1,4)],[(0,4)])
#guard (numeralMatch 2 5 (.app (.atom 3) (.atom 4)) (.app (.atom 3) (.num 4))).isNone
#guard (numeralMatch 2 5 (.app (.atom 3) (.atom 8)) (.app (.atom 3) (.num 4))).isNone
#guard (numeralMatch 2 5 (.app (.atom 3) (.num (2^256))) (.app (.atom 3) (.atom 5))).isNone
#guard (numeralMatch 2 5 (.app (.atom 3) (.num 0)) (.app (.atom 3) (.num 1))).isNone
#guard (numeralMatch 2 5 (.atom 5) (.atom 4)).isNone

#print axioms numeralMatch_ok
end No.LFSequencePlan

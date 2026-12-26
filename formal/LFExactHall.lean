import LFExactMatrix
import Std.Data.HashSet.Basic

/- A row may consume several resources or none. Every solution must
   cover the chosen set of addresses exactly once. Sum the least and
   greatest contributions available at each port, counting occurrences
   even when an alternative repeats the same address. -/
namespace No.LFRelative.ExactCover
set_option autoImplicit false

namespace Hall
abbrev Port := List (List Nat)

private def add (score : List Nat → Nat) (b : Nat × Nat) (row : List Nat) :=
  let k := score row
  (min b.1 k, max b.2 k)

def bounds (score : List Nat → Nat) (first : List Nat) (rest : Port) :=
  let k := score first
  rest.foldl (add score) (k,k)

def outside (score : List Nat → Nat) (target : Nat) : List Port → Nat → Nat → Bool
  | [],lo,hi => decide (target < lo ∨ hi < target)
  | []::_,_,_ => true
  | (first::rest)::ps,lo,hi =>
    let b := bounds score first rest
    outside score target ps (lo + b.1) (hi + b.2)
end Hall

-- Test the entire range without constructing a set or looking up
-- individual addresses. A shortage and an excess both exclude a cover.
def overfull (n : Nat) (ps : List Hall.Port) :=
  Hall.outside List.length n ps 0 0

def obstructed (n : Nat) (ps : List Hall.Port) (seen : Std.HashSet Nat) :=
  Hall.outside (List.countP seen.contains) ((List.range n).countP seen.contains) ps 0 0

#print axioms overfull
#print axioms obstructed

namespace Hall
variable (score : List Nat → Nat) {x : List Nat}

private theorem fold (rows : Port) (b : Nat × Nat)
    (ok : (b.1 ≤ score x ∧ score x ≤ b.2) ∨ x ∈ rows) :
    let out := rows.foldl (add score) b
    out.1 ≤ score x ∧ score x ≤ out.2 := by
  induction rows generalizing b with
  | nil => exact ok.resolve_right (by simp)
  | cons r rs ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [List.mem_cons] at ok
    rcases ok with inside|rfl|later
    · exact .inl ⟨Nat.le_trans (Nat.min_le_left ..) inside.1,
        Nat.le_trans inside.2 (Nat.le_max_left ..)⟩
    · exact .inl ⟨Nat.min_le_right ..,Nat.le_max_right ..⟩
    · exact .inr later

theorem enclosed {first rest} (hit : x ∈ first::rest) :
    let b := bounds score first rest
    b.1 ≤ score x ∧ score x ≤ b.2 := by
  apply fold
  rcases List.mem_cons.mp hit with rfl|later
  · exact .inl ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact .inr later

theorem feasible {ps : List Port} {js rs} (hit : Select.selected ps js = some rs)
    {lo hi target : Nat} (low : lo + (rs.map score).sum ≤ target)
    (high : target ≤ hi + (rs.map score).sum) :
    outside score target ps lo hi = false := by
  induction ps generalizing js rs lo hi with
  | nil =>
    cases js <;> simp [Select.selected] at hit
    subst rs
    simp [outside] at *
    omega
  | cons p ps ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp only [Select.selected,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at hit
      obtain ⟨x,atSlot,more,rest,rfl⟩ := hit
      cases p with
      | nil => contradiction
      | cons r rows =>
        have lim := enclosed score (List.mem_of_getElem? atSlot)
        simp only [List.map_cons,List.sum_cons] at low high
        rw [outside]
        apply ih rest <;> omega
end Hall

variable {n : Nat} {ps : List Hall.Port} {seen : Std.HashSet Nat}

theorem obstructed_sound (h : obstructed n ps seen) :
    ¬ ∃ js rs, Select.selected ps js = some rs ∧ rs.flatten.Perm (List.range n) := by
  rintro ⟨js,rs,selected,perm⟩
  have eq := List.Perm.countP_eq seen.contains perm
  rw [List.countP_flatten] at eq
  have ok : obstructed n ps seen = false :=
    Hall.feasible _ selected (by simp [eq]) (by simp [eq])
  exact Bool.noConfusion (h.symm.trans ok)

theorem overfull_sound (h : overfull n ps) :
    ¬ ∃ js rs, Select.selected ps js = some rs ∧ rs.flatten.Perm (List.range n) := by
  rintro ⟨js,rs,selected,perm⟩
  have eq := perm.length_eq
  rw [List.length_flatten,List.length_range] at eq
  have ok : overfull n ps = false :=
    Hall.feasible _ selected (by simp [eq]) (by simp [eq])
  exact Bool.noConfusion (h.symm.trans ok)

theorem obstructed_none (inside : ∀ p ∈ ps, ∀ rs ∈ p, ∀ i ∈ rs, i < n)
    (h : obstructed n ps seen) :
    ¬ ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs := by
  rintro ⟨xs,cover⟩
  exact obstructed_sound h ⟨recover xs,recover_ok inside cover⟩

theorem overfull_none (inside : ∀ p ∈ ps, ∀ rs ∈ p, ∀ i ∈ rs, i < n)
    (h : overfull n ps) :
    ¬ ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs := by
  rintro ⟨xs,cover⟩
  exact overfull_sound h ⟨recover xs,recover_ok inside cover⟩

-- The total read count alone misses the two middle conflicts.
-- Repeated indices contribute twice, and an empty row remains a
-- possible choice whereas a port with no choices blocks the branch.
#guard Id.run do
  let side := Std.HashSet.ofList [0,1]
  let crowded := [[[0,1],[1,0]],[[0],[1]]]
  let sparse := [[[0],[1]],[[2,3],[3,2]],[[2],[3]]]
  let possible := [[[0,1],[1,1]],[[2],[1]], [[]]]
  return overfull 4 [[[0,1],[2,3]],[[0],[1],[2],[3],[]]] && overfull 1 [[[0,0]]] &&
    !overfull 3 crowded && obstructed 3 crowded side &&
    !overfull 4 sparse && obstructed 4 sparse side &&
    obstructed 2 [[[0,0]]] (Std.HashSet.ofList [0]) &&
    !obstructed 3 possible side && !overfull 3 possible &&
    !overfull 0 [] && !overfull 0 [[[]]] && overfull 0 [[]]

#print axioms Hall.enclosed
#print axioms Hall.feasible
#print axioms obstructed_sound
#print axioms overfull_sound
#print axioms obstructed_none
#print axioms overfull_none
end No.LFRelative.ExactCover

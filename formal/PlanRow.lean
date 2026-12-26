import Pattern
import PlanScope

/- A routing row shares one order of captured addresses. Its local
   ordinals encode choices made within that order. Readback recovers
   both coordinates from the supplied evidence. -/
namespace No.PlanTree
open Index Pattern

structure Row {α : Type} (s : Scope) (Good : α → UseCount.Pair → Prop) where
  demand : List Label
  bases : List Nat
  fill : List Nat → List Nat → α
  positions : α → Option (List Nat × List Nat)
  filled : ∀ {js es}, Permutation.Matches s.supply demand js → js.Nodup →
    ChoiceTape.Within bases es →
    Good (fill js es) ⟨Permutation.powerSum js,js.length⟩ ∧
    positions (fill js es) = some (js,es)

variable {α β : Type} {s : Scope} {Good : α → UseCount.Pair → Prop} {key : α → β}

def Row.Captures (r : Row s Good) (e : α) (js : List Nat) :=
  Permutation.Matches s.supply r.demand js ∧ js.Nodup ∧
    ∃ es, ChoiceTape.Within r.bases es ∧ e = r.fill js es

def Row.Represents (r : Row s Good) (e : α) :=
  ∃ js es, Permutation.Assigned s.supply r.demand js ∧
    ChoiceTape.Within r.bases es ∧ e = r.fill js es

-- A tag identifies the chosen branch even for a partial capture.
structure Tagged {α β : Type} (s : Scope) (Good : α → UseCount.Pair → Prop)
    (key : α → β) extends Row s Good where
  keys : List β
  tag : ∀ {js es}, Permutation.Matches s.supply demand js → js.Nodup →
    ChoiceTape.Within bases es → key (fill js es) ∈ keys

open Permutation (matches_iff)

theorem moved {supply xs : List Label} {js} (order : List Nat)
    (h : Permutation.Matches supply xs js) :
    Permutation.Matches supply (Exchange.move order xs) (Exchange.move order js) := by
  rw [matches_iff,← Exchange.move_map,← Exchange.move_map,matches_iff.mp h]

private theorem aligned_iff {supply xs ys : List Label} {js order}
    (ok : Exchange.move order xs = ys) :
    Permutation.Matches supply xs js ↔
      Permutation.Matches supply ys (Exchange.move order js) := by
  subst ys
  refine ⟨moved order,fun h => ?_⟩
  rw [matches_iff,← Exchange.move_map,← Exchange.move_map] at h
  have same := congrArg (Exchange.undo order) h
  simp only [Exchange.undo_move] at same
  exact matches_iff.mpr same

theorem assigned_iff {supply xs ys : List Label} {js order}
    (ok : Exchange.move order xs = ys) :
    Permutation.Assigned supply xs js ↔
      Permutation.Assigned supply ys (Exchange.move order js) := by
  have perm := Exchange.perm order js
  rw [Permutation.Assigned,Permutation.Assigned,aligned_iff ok]
  exact and_congr_right fun _ => ⟨perm.symm.trans,perm.trans⟩

private theorem counted {ns : List Nat} {i} (h : boundedProduct ns 1 = some i) :
    i = ChoiceTape.count ns := by
  suffices go : ∀ ys m, boundedProduct ys m = some i → i = m * ChoiceTape.count ys by
    simpa using go ns 1 h
  intro ys
  induction ys with
  | nil => simp [boundedProduct,ChoiceTape.count]
  | cons a as ih =>
    intro m got
    simp [boundedProduct,guard,Option.bind_eq_some_iff] at got
    simpa [ChoiceTape.count,Nat.mul_assoc] using ih _ got.2

namespace Tagged
variable [DecidableEq β]

-- One ordinal selects the branch and all its internal choices. No
-- coordinate of an unchosen branch participates in the encoding.
private def combine (l r : Tagged s Good key) {order n m}
    (apart : ∀ k ∈ r.keys, k ∉ l.keys)
    (align : Exchange.move order l.demand = r.demand)
    (left : n = ChoiceTape.count l.bases) (right : m = ChoiceTape.count r.bases) :
    Tagged s Good key :=
  let fill (js es : List Nat) :=
    let j := es.headD 0
    if j < n then l.fill js (ChoiceTape.unpack l.bases j)
    else r.fill (Exchange.move order js) (ChoiceTape.unpack r.bases (j-n))
  let positions (e : α) := do
    if l.keys.contains (key e) then
      let (js,es) ← l.positions e
      return (js,[ChoiceTape.pack l.bases es])
    else
      let (js,es) ← r.positions e
      return (Exchange.undo order js,[n + ChoiceTape.pack r.bases es])
  have checked : ∀ {js es}, Permutation.Matches s.supply l.demand js → js.Nodup →
      ChoiceTape.Within [n+m] es →
      (Good (fill js es) ⟨Permutation.powerSum js,js.length⟩ ∧
        positions (fill js es) = some (js,es)) ∧ key (fill js es) ∈ l.keys ++ r.keys := by
    intro js es reads nd picks
    cases picks with
    | cons inside rest =>
      cases rest
      rename_i j
      simp only [fill,List.headD_cons]
      split
      next lt =>
        obtain ⟨valid,back⟩ := ChoiceTape.pack_unpack
          (show j < ChoiceTape.count l.bases by omega)
        have tag := l.tag reads nd valid
        obtain ⟨ok,inv⟩ := l.filled reads nd valid
        exact ⟨⟨ok,by simp [positions,tag,inv,back]⟩,List.mem_append_left _ tag⟩
      next ge =>
        obtain ⟨valid,back⟩ := ChoiceTape.pack_unpack
          (show j-n < ChoiceTape.count r.bases by omega)
        have p := Exchange.perm order js
        have movedReads := (aligned_iff align).mp reads
        have tag := r.tag movedReads (p.nodup nd) valid
        obtain ⟨ok,inv⟩ := r.filled movedReads (p.nodup nd) valid
        rw [← Permutation.sum_perm p,← p.length_eq] at ok
        refine ⟨⟨ok,?_⟩,List.mem_append_right _ tag⟩
        simp [positions,apart _ tag,inv,back,Nat.add_sub_of_le (Nat.le_of_not_lt ge)]
  ⟨⟨l.demand,[n+m],fill,positions,fun h nd c => (checked h nd c).1⟩,
    l.keys ++ r.keys,fun h nd c => (checked h nd c).2⟩

def union (l r : Tagged s Good key) : Option (Tagged s Good key) :=
  if apart : ∀ k ∈ r.keys, k ∉ l.keys then
    (Exchange.align l.demand r.demand).pbind fun _ align =>
    (boundedProduct l.bases 1).pbind fun n left =>
    (boundedProduct r.bases 1).pbind fun m right =>
    if n+m ≤ 2^256 then
      some (combine l r apart (Exchange.aligned align) (counted left) (counted right))
    else none
  else none

-- With no supplied addresses, alignment leaves the right branch's
-- input unchanged. Its ordinals start just after the left interval.
theorem union_code {l r u : Tagged s Good key} (ok : l.union r = some u) :
    let n := ChoiceTape.count l.bases
    let m := ChoiceTape.count r.bases
    u.bases = [n+m] ∧ ∀ j : Nat, u.fill [] [j] =
      if j < n then l.fill [] (ChoiceTape.unpack l.bases j)
      else r.fill [] (ChoiceTape.unpack r.bases (j-n)) := by
  unfold union at ok
  split at ok
  · simp only [Option.pbind_eq_some_iff] at ok
    obtain ⟨order,_,n,left,m,right,ok⟩ := ok
    split at ok
    · cases ok
      have moved := (Exchange.perm order ([] : List Nat)).symm.eq_nil
      simp [combine,counted left,counted right,moved]
    · contradiction
  · contradiction

private theorem combined_captures {l r : Tagged s Good key} {order n m}
    (apart : ∀ k ∈ r.keys, k ∉ l.keys)
    (align : Exchange.move order l.demand = r.demand)
    (left : n = ChoiceTape.count l.bases) (right : m = ChoiceTape.count r.bases)
    (e : α) (js : List Nat) :
    (combine l r apart align left right).toRow.Captures e js ↔
      l.toRow.Captures e js ∨ r.toRow.Captures e (Exchange.move order js) := by
  have p := Exchange.perm order js
  simp only [Row.Captures,combine]
  constructor
  · rintro ⟨reads,nd,es,picks,rfl⟩
    cases picks with
    | cons inside rest =>
      cases rest
      rename_i j
      simp only [List.headD_cons]
      split
      · have lt : j < ChoiceTape.count l.bases := by omega
        exact .inl ⟨reads,nd,_,(ChoiceTape.pack_unpack lt).1,rfl⟩
      · have lt : j-n < ChoiceTape.count r.bases := by omega
        exact .inr ⟨(aligned_iff align).mp reads,p.nodup nd,_,(ChoiceTape.pack_unpack lt).1,rfl⟩
  · rintro (⟨reads,nd,es,picks,rfl⟩ | ⟨reads,nd,es,picks,rfl⟩)
    · obtain ⟨bound,back⟩ := ChoiceTape.unpack_pack picks
      have lt : ChoiceTape.pack l.bases es < n := by omega
      exact ⟨reads,nd,[ChoiceTape.pack l.bases es],.cons (by omega) .nil,by simp [lt,back]⟩
    · obtain ⟨bound,back⟩ := ChoiceTape.unpack_pack picks
      exact ⟨(aligned_iff align).mpr reads,p.symm.nodup nd,[n + ChoiceTape.pack r.bases es],
        .cons (by omega) .nil,by simp [back,Nat.not_lt_of_ge (Nat.le_add_right _ _)]⟩

-- The right alternative captures exactly the same addresses, in its
-- own order. In particular the union cannot take any sibling's address.
theorem captures_iff {l r u : Tagged s Good key} (ok : l.union r = some u) :
    ∃ order, Exchange.align l.demand r.demand = some order ∧ ∀ e js,
      u.toRow.Captures e js ↔
        l.toRow.Captures e js ∨ r.toRow.Captures e (Exchange.move order js) := by
  unfold union at ok
  split at ok
  next apart =>
    simp only [Option.pbind_eq_some_iff] at ok
    obtain ⟨order,align,n,left,m,right,ok⟩ := ok
    split at ok
    · cases ok
      exact ⟨order,align,combined_captures apart (Exchange.aligned align)
        (counted left) (counted right)⟩
    · contradiction
  · contradiction

-- Forgetting the traversal order still records which slots were used.
theorem perm_iff {l r u : Tagged s Good key} {e slots} (ok : l.union r = some u) :
    (∃ js, List.Perm js slots ∧ u.toRow.Captures e js) ↔
      (∃ js, List.Perm js slots ∧ l.toRow.Captures e js) ∨
      (∃ js, List.Perm js slots ∧ r.toRow.Captures e js) := by
  obtain ⟨order,_,captured⟩ := captures_iff ok
  constructor
  · rintro ⟨js,p,h⟩
    rcases (captured e js).mp h with hl | hr
    · exact .inl ⟨js,p,hl⟩
    · exact .inr ⟨_,(Exchange.perm order js).symm.trans p,hr⟩
  · rintro (⟨js,p,h⟩ | ⟨js,p,h⟩)
    · exact ⟨js,p,(captured e js).mpr (.inl h)⟩
    · refine ⟨Exchange.undo order js,?_,(captured e _).mpr (.inr (by simpa using h))⟩
      exact (Exchange.perm order _).trans (by simpa using p)

private theorem full {r : Row s Good} {e} :
    r.Represents e ↔ ∃ js, List.Perm js (List.range s.supply.length) ∧ r.Captures e js := by
  constructor
  · rintro ⟨js,es,⟨reads,p⟩,h⟩
    exact ⟨js,p,reads,p.symm.nodup List.nodup_range,es,h⟩
  · rintro ⟨js,p,reads,_,es,h⟩
    exact ⟨js,es,⟨reads,p⟩,h⟩

theorem choice_iff {l r u : Tagged s Good key} {e} (ok : l.union r = some u) :
    u.toRow.Represents e ↔ l.toRow.Represents e ∨ r.toRow.Represents e := by
  rw [full,full,full]
  exact perm_iff ok

#print axioms union_code
#print axioms captures_iff
#print axioms perm_iff
#print axioms choice_iff

end Tagged

end No.PlanTree

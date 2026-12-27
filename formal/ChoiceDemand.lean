import ChoiceResolvedKeys
import Std.Data.HashSet.Lemmas

/- Keep source positions unchanged. When a demanded row has several
   possible aliases, include the target of every one of them. All
   references go backwards, so a single reverse scan suffices. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open Std (HashSet)

private def mark (base : Nat) (seen : HashSet Nat) (v : Nat) :=
  if base ≤ v then seen.insert (v-base) else seen

private def visit (base : Nat) (seen : HashSet Nat) (p : Data × Nat) :=
  if p.2 ∈ seen then p.1.values.foldl (mark base) seen else seen

def demand (base : Nat) (rows : List Data) (roots : List Nat) : HashSet Nat :=
  rows.zipIdx.reverse.foldl (visit base) (HashSet.ofList roots)

variable {base i v : Nat} {rows : List Data} {roots : List Nat} {r : Data}

private theorem marked {seen : HashSet Nat} {vs : List Nat} :
    i ∈ vs.foldl (mark base) seen ↔
      i ∈ seen ∨ ∃ v ∈ vs, base ≤ v ∧ v-base = i := by
  induction vs generalizing seen with
  | nil => simp
  | cons a vs ih =>
    rw [List.foldl_cons,ih]
    by_cases le : base ≤ a <;>
      simp [mark,le,HashSet.mem_insert,or_and_right,exists_or,or_assoc,or_left_comm]

private theorem visited {seen : HashSet Nat} {p : Data × Nat} :
    i ∈ visit base seen p ↔
      i ∈ seen ∨ p.2 ∈ seen ∧ ∃ v ∈ p.1.values, base ≤ v ∧ v-base = i := by
  unfold visit
  split <;> simp_all [marked]

private theorem keep {ps : List (Data × Nat)} {seen : HashSet Nat} (mem : i ∈ seen) :
    i ∈ ps.reverse.foldl (visit base) seen := by
  rw [List.foldl_reverse]
  induction ps with
  | nil => exact mem
  | cons _ _ ih => exact visited.mpr (.inl ih)

theorem demand_root (h : i ∈ roots) : i ∈ demand base rows roots :=
  keep (HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr h))

-- After processing a suffix, no remaining earlier row can add
-- a mark in that suffix. Thus every live row was live at its turn.
private theorem from_offset {offset : Nat}
    (prior : ∀ j d, rows[j]? = some d → ∀ k ∈ d.values, k < base + (offset+j))
    (hit : rows[i]? = some r)
    (live : offset+i ∈ (rows.zipIdx offset).foldr (fun p s => visit base s p) (HashSet.ofList roots))
    (mem : v ∈ r.values) (link : base ≤ v) :
    v-base ∈ (rows.zipIdx offset).foldr (fun p s => visit base s p) (HashSet.ofList roots) := by
  induction rows generalizing offset i with
  | nil => contradiction
  | cons d ds ih =>
    rw [List.zipIdx_cons,List.foldr_cons] at live ⊢
    have old : offset+i ∈ (ds.zipIdx (offset+1)).foldr
        (fun p s => visit base s p) (HashSet.ofList roots) := by
      rcases visited.mp live with prev | ⟨_,k,atK,lo,eq⟩
      · exact prev
      · have := prior 0 d rfl k atK
        omega
    apply visited.mpr
    cases i with
    | zero =>
      cases hit
      exact .inr ⟨old,v,mem,link,rfl⟩
    | succ j =>
      left
      rw [show offset + (j+1) = offset+1+j by omega] at old
      apply ih _ (List.getElem?_cons_succ ▸ hit) old
      intro k a pos l found
      have small := prior (k+1) a (by simpa using pos) l found
      omega

theorem demand_closed (prior : Earlier base rows)
    (hit : rows[i]? = some r) (live : i ∈ demand base rows roots)
    (mem : v ∈ r.values) (link : base ≤ v) : v-base ∈ demand base rows roots := by
  unfold demand at live ⊢
  rw [List.foldl_reverse] at live ⊢
  exact from_offset (offset:=0) (by simpa using prior.2) hit (by simpa using live) mem link

theorem demand_minimal {P : Nat → Prop} (root : ∀ x ∈ roots, P x)
    (closed : ∀ j d, rows[j]? = some d → P j → ∀ k ∈ d.values, base ≤ k → P (k-base))
    (live : i ∈ demand base rows roots) : P i := by
  have listed : ∀ p ∈ rows.zipIdx, rows[p.2]? = some p.1 :=
    fun _ h => List.mem_zipIdx_iff_getElem?.mp h
  unfold demand at live
  rw [List.foldl_reverse] at live
  generalize rows.zipIdx = ps at live listed
  induction ps generalizing i with
  | nil => exact root i (List.contains_iff_mem.mp (HashSet.mem_ofList.mp live))
  | cons p rest ih =>
    obtain ⟨atRow,tail⟩ := List.forall_mem_cons.mp listed
    rw [List.foldr_cons] at live
    rcases visited.mp live with prev | ⟨old,k,atK,le,rfl⟩
    · exact ih prev tail
    · exact closed _ _ atRow (ih old tail) k atK le

#print axioms demand
#print axioms demand_root
#print axioms demand_closed
#print axioms demand_minimal
end No.ChoiceRelation.Resolved

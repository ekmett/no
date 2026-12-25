import AffineView

/- Reindex finite, duplicate-free supports through a change of labels.
   The rank permutation need not respect either order. Only a monotone
   or antitone change can use the original or reversed rank directly. -/
namespace No.RankTransport

variable {α β γ : Type} {xs : List α} {ys : List β} {zs : List γ}
    {f : α → β} {g : β → γ}

-- It suffices to have inverse maps on the two finite supports.
theorem bijection (left : xs.Nodup) (right : ys.Nodup) (f : α → β) (back : β → α)
    (send : ∀ x ∈ xs, f x ∈ ys ∧ back (f x) = x)
    (undo : ∀ y ∈ ys, back y ∈ xs ∧ f (back y) = y) :
    ys.Perm (xs.map f) := by
  classical
  have one : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply left.imp_of_mem
    intro x y a b diff same
    exact diff ((send _ a).2.symm.trans ((congrArg back same).trans (send _ b).2))
  apply List.perm_iff_count.mpr
  intro y
  have member : y ∈ ys ↔ y ∈ xs.map f := by
    refine ⟨fun hit => List.mem_map.mpr ⟨_,undo _ hit⟩,?_⟩
    intro hit
    obtain ⟨_,present,rfl⟩ := List.mem_map.mp hit
    exact (send _ present).1
  rw [List.Nodup.count right,List.Nodup.count one]
  split <;> split <;> grind

-- This table is a reference for nonmonotone label changes. Entry i
-- is the new rank of the old position i.
def positions [BEq β] (xs : List α) (f : α → β) (ys : List β) :=
  xs.map (fun x => ys.idxOf (f x))

variable [BEq β] [LawfulBEq β]

theorem identity (once : ys.Nodup) : positions ys id ys = List.range ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp once
    rw [List.length_cons,List.range_succ_eq_map,← ih tail,positions,positions,
      List.map_cons,List.map_map]
    simp only [id_eq,List.idxOf_cons_self,List.cons.injEq,true_and]
    apply List.map_congr_left
    intro x hit
    have diff : y ≠ x := by intro eq;subst x;contradiction
    simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr diff]

theorem permutation (once : ys.Nodup) (support : ys.Perm (xs.map f)) :
    (positions xs f ys).Perm (List.range xs.length) := by
  have eq : ys.length = xs.length := by simpa using support.length_eq
  rw [← eq,← identity once]
  simpa [positions,Function.comp_def] using support.symm.map ys.idxOf

theorem lookup (once : ys.Nodup) (support : ys.Perm (xs.map f)) (i : Nat) :
    (positions xs f ys)[i]?.bind (ys[·]?) = xs[i]?.map f := by
  simp only [positions,List.getElem?_map]
  cases old : xs[i]? with
  | none => rfl
  | some x =>
    have hit : f x ∈ ys := support.mem_iff.mpr (List.mem_map_of_mem (List.mem_of_getElem? old))
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
    have atRank := congrArg (fun l => l[j]?) (identity once)
    simp [positions,read,List.getElem?_range (List.getElem?_eq_some_iff.mp read).choose] at atRank
    simpa [atRank] using read

theorem compose [BEq γ] (once : ys.Nodup) (support : ys.Perm (xs.map f))
    (g : β → γ) (zs : List γ) (i : Nat) :
    (positions xs f ys)[i]?.bind ((positions ys g zs)[·]?) =
      (positions xs (g ∘ f) zs)[i]? := by
  have changed := congrArg (Option.map (fun y => zs.idxOf (g y))) (lookup once support i)
  simpa only [positions,List.getElem?_map,Option.map_map,Option.map_bind,Function.comp_def] using changed

private theorem restored [BEq α] [LawfulBEq α] {i j : Nat} (left : xs.Nodup)
    (right : ys.Nodup) (support : ys.Perm (xs.map f)) (back : β → α)
    (cancel : ∀ x ∈ xs, back (f x) = x) (hit : (positions xs f ys)[i]? = some j) :
    (positions ys back xs)[j]? = some i := by
  have inside : i < xs.length := by
    simpa [positions] using (List.getElem?_eq_some_iff.mp hit).choose
  have unchanged : positions xs (back ∘ f) xs = positions xs id xs :=
    List.map_congr_left (fun x old => congrArg xs.idxOf (cancel x old))
  have read := compose right support back xs i
  rw [hit,unchanged,identity left,List.getElem?_range inside] at read
  exact read

-- A target rank reads back at the original support index, even
-- when the action is neither monotone nor an involution.
theorem inverse [BEq α] [LawfulBEq α] (left : xs.Nodup)
    (right : ys.Nodup) (support : ys.Perm (xs.map f)) (back : β → α)
    (cancel : ∀ x ∈ xs, back (f x) = x) (i j : Nat) :
    (positions xs f ys)[i]? = some j ↔ (positions ys back xs)[j]? = some i := by
  refine ⟨restored left right support back cancel,?_⟩
  have unchanged : xs.map (back ∘ f) = xs := by
    simpa using (show xs.map (back ∘ f) = xs.map id from List.map_congr_left cancel)
  have other := (support.map back).symm
  rw [List.map_map,unchanged] at other
  refine restored right left other f ?_
  intro y hit
  obtain ⟨x,old,rfl⟩ := List.mem_map.mp (support.mem_iff.mp hit)
  rw [cancel x old]

omit [BEq β] [LawfulBEq β] in
theorem oriented {less : β → β → Prop} (apart : ∀ a b, less a b → less b a → False)
    (support : ys.Perm (xs.map f)) (flip : Bool)
    (target : ys.Pairwise less)
    (source : xs.Pairwise (fun a b => if flip then less (f b) (f a) else less (f a) (f b))) :
    ys.length = xs.length ∧ ∀ i, i < xs.length →
      ys[i]? = (xs[if flip then xs.length-1-i else i]?).map f := by
  let order := if flip then xs.reverse else xs
  have sorted : (order.map f).Pairwise less := by
    rw [List.pairwise_map]
    cases flip <;> simpa [order,List.pairwise_reverse] using source
  have same : ys = order.map f := by
    refine List.Perm.eq_of_sorted (fun a b _ _ ab ba => (apart a b ab ba).elim)
      target sorted (support.trans ?_)
    apply List.Perm.map
    unfold order
    split
    · exact (List.reverse_perm _).symm
    · exact List.Perm.refl _
  rw [same,List.length_map]
  cases flip <;> simp [order]
  intro i inside
  rw [← List.map_reverse,List.getElem?_map,List.getElem?_reverse inside]

#print axioms bijection
#print axioms identity
#print axioms permutation
#print axioms lookup
#print axioms compose
#print axioms inverse
#print axioms oriented
end No.RankTransport

namespace No.AffineView

-- Signed views preserve or reverse integer order. Nothing about
-- contiguous intervals is needed for these ranks.
theorem View.ranks (v : View) {xs ys : List Int}
    (left : xs.Pairwise (· < ·)) (right : ys.Pairwise (· < ·))
    (support : ∀ y, y ∈ ys ↔ v.inverse.eval y ∈ xs) :
    ys.length = xs.length ∧ ∀ i, i < xs.length →
      ys[i]? = (xs[if v.reflected then xs.length-1-i else i]?).map v.eval := by
  have mapped := RankTransport.bijection
    (show xs.Nodup from left.imp fun h => Int.ne_of_lt h)
    (show ys.Nodup from right.imp fun h => Int.ne_of_lt h) v.eval v.inverse.eval
    (fun x hit => ⟨(support _).mpr (by simpa using hit),v.cancel _⟩)
    (fun y hit => ⟨(support _).mp hit,v.undo _⟩)
  refine RankTransport.oriented (fun _ _ a b => Int.lt_asymm a b) mapped v.reflected right ?_
  apply left.imp
  intro x y lt
  cases sign : v.reflected <;> simp [View.eval,sign] <;> omega

#print axioms View.ranks
end No.AffineView

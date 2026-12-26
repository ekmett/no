import Std.Data.HashSet.Lemmas

/- Retain the first witness of each newly reached state. The hash
   table is used only for membership, never for traversal order. -/
namespace No.FreshFrontier
set_option autoImplicit false
variable {σ β : Type} [BEq σ]

-- The list specification also identifies which witness is kept.
def collect (seen : List σ) : List (σ × β) → List (σ × β)
  | [] => []
  | p::ps => if seen.contains p.1 then collect seen ps else p :: collect (p.1::seen) ps

theorem collect_empty (seen : List σ) : collect (β:=β) seen [] = [] := rfl

theorem collect_cons (seen : List σ) (p : σ × β) (ps : List (σ × β)) :
    collect seen (p::ps) =
      if seen.contains p.1 then collect seen ps else p :: collect (p.1::seen) ps := rfl

section
variable [Hashable σ]

private def scan (known : Std.HashSet σ) (rev : List (σ × β)) :
    List (σ × β) → Std.HashSet σ × List (σ × β)
  | [] => (known,rev.reverse)
  | p::ps =>
    let next := known.containsThenInsert p.1
    scan next.2 (if next.1 then rev else p::rev) ps

-- The executable caller transfers ownership of the table across layers.
def collectWith (known : Std.HashSet σ) (nodes : List (σ × β)) :
    Std.HashSet σ × List (σ × β) :=
  scan known [] nodes

variable [LawfulBEq σ]

private theorem scan_eq {seen : List σ} {known : Std.HashSet σ}
    (agree : ∀ x, x ∈ known ↔ x ∈ seen) (nodes rev : List (σ × β)) :
    (scan known rev nodes).2 = rev.reverse ++ collect seen nodes ∧
    ∀ x, x ∈ (scan known rev nodes).1 ↔ x ∈ (collect seen nodes).map Prod.fst ++ seen := by
  induction nodes generalizing seen known rev with
  | nil => simpa only [scan,collect,List.append_nil,List.map_nil,List.nil_append,true_and] using agree
  | cons p ps ih =>
    have same : known.contains p.1 = seen.contains p.1 := by
      rw [Bool.eq_iff_iff,Std.HashSet.contains_iff_mem,List.contains_iff_mem,agree]
    simp only [scan,collect,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd,same]
    split
    · rename_i hit
      refine ih (known:=known.insert p.1) (seen:=seen) ?_ _
      intro x
      rw [Std.HashSet.mem_insert,beq_iff_eq,agree]
      exact or_iff_right_of_imp (fun eq => eq ▸ List.contains_iff_mem.mp hit)
    · have next : ∀ x, x ∈ known.insert p.1 ↔ x ∈ p.1::seen := by
        intro x; rw [Std.HashSet.mem_insert,beq_iff_eq,agree,List.mem_cons,eq_comm (a:=p.1)]
      obtain ⟨out,mem⟩ := ih next (p::rev)
      refine ⟨?_,fun x => ?_⟩
      · rw [out,List.reverse_cons,List.append_assoc,List.singleton_append]
      · rw [mem,List.map_cons,List.mem_append,List.mem_cons,List.mem_append,List.mem_cons]
        simp only [or_assoc,or_left_comm]

theorem collectWith_eq {seen : List σ} {known : Std.HashSet σ}
    (agree : ∀ x, x ∈ known ↔ x ∈ seen) (nodes : List (σ × β)) :
    (collectWith known nodes).2 = collect seen nodes ∧
    ∀ x, x ∈ (collectWith known nodes).1 ↔ x ∈ (collect seen nodes).map Prod.fst ++ seen :=
  scan_eq agree nodes []

-- Each retained candidate increases the visited set by exactly one.
theorem collectWith_size (known : Std.HashSet σ) (nodes : List (σ × β)) :
    (collectWith known nodes).1.size = known.size + (collectWith known nodes).2.length := by
  suffices ∀ rev, (scan known rev nodes).1.size + rev.length =
      known.size + (scan known rev nodes).2.length from this []
  intro rev
  induction nodes generalizing known rev with
  | nil => simp [scan]
  | cons p ps ih =>
    simp only [scan,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd]
    split
    · rename_i hit
      have eq := ih (known.insert p.1) rev
      rwa [Std.HashSet.size_insert,if_pos (Std.HashSet.mem_iff_contains.mpr hit)] at eq
    · rename_i miss
      have eq := ih (known.insert p.1) (p::rev)
      rw [Std.HashSet.size_insert,if_neg (mt Std.HashSet.mem_iff_contains.mp miss),
        List.length_cons] at eq
      omega

end

theorem stable (seen : List σ) (nodes : List (σ × β)) :
    (collect seen nodes).Sublist nodes := by
  induction nodes generalizing seen with
  | nil => exact .slnil
  | cons p ps ih =>
    rw [collect_cons]
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem sub (seen : List σ) (nodes : List (σ × β)) : collect seen nodes ⊆ nodes :=
  (stable seen nodes).subset

theorem size (seen : List σ) (nodes : List (σ × β)) :
    (collect seen nodes).length ≤ nodes.length := (stable seen nodes).length_le

variable [LawfulBEq σ] {seen : List σ} {nodes : List (σ × β)} {x : σ}

theorem mem_iff :
    x ∈ (collect seen nodes).map Prod.fst ↔ x ∈ nodes.map Prod.fst ∧ x ∉ seen := by
  induction nodes generalizing seen with
  | nil => simp [collect_empty]
  | cons p ps ih =>
    rw [collect_cons,List.map_cons,List.mem_cons]
    split <;> rename_i h <;> simp only [List.contains_iff_mem] at h
    all_goals
      by_cases e : x = p.1
      · subst x; simp [ih,h]
      · simp [ih,e]

theorem fresh (hit : x ∈ (collect seen nodes).map Prod.fst) : x ∉ seen :=
  (mem_iff.mp hit).2

theorem covers (hit : x ∈ nodes.map Prod.fst) :
    x ∈ seen ∨ x ∈ (collect seen nodes).map Prod.fst :=
  if h : seen.contains x then .inl (List.contains_iff_mem.mp h)
  else .inr (mem_iff.mpr ⟨hit,fun old => h (List.contains_iff_mem.mpr old)⟩)

theorem nodup (seen : List σ) (nodes : List (σ × β)) :
    ((collect seen nodes).map Prod.fst).Nodup := by
  induction nodes generalizing seen with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    rw [collect_cons]
    split
    · exact ih _
    · refine List.nodup_cons.mpr ⟨?_,ih _⟩
      exact fun hit => fresh hit List.mem_cons_self

theorem extend (ok : seen.Nodup) :
    ((collect seen nodes).map Prod.fst ++ seen).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨nodup ..,ok,fun _ hit _ old eq => fresh hit (eq.symm ▸ old)⟩

-- A goal test returns exactly the earliest candidate for an unseen
-- state, with its original witness.
theorem find (seen : List σ) (nodes : List (σ × β)) (x : σ) :
    (collect seen nodes).find? (·.1 == x) =
      if seen.contains x then none else nodes.find? (·.1 == x) := by
  induction nodes generalizing seen with
  | nil => simp [collect_empty]
  | cons p ps ih =>
    rw [collect_cons,List.find?_cons]
    by_cases eq : p.1 = x
    · subst x
      cases h : seen.contains p.1 <;> simp only [h,ih,List.find?_cons,beq_self_eq_true,
        if_pos,if_neg,reduceCtorEq,not_false_eq_true]
    · cases seen.contains p.1 <;>
        simp only [ih,List.find?_cons,List.contains_cons,beq_eq_false_iff_ne.mpr eq,
          beq_eq_false_iff_ne.mpr (Ne.symm eq),if_pos,if_neg,reduceCtorEq,not_false_eq_true,
          Bool.false_or]

theorem shorter {xs ys : List σ} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨here,later⟩ := List.cons_subset.mp sub
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have small : xs ⊆ ys.erase x := fun z hit =>
      (List.mem_erase_of_ne (by rintro rfl; contradiction : z ≠ x)).mpr (later hit)
    have step := ih tail small
    rw [List.length_erase_of_mem here] at step
    have := List.length_pos_of_mem here
    simp only [List.length_cons]
    omega

#guard
  let first := collectWith ∅ [(2,0),(1,1),(2,2)]
  let next := collectWith first.1 [(2,0),(7,1),(3,2),(7,3),(1,4),(4,5)]
  first.2 == [(2,0),(1,1)] && next.2 == [(7,1),(3,2),(4,5)] && next.1.size == 5

#print axioms collectWith_eq
#print axioms collectWith_size
#print axioms collect_empty
#print axioms collect_cons
#print axioms stable
#print axioms sub
#print axioms size
#print axioms mem_iff
#print axioms fresh
#print axioms covers
#print axioms nodup
#print axioms extend
#print axioms find
#print axioms shorter
end No.FreshFrontier

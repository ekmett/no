import Std

/- A group can mention the same producer at several ports. Record an
   edge on its first occurrence in the current job, including when
   other ports intervene. Reader order follows the original jobs. -/
namespace No.DependencyOrder
open Std

def Depends (roots : List Nat) (suppliers : Nat → List Nat) (job src : Nat) : Prop :=
  src ∈ roots ∧ src ≠ job ∧ src ∈ suppliers job

-- The lists keep the most recent registration at the head, which is
-- the last element of the Rust vector. Reverse once on delivery.
structure Registry where
  posted : HashMap Nat (List Nat) := ∅
  wait : HashMap Nat Nat := ∅

def Registry.readers (r : Registry) (src : Nat) := (r.posted.getD src []).reverse
def Registry.used (r : Registry) (src : Nat) := !(r.posted.getD src []).isEmpty

private abbrev Scan := HashMap Nat (List Nat) × Nat

private def visit (domain : HashSet Nat) (j : Nat) (s : Scan) (src : Nat) : Scan :=
  let previous := s.1.getD src []
  if src ≠ j ∧ src ∈ domain ∧ previous.head? ≠ some j then
    (s.1.insert src (j::previous),s.2+1)
  else s

private def attach (domain : HashSet Nat) (suppliers : Nat → List Nat)
    (r : Registry) (j : Nat) : Registry :=
  let (back,n) := (suppliers j).foldl (visit domain j) (r.posted,0)
  ⟨back,r.wait.insert j n⟩

def register (roots : List Nat) (suppliers : Nat → List Nat) :=
  roots.foldl (attach (HashSet.ofList roots) suppliers) {}

-- The distinct lists are a specification. Execution counts edges
-- during registration and never materializes a per-job set.
def inputs (domain : HashSet Nat) (suppliers : Nat → List Nat) (job : Nat) :=
  (HashSet.ofList ((suppliers job).filter fun src => src != job && domain.contains src)).toList

variable {roots : List Nat} {suppliers : Nat → List Nat} {job src : Nat}

theorem inputs_iff :
    src ∈ inputs (HashSet.ofList roots) suppliers job ↔ Depends roots suppliers job src := by
  simp [inputs,Depends,HashSet.mem_ofList]
  grind

theorem inputs_nodup (dom : HashSet Nat) (f : Nat → List Nat) (j : Nat) :
    (inputs dom f j).Nodup :=
  HashSet.distinct_toList.imp (by simp)

private theorem scan (domain : HashSet Nat) (j : Nat) (r : Registry)
    (fresh : ∀ i, (r.posted.getD i []).head? ≠ some j) (xs : List Nat) :
    let u := xs.foldl (visit domain j) (r.posted,0)
    ∃ seen : List Nat, seen.Nodup ∧
      (∀ i, i ∈ seen ↔ i ≠ j ∧ i ∈ domain ∧ i ∈ xs) ∧
      u.2 = seen.length ∧ ∀ i, u.1.getD i [] =
        if i ∈ seen then j::r.posted.getD i [] else r.posted.getD i [] := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact ⟨[],.nil,by simp,rfl,by simp⟩
  | cons x ys ih =>
    obtain ⟨seen,nd,members,sz,back⟩ := ih
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [visit]
    split
    · next hit =>
      have new : x ∉ seen := by
        intro old
        have already := back x
        rw [if_pos old] at already
        exact hit.2.2 (by rw [already]; rfl)
      refine ⟨x::seen,List.nodup_cons.mpr ⟨new,nd⟩,?_,congrArg Nat.succ sz,?_⟩
      · intro i
        simp only [List.mem_cons,List.mem_append,members]
        grind
      · intro i
        rw [HashMap.getD_insert,back,back,if_neg new]
        simp only [beq_iff_eq,List.mem_cons]
        split <;> grind
    · next miss =>
      have old : x ≠ j → x ∈ domain → x ∈ seen := by
        intro other inside
        by_cases known : x ∈ seen
        · exact known
        · exact (miss ⟨other,inside,by rw [back,if_neg known]; exact fresh x⟩).elim
      refine ⟨seen,nd,?_,sz,back⟩
      intro i
      simp only [List.mem_append,List.mem_singleton]
      grind

structure Registered (roots : List Nat) (needs : Nat → List Nat) (r : Registry) : Prop where
  readers : ∀ i, r.readers i = roots.filter (fun j => decide (i ∈ needs j))
  counts : ∀ j ∈ roots, r.wait.getD j 0 = (needs j).length

private theorem built (domain : HashSet Nat) (nd : roots.Nodup) :
    Registered roots (inputs domain suppliers) (roots.foldl (attach domain suppliers) {}) := by
  rw [← List.reverse_reverse roots] at nd ⊢
  generalize roots.reverse = xs at nd ⊢
  induction xs with
  | nil => constructor <;> simp [Registry.readers]
  | cons j xs ih =>
    rw [List.reverse_cons] at nd ⊢
    obtain ⟨unique,_,disjoint⟩ := List.nodup_append.mp nd
    obtain ⟨previous,counts⟩ := ih unique
    let r := xs.reverse.foldl (attach domain suppliers) {}
    have fresh (i : Nat) : (r.posted.getD i []).head? ≠ some j := by
      intro hit
      have mem : j ∈ r.readers i := List.mem_reverse.mpr (List.mem_of_mem_head? hit)
      rw [previous i] at mem
      exact disjoint j (List.mem_filter.mp mem).1 j List.mem_cons_self rfl
    obtain ⟨seen,nd,found,sz,back⟩ := scan domain j r fresh (suppliers j)
    have same (i : Nat) : i ∈ seen ↔ i ∈ inputs domain suppliers j := by
      simp [found,inputs]
      grind
    have count : seen.length = (inputs domain suppliers j).length := by
      apply List.Perm.length_eq
      rw [List.perm_iff_count]
      intro i
      rw [nd.count,(inputs_nodup ..).count]
      simp only [same]
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    change Registered _ _ (attach domain suppliers r j)
    constructor
    · intro i
      simp only [attach,Registry.readers,back,same,List.filter_append]
      have prev := previous i
      change r.readers i = _ at prev
      rw [← prev]
      by_cases h : i ∈ inputs domain suppliers j <;> simp [h,Registry.readers]
    · intro i mem
      simp only [attach,HashMap.getD_insert,sz,count]
      by_cases eq : j = i
      · simp [eq]
      · rw [if_neg (by simpa using eq)]
        exact counts i ((List.mem_append.mp mem).resolve_right (by simp [Ne.symm eq]))

theorem registered (nd : roots.Nodup) :
    Registered roots (inputs (HashSet.ofList roots) suppliers) (register roots suppliers) :=
  built _ nd

theorem used_iff (nd : roots.Nodup) :
    (register roots suppliers).used src = true ↔ ∃ j ∈ roots, Depends roots suppliers j src := by
  have h : (register roots suppliers).used src = true ↔
      (register roots suppliers).readers src ≠ [] := by simp [Registry.used,Registry.readers]
  rw [h,(registered nd).readers]
  constructor
  · intro live
    obtain ⟨j,incoming⟩ := List.exists_mem_of_ne_nil _ live
    exact ⟨j,by simpa [inputs_iff] using incoming⟩
  · rintro ⟨j,mem,dep⟩ empty
    have hit : j ∈ roots.filter (fun k => decide (src ∈ inputs (HashSet.ofList roots) suppliers k)) :=
      List.mem_filter.mpr ⟨mem,decide_eq_true (inputs_iff.mpr dep)⟩
    rw [empty] at hit
    contradiction

#print axioms registered
#print axioms used_iff
end No.DependencyOrder

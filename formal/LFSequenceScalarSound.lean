import LFSequenceScalar
import LFRelativeSound

/- Each generated body checks at its declared grade. Erased domains
   admit only the constant form. Linear domains require the local. -/
namespace No.LFSequencePlan.Scalar
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature)
open LFRelative (Derives)
open Kernel (Grade)

variable {goal term : Raw} {σ : Signature} {n : Nat} {op : Raw} {q : Grade}

theorem shape_of_accepts (hit : accepts goal term) :
    accepts (.pi .many .nat .nat) term := by
  unfold accepts at hit
  split at hit <;> simp [accepts] at hit ⊢ <;> grind

private theorem primitive (h : op = .add ∨ op = .mul) :
    Derives σ op (.pi .one .nat (.pi .one .nat .nat)) .skip := by
  rcases h with rfl | rfl
  · exact .add
  · exact .mul

theorem accepts_ok (hit : accepts goal term) :
    ∃ u, Derives σ term goal u ∧ Usage.run u [] = some [] := by
  unfold accepts at hit
  split at hit <;> try contradiction
  · rename_i q
    refine ⟨_,.lam (.localVar (q:=q) (a:=.nat) rfl),?_⟩
    cases q <;> first | contradiction | rfl
  · rename_i q n
    refine ⟨_,.lam .numeral,?_⟩
    cases q <;> first | rfl | simp at hit
  · rename_i q f n
    obtain ⟨live,ok,_⟩ := of_decide_eq_true hit
    refine ⟨_,.lam (.app (.app (primitive ok) (.localVar (q:=q) (a:=.nat) rfl)) .numeral),?_⟩
    cases q <;> first | contradiction | rfl
  · rename_i q f n
    obtain ⟨live,ok,_⟩ := of_decide_eq_true hit
    refine ⟨_,.lam (.app (.app (primitive ok) .numeral) (.localVar (q:=q) (a:=.nat) rfl)),?_⟩
    cases q <;> first | contradiction | rfl
  · rename_i q f
    obtain ⟨rfl,ok⟩ := of_decide_eq_true hit
    have input := Derives.localVar (σ:={σ with locals := (.many,.nat)::σ.locals})
      (i:=0) (q:=.many) (a:=.nat) rfl
    exact ⟨_,.lam (.app (.app (primitive ok) input) input),rfl⟩

theorem scope (hit : accepts goal term) (stop : Nat) : LFRelative.InScope stop term := by
  unfold accepts at hit
  split at hit <;> try contradiction
  all_goals simp [LFRelative.InScope,Eliminators.refs] at hit ⊢
  · rcases hit.2.1 with rfl|rfl <;> simp [Eliminators.refs]
  · rcases hit.2.1 with rfl|rfl <;> simp [Eliminators.refs]
  · rcases hit.2 with rfl|rfl <;> simp [Eliminators.refs]

theorem generated {ns : List Nat} (mem : term ∈ terms q ns) :
    accepts (.pi q .nat .nat) term := by
  simp only [terms,List.mem_append,List.mem_flatMap] at mem
  rcases mem with start | ⟨i,_,next⟩
  · split at start
    · contradiction
    simp at start
    subst term
    simp [accepts]; assumption
  split at next <;> try contradiction
  rename_i bound
  cases q <;> simp at next <;> grind [accepts]

theorem bound (q : Grade) (ns : List Nat) : (terms q ns).length ≤ 1+5*ns.length := by
  unfold terms
  rw [List.length_append]
  refine Nat.add_le_add ?_ ?_
  · split <;> simp
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ 5]
    exact Nat.add_le_add (by cases q <;> by_cases small : n < 2^256 <;> simp [small]) ih

theorem repeats_length (q : Grade) :
    (repeats q).length = if q = .many then 2 else 0 := by
  cases q <;> simp [repeats]

theorem repeated (mem : term ∈ repeats q) : accepts (.pi q .nat .nat) term := by
  unfold repeats at mem
  split at mem <;> try contradiction
  simp at mem
  grind [accepts]

#print axioms repeated
#print axioms repeats_length
#print axioms generated
#print axioms bound
#print axioms scope

#print axioms shape_of_accepts
#print axioms accepts_ok
end No.LFSequencePlan.Scalar

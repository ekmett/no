import LFRelativeArithmetic
import LFSequencePreimage

namespace No.LFSequencePlan.Preimage
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry NatRead)
open LFRelative.Sequence (Eval Field Computed)
open Eliminators (Signature)
variable {ds : Array Entry} {start count k n : Nat} {x : Raw} {σ : Signature}

theorem undo_ok {op : Raw} {c y z : Nat} (hit : undo op c y = some z) :
    c < 2^256 ∧ y < 2^256 ∧ ((op = .add ∧ c+z = y) ∨ (op = .mul ∧ c*z = y)) := by
  simp [undo,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨small,ok⟩,hit⟩ := hit
  refine ⟨small,ok,?_⟩
  split at hit <;> try contradiction
  · simp [Option.bind_eq_some_iff] at hit
    exact .inl ⟨rfl,by omega⟩
  · simp [Option.bind_eq_some_iff] at hit
    obtain ⟨⟨_,dvd⟩,rfl⟩ := hit
    exact .inr ⟨rfl,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dvd)⟩

def Input (ds : Array Entry) (start count k n : Nat) :=
  k < count ∧ n < 2^256 ∧ ∃ d, ds[start+k]? = some d ∧ d.ty = .nat

def Read (σ : Signature) (start k n : Nat) :=
  ∃ cost, NatRead σ (.atom (start+3+k)) n cost

-- A literal request contributes no proof of its own. Only reading
-- that literal from the selected history enables each contraction.
theorem inverse_ok {y : Nat} (hit : inverse ds start count x y = some (k,n)) :
    Input ds start count k n ∧ ∀ σ, Read σ start k n → Eval σ x y := by
  induction x,y using inverse.induct with
  | case1 i v =>
    simp [inverse,guard,Option.bind_eq_some_iff,Option.any_eq_true] at hit
    obtain ⟨⟨lo,hi,small⟩,⟨d,atSlot,nat⟩,rfl,rfl⟩ := hit
    refine ⟨⟨by omega,small,d,by rwa [Nat.add_sub_of_le lo],nat⟩,?_⟩
    rintro σ ⟨cost,read⟩
    rw [show start+3+(i-start)=i+3 by omega] at read
    exact .name read
  | case2 op c a y ih =>
    rw [inverse.eq_2] at hit
    obtain ⟨z,step,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨bound,proved⟩ := ih z next
    refine ⟨bound,fun σ h => ?_⟩
    rcases undo_ok step with ⟨sm,lt,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .sum (.literal sm) (proved σ h) lt
    · exact .product (.literal sm) (proved σ h) lt
  | case3 op a c y nonliteral ih =>
    rw [inverse.eq_3 _ _ _ _ _ _ _ nonliteral] at hit
    obtain ⟨z,step,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨bound,proved⟩ := ih z next
    refine ⟨bound,fun σ h => ?_⟩
    rcases undo_ok step with ⟨sm,lt,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rw [Nat.add_comm] at lt ⊢
      exact .sum (proved σ h) (.literal sm) lt
    · rw [Nat.mul_comm] at lt ⊢
      exact .product (proved σ h) (.literal sm) lt
  | case4 t y h i j => rw [inverse.eq_4 _ _ _ _ _ h i j] at hit; contradiction

#print axioms inverse_ok

-- Preserve the field occurrence, including when another input or
-- another proof has the same numeric label.
set_option autoImplicit true in
inductive AtField : Raw → Raw → Raw → Nat → Prop where
  | here {x n} : AtField (.app f x) (.app g (.num n)) x n
  | prior {x n} : AtField f g x n → AtField (.app f u) (.app g v) x n

def Origin (ds : Array Entry) (start count : Nat) (goal actual : Raw) (k n : Nat) :=
  Input ds start count k n ∧
    ∃ x v, AtField goal actual x v ∧ inverse ds start count x v = some (k,n)

theorem fields_ok {goal actual : Raw} {ls : Requests}
    (hit : fields ds start count goal actual = some ls) :
    (∀ p ∈ ls, Origin ds start count goal actual p.1 p.2) ∧
    ∀ σ, (∀ p ∈ ls, Read σ start p.1 p.2) → Computed σ goal actual := by
  induction goal,actual using fields.induct generalizing ls with
  | case1 i j =>
    simp [fields,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨by simp,fun _ _ => .head _⟩
  | case2 f h x g n ih =>
    simp [fields,Option.bind_eq_some_iff] at hit
    obtain ⟨k,v,inv,_,rest,rfl⟩ := hit
    obtain ⟨prior,whole⟩ := ih rest
    obtain ⟨inp,eval⟩ := inverse_ok inv
    constructor
    · rw [List.forall_mem_cons]
      refine ⟨⟨inp,_,_,.here,inv⟩,?_⟩
      intro p mem
      obtain ⟨bound,a,b,pos,derive⟩ := prior p mem
      exact ⟨bound,a,b,.prior pos,derive⟩
    · intro σ live
      obtain ⟨first,tail⟩ := List.forall_mem_cons.mp live
      refine .push (whole σ tail) ?_
      cases eval σ first with
      | sum l r sm => exact .sum l r sm
      | product l r sm => exact .product l r sm
  | case3 f a g b ih =>
    simp [fields,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨rfl,hit⟩ := hit
    obtain ⟨prior,whole⟩ := ih hit
    refine ⟨?_,fun σ live => .push (whole σ live) (.name _)⟩
    intro p mem
    obtain ⟨bound,u,v,pos,derive⟩ := prior p mem
    exact ⟨bound,u,v,.prior pos,derive⟩
  | case4 f a g b ih =>
    simp [fields,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨rfl,sm⟩,hit⟩ := hit
    obtain ⟨prior,whole⟩ := ih hit
    refine ⟨?_,fun σ live => .push (whole σ live) (.literal sm)⟩
    intro p mem
    obtain ⟨bound,u,v,pos,derive⟩ := prior p mem
    exact ⟨bound,u,v,.prior pos,derive⟩
  | case5 x y a b c d =>
    rw [fields.eq_5 _ _ _ _ _ a b c d] at hit; contradiction

theorem claim_ok {goal actual term : Raw} {xs : Alias.Claims}
    (hit : claim ds start count goal actual term = some xs) :
    (∃ j d, term = .atom (j+3) ∧ ds[j]? = some d ∧ d.ty = actual) ∧
    Schema.formed ds ds.size actual ∧
    (∀ p ∈ xs.literals, Origin ds start count goal actual p.1 p.2) ∧
    ∀ σ, (∀ p ∈ xs.literals, Read σ start p.1 p.2) → Computed σ goal actual := by
  unfold claim at hit
  split at hit <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at hit
  obtain ⟨d,decl,eq,typed,ls,hit,_,rfl⟩ := hit
  exact ⟨⟨_,d,rfl,decl,eq⟩,typed,fields_ok hit⟩

#print axioms fields_ok
#print axioms claim_ok
end No.LFSequencePlan.Preimage

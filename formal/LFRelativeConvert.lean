import LFRelativeModelSubst

/- Alias comparison in the indexed model. A motive consumes tokens, so
   each of its formal indices can occur as an argument but cannot be
   called as a family. Check this on the syntax before substitution. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (lift instantiate aliases contract expose)

-- Replacing an index by its token preserves uses in argument position.
private def indexUse (i : Nat) : Raw → Bool
  | .var j => i != j
  | .app f x => indexUse i f && (x == .var i || indexUse i x)
  | .lam b => indexUse (i+1) b
  | _ => true

-- After supplying any prefix of a motive's arguments, the result
-- remains a motive or a plain type. A bare variable at the result
-- must come from outside this chain of index binders.
private def motive (depth : Nat) : Raw → Bool
  | .lam b => indexUse 0 b && motive (depth+1) b
  | .pi .. | .universe => false
  | .var i => decide (depth ≤ i)
  | _ => true

private def safeEval : Raw → Bool
  | .lam b => motive 0 (.lam b)
  | .app f x => safeEval f && safeEval x
  | _ => true

def safeType : Raw → Bool
  | .pi _ a b => safeType a && safeType b
  | .app f x => safeEval f && safeEval x
  | _ => true

private theorem lifted {k i n : Nat} (lo : k ≤ i) (hi : i < k+n) (t : Raw) :
    indexUse i (lift n k t) := by
  induction t generalizing k i with
  | var j =>
    rw [lift]
    split <;> simp only [indexUse,bne_iff_ne] <;> omega
  | app f x hf hx => simp [lift,indexUse,hf lo hi,hx lo hi]
  | lam b ih =>
    rw [lift,indexUse]
    exact ih (by omega) (by omega)
  | _ => rfl

private theorem retained {i d : Nat} (inside : i < d) (x b : Raw)
    (ok : indexUse i b) : indexUse i (instantiate [x] d b) := by
  induction b generalizing d i with
  | var j =>
    rw [instantiate]
    split
    · exact ok
    · exact lifted (Nat.zero_le _) (by simpa using inside) _
  | app f a hf ha =>
    rw [instantiate,indexUse]
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨hf inside left,?_⟩
    rcases Bool.or_eq_true_iff.mp right with eq|used
    · cases beq_iff_eq.mp eq
      simp [instantiate,inside]
    · exact Bool.or_eq_true_iff.mpr (.inr (ha inside used))
  | lam b ih =>
    rw [instantiate,indexUse]
    exact ih (Nat.succ_lt_succ inside) ok
  | _ => rfl

private theorem motive_inst (x b : Raw) (d : Nat) (ok : motive (d+1) b) :
    motive d (instantiate [x] d b) := by
  induction b generalizing d with
  | var i =>
    have ge : d+1 ≤ i := of_decide_eq_true ok
    have dec : i-d = (i-d-1)+1 := by omega
    rw [instantiate,if_neg (by omega),dec]
    simp [Eliminators.read,lift,motive]
  | lam b ih =>
    obtain ⟨use,shape⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨retained (Nat.zero_lt_succ d) x b use,ih _ shape⟩
  | _ => first | rfl | contradiction

variable (M : Model) (ρ : Env M)

private theorem index_value (x : Value M) (newer : Env M) (t : Raw)
    (ok : indexUse newer.length t) :
    eval M (newer ++ x::ρ) t = eval M (newer ++ point (x []).1::ρ) t := by
  induction t generalizing newer with
  | var i =>
    have neq := bne_iff_ne.mp (show newer.length != i from ok)
    by_cases lt : i < newer.length
    · simp [eval,List.getElem?_append_left lt]
    have le : newer.length ≤ i := by omega
    simp only [eval,List.getElem?_append_right le]
    cases h : i-newer.length with
    | zero => omega
    | succ n => rfl
  | app f a hf ha =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rw [eval,eval,hf _ left]
    rcases Bool.or_eq_true_iff.mp right with eq|used
    · cases beq_iff_eq.mp eq
      simp [eval,point]
    · rw [ha _ used]
  | lam b ih =>
    funext args
    cases args with
    | nil => rfl
    | cons y ys => exact congrFun (ih (point y::newer) ok) ys
  | _ => rfl

private def ready : Raw → Bool
  | .lam b => motive 0 (.lam b)
  | _ => true

private theorem beta (f x : Raw) (ok : ready f) :
    eval M ρ (contract f x) = eval M ρ (.app f x) ∧
    Plain (contract f x) ∧ ready (contract f x) := by
  cases f with
  | lam b =>
    obtain ⟨use,shape⟩ := Bool.and_eq_true_iff.mp ok
    have body := motive_inst x b 0 shape
    rw [contract,eval_subst]
    refine ⟨index_value M ρ (eval M ρ x) [] b use,?_⟩
    generalize instantiate [x] 0 b = t at *
    cases t <;> first | exact ⟨rfl,rfl⟩ | exact ⟨rfl,body⟩ | contradiction
  | _ => exact ⟨rfl,rfl,rfl⟩

private theorem exposed_atom (i : Nat) :
    aliases primitive 1 (.atom i) = if i = 1 then voidBody else .atom i := by
  by_cases h : i = 1 <;> simp [aliases,expose,Eliminators.spine,primitive,h,Eliminators.apps]

private theorem eval_aliases (t : Raw) (ok : safeEval t) :
    eval M ρ (aliases primitive 1 t) = eval M ρ t ∧ ready (aliases primitive 1 t) := by
  induction t with
  | atom i =>
    rw [exposed_atom]
    split
    · subst i
      exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  | app f x hf hx =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨func,use⟩ := hf left
    obtain ⟨arg,_⟩ := hx right
    rw [aliases]
    obtain ⟨step,_,safe⟩ := beta M ρ _ (aliases primitive 1 x) use
    exact ⟨step.trans (by rw [eval,eval,func,arg]),safe⟩
  | lam b => exact ⟨rfl,ok⟩
  | _ => exact ⟨rfl,rfl⟩

private theorem atomic (t : Raw) (v : Value M) (plain : Plain t) :
    Member M ρ t v ↔ (eval M ρ t []).2 (v []).1 := by
  cases t <;> first | rfl | contradiction

theorem member_aliases (t : Raw) (v : Value M) (ok : safeType t) :
    Member M ρ (aliases primitive 1 t) v ↔ Member M ρ t v := by
  induction t generalizing ρ v with
  | atom i =>
    rw [exposed_atom]
    split
    · subst i
      exact iff_of_false (member_voidBody M ρ v) (member_void M ρ v)
    · rfl
  | pi q a b ha hb =>
    obtain ⟨domain,body⟩ := Bool.and_eq_true_iff.mp ok
    rw [aliases,Member,Member]
    apply forall_congr'
    intro x
    rw [ha ρ x domain]
    exact imp_congr_right fun _ => exists_congr fun y => hb (x::ρ) y body
  | app f x =>
    have same := (eval_aliases M ρ (.app f x) ok).1
    have head := (eval_aliases M ρ f (Bool.and_eq_true_iff.mp ok).1).2
    have plain := (beta M ρ _ (aliases primitive 1 x) head).2.1
    rw [atomic M ρ _ v (by rw [aliases]; exact plain),same]
    rfl
  | _ => rfl

-- Two adjacent beta steps specialize a motive at a nominal index
-- and a widened natural. The checker must also compare the argument
-- against the specialized domain before accepting the result.
#guard Id.run do
  let kind := Raw.pi .many (.atom 3) (.pi .many intTy .universe)
  let atPoint := fun p => Raw.app (.app p (.atom 4)) (.app widen (.atom 6))
  let expected := atPoint (.atom 5)
  let use := Raw.pi .zero kind (.pi .one (atPoint (.var 0)) (atPoint (.var 1)))
  let src : Source := ⟨[⟨"tag",.universe,[]⟩,⟨"chosen",.atom 3,[]⟩,
    ⟨"row",kind,["arrow","arrow"]⟩,⟨"depth",.nat,[]⟩,
    ⟨"relay",use,["pi","arrow","arrow","arrow"]⟩,
    ⟨"item",expected,[]⟩],"goal",expected,[]⟩
  let family := Raw.lam (.lam (.app (.app (.atom 5) (.var 1)) (.var 0)))
  let term := Raw.app (.app (.atom 7) family) (.atom 8)
  return (src.prefixAt 4).formed use == some .object &&
    src.signature.formed expected == some .object &&
    ((src.signature.check expected term).bind (Usage.run · [])) == some [] &&
    (src.signature.check voidTy term).isNone &&
    safeType (atPoint family) && decide (src.signature.agrees (atPoint family) expected) &&
    safeType (.pi .zero .universe (.pi .one voidTy (.app (.lam (.var 2)) (.var 0)))) &&
    !safeType (.app (.lam (.app (.var 0) (.num 0))) (.atom 5)) &&
    !safeType (.app (.lam (.var 0)) .nat)

#print axioms member_aliases
end No.LFRelative

import IndexedUsage

/- First-order natural helpers live in a lexical prefix. Family slots
   keep their original source indices. Formal parameters immediately
   follow the prefix in application order. -/
namespace No.LocalNatural
open Index

-- Check the unfolded tree, including repeated occurrences of a shared
-- argument. Stop descending when either bound runs out.
def charge : Nat → Nat → Ix → Option Nat
  | 0, _, _ | _, 0, _ => none
  | _+1, n+1, .lit _ | _+1, n+1, .var _ => some n
  | d+1, n+1, .add a b | d+1, n+1, .mul a b => do
    let left ← charge d n a
    charge d left b

def nodes : Ix → Nat
  | .lit _ | .var _ => 1
  | .add x y | .mul x y => 1 + nodes x + nodes y

def height : Ix → Nat
  | .lit _ | .var _ => 1
  | .add x y | .mul x y => 1 + max (height x) (height y)

theorem charged {x : Ix} {d n left} (ok : charge d n x = some left) :
    nodes x + left = n ∧ height x ≤ d := by
  induction x generalizing d n left with
  | lit | var =>
    cases d <;> cases n <;> simp [charge,nodes,height] at ok ⊢ <;> omega
  | add a b l r | mul a b l r =>
    cases d <;> cases n <;> try contradiction
    obtain ⟨_,first,next⟩ := Option.bind_eq_some_iff.mp ok
    have := l first
    have := r next
    simp only [nodes,height]
    omega

structure Template where
  captured : Nat
  arity : Nat
  body : Ix
  inside : body.fits (captured + arity)
  bounded : (charge 256 32768 body).isSome

def define (captured arity : Nat) (body : Ix) : Option Template :=
  if ok : (charge 256 32768 body).isSome ∧ body.fits (captured + arity) then
    some ⟨captured,arity,body,ok.2,ok.1⟩
  else none

theorem defined {captured arity x f} (ok : define captured arity x = some f) :
    f.captured = captured ∧ f.arity = arity ∧ f.body = x ∧
    x.fits (captured+arity) ∧ nodes x ≤ 32768 ∧ height x ≤ 256 := by
  unfold define at ok
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨_,paid⟩ := Option.isSome_iff_exists.mp valid.1
  have ⟨cost,depth⟩ := charged paid
  cases ok
  exact ⟨rfl,rfl,rfl,valid.2,by omega,depth⟩

-- A caller may have introduced more binders. Earlier captures never
-- move to these slots, even if the new spelling hides an old name.
def subst (f : Template) (args : List Ix) (i : Nat) : Ix :=
  if i < f.captured then .var i else args[i-f.captured]?.getD (.lit 0)

def apply (f : Template) (width : Nat) (args : List Ix) : Option Ix := do
  guard (f.captured ≤ width ∧ args.length = f.arity ∧ args.all (Ix.fits width))
  let term := Index.replace (subst f args) f.body
  let _ ← charge 256 32768 term
  return term

def environment (f : Template) (ρ : Env) (args : List Ix) (i : Nat) : Nat :=
  if i < f.captured then ρ i else (args.map (Index.eval ρ))[i-f.captured]?.getD 0

theorem captured {f : Template} (ρ : Env) (args : List Ix) {i : Nat} (h : i < f.captured) :
    environment f ρ args i = ρ i := if_pos h

theorem argument (f : Template) (ρ : Env) {args : List Ix} {i : Nat} {x : Ix}
    (h : args[i]? = some x) :
    environment f ρ args (f.captured+i) = Index.eval ρ x := by
  rw [environment,if_neg (by omega),Nat.add_sub_cancel_left,List.getElem?_map,h]
  rfl

theorem applied {f : Template} {width args x} (ok : apply f width args = some x) :
    f.captured ≤ width ∧ args.length = f.arity ∧ x.fits width ∧
    nodes x ≤ 32768 ∧ height x ≤ 256 ∧
    ∀ ρ, Index.eval ρ x = Index.eval (environment f ρ args) f.body := by
  simp [apply,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨capture,count,typed⟩,⟨left,paid⟩,rfl⟩ := ok
  have safe : ∀ i, i < f.captured + f.arity → (subst f args i).fits width := by
    intro i bound
    unfold subst
    split
    · exact decide_eq_true (by omega : i < width)
    · have lt : i - f.captured < args.length := by omega
      rw [List.getElem?_eq_getElem lt]
      exact typed _ (List.getElem_mem lt)
  have fits (body : Ix) (scope : body.fits (f.captured+f.arity)) :
      (Index.replace (subst f args) body).fits width := by
    induction body with
    | var i => exact safe _ (of_decide_eq_true scope)
    | lit => rfl
    | add a b l r | mul a b l r =>
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp scope
      exact Bool.and_eq_true_iff.mpr ⟨l x,r y⟩
  have ⟨spent,depth⟩ := charged paid
  refine ⟨capture,count,fits _ f.inside,by omega,depth,?_⟩
  intro ρ
  rw [Index.eval_replace]
  congr 1
  funext i
  simp only [Function.comp_apply,subst,environment,List.getElem?_map]
  split
  · rfl
  · cases args[i-f.captured]? <;> rfl

#print axioms charged
#print axioms defined
#print axioms captured
#print axioms argument
#print axioms applied
end No.LocalNatural

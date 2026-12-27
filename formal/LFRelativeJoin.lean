import LFRelativeBounds
import CaseConversion

/- Compare open LF types with their original de Bruijn indices. Each
   head reduction is metered independently of the structural depth.
   Only proofs contain the common reduct, so comparing the two sides
   never builds a tree of all their unfolded definitions. -/
namespace No.LFRelative.Conversion
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Forward Prefix Signature)
open EventText (Join)

private abbrev Test (p : Prefix) :=
  (x y : Raw) → (fuel : Nat) → Option {n : Nat // n ≤ fuel ∧ Join p x y}

variable {p : Prefix}

private theorem retreat {a b x y : Raw}
    (ax : Forward p a x) (by' : Forward p b y) (meet : Join p x y) : Join p a b := by
  obtain ⟨z,l,r⟩ := meet
  exact ⟨z,.trans ax l,.trans by' r⟩

private theorem both {a b x y : Raw} (fx : Raw → Raw → Raw)
    (map : ∀ {a b x y}, Forward p a b → Forward p x y → Forward p (fx a x) (fx b y))
    (h : Join p a b) (g : Join p x y) : Join p (fx a x) (fx b y) := by
  obtain ⟨c,u,v⟩ := h
  obtain ⟨d,l,r⟩ := g
  exact ⟨fx c d,map u l,map v r⟩

private def descend (test : Test p) : Test p
  | .app f x,.app g y,fuel => do
    let ⟨n,a,heads⟩ ← test f g fuel
    let ⟨m,b,args⟩ ← test x y n
    return ⟨m,Nat.le_trans b a,both .app Forward.app heads args⟩
  | .pi q a b,.pi r x y,fuel => do
    if same : q = r then
      let ⟨n,c,dom⟩ ← test a x fuel
      let ⟨m,d,cod⟩ ← test b y n
      return ⟨m,Nat.le_trans d c,by subst r; exact both (.pi q) Forward.pi dom cod⟩
    failure
  | .lam x,.lam y,fuel => do
    let ⟨n,a,bodies⟩ ← test x y fuel
    return ⟨n,a,by obtain ⟨z,l,r⟩ := bodies; exact ⟨.lam z,.lam l,.lam r⟩⟩
  | _,_,_ => none

private abbrev Step (p : Prefix) (t : Raw) (fuel : Nat) :=
  Option {z : Option Raw × Nat // z.2 ≤ fuel ∧ ∀ u, z.1 = some u → Forward p t u}

-- The caller prepays the current tree. Follow only the function or
-- projected operand, rebuilding its context around one directed step.
-- Charge any beta substitution before constructing its copies.
private def step (p : Prefix) : (t : Raw) → (fuel : Nat) → Step p t fuel
  | .atom i,fuel => some ⟨(p.body i,fuel),Nat.le_refl _,fun _ h => .delta h⟩
  | .app (.lam body) x,fuel => do
    let ⟨(u,n),le,eq⟩ ← Meter.subst [x] body fuel
    return ⟨(some u,n),le,fun _ hit => by cases hit; cases Option.some.inj eq; exact .beta⟩
  | .app f x,fuel => do
    let ⟨(out,n),le,next⟩ ← step p f fuel
    return ⟨(out.map (.app · x),n),le,fun _ hit => by
      obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact .app (next v found) .refl⟩
  | .proj true (.pair x _),fuel => some ⟨(some x,fuel),Nat.le_refl _,fun _ hit => by
      cases hit; exact .left⟩
  | .proj false (.pair _ y),fuel => some ⟨(some y,fuel),Nat.le_refl _,fun _ hit => by
      cases hit; exact .right⟩
  | .proj side t,fuel => do
    let ⟨(out,n),le,next⟩ ← step p t fuel
    return ⟨(out.map (.proj side),n),le,fun _ hit => by
      obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact .proj (next v found)⟩
  | _,fuel => some ⟨(none,fuel),Nat.le_refl _,fun _ hit => by contradiction⟩

-- Instantiating a dependent type can leave projections in its
-- indices. A projection can expose another pair or a function.
-- Rescan each result under the remaining allowance.
def indexHead (σ : Signature) (_once : σ.fuel = 1) (t : Raw) (fuel : Nat) :
    Option {z : Raw × Nat // z.2 ≤ fuel ∧ Forward σ.env t z.1} :=
  go σ.env t fuel Signature.revealLimit t fuel (Nat.le_refl _) .refl
where
  go (p : Prefix) (start : Raw) (initial : Nat) :
      Nat → (u : Raw) → (n : Nat) → n ≤ initial → Forward p start u →
        Option {z : Raw × Nat // z.2 ≤ initial ∧ Forward p start z.1}
    | 0,_,_,_,_ => none
    | rounds+1,u,n,le,path => do
      let ⟨m,scan⟩ ← Meter.reserve u n
      let ⟨(out,k),cost,done⟩ ← step p u m
      have paid := Nat.le_trans cost (Nat.le_trans (Nat.le_of_lt scan) le)
      match out with
      | none => return ⟨(u,k),paid,path⟩
      | some v => go p start initial rounds v k paid (.trans path (done v rfl))

open EventText.CoreReduct (dimensions)

-- Even when the scan stops on an irreducible head, the comparison
-- paid for its input before traversing the function/projection spine.
private theorem charged {start t : Raw} {initial rounds n : Nat}
    {le : n ≤ initial} {path : Forward p start t} {z}
    (hit : indexHead.go p start initial rounds t n le path = some z) :
    z.val.2 < n ∧ z.val.2 + 2*(dimensions t).1 ≤ n := by
  induction rounds generalizing t n with
  | zero => contradiction
  | succ rounds ih =>
    rw [indexHead.go] at hit
    obtain ⟨⟨m,scan⟩,read,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨⟨out,k⟩,cost,done⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    have size := ((Meter.reserve_cost ..).2 read).1
    dsimp only at cost size
    cases out with
    | none => cases rest; dsimp only; omega
    | some v =>
      have := (ih rest).1
      omega

theorem indexHead_ok {σ : Signature} {once : σ.fuel = 1} {t u : Raw} {fuel n : Nat}
    (hit : (indexHead σ once t fuel).map Subtype.val = some (u,n)) :
    Forward σ.env t u ∧ n < fuel ∧ n + 2*(dimensions t).1 ≤ fuel := by
  obtain ⟨⟨_,_,proof⟩,read,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨proof,charged read⟩

#print axioms indexHead
#print axioms indexHead_ok

-- An exact subtree is already a common reduct. Otherwise expose just
-- the two heads, and pass the residual budget to their children.
def meet (σ : Signature) (once : σ.fuel = 1) : Nat → Test σ.env
  | 0,_,_,_ => none
  | depth+1,x,y,fuel => do
    let ⟨i,first⟩ ← Meter.reserve x fuel
    let ⟨j,second⟩ ← Meter.reserve y i
    have spent := Nat.le_of_lt (Nat.lt_trans second first)
    if same : x = y then
      return ⟨j,spent,by subst y; exact ⟨x,.refl,.refl⟩⟩
    let ⟨(a,n),le,ax⟩ ← indexHead σ once x j
    let ⟨(b,m),bound,by'⟩ ← indexHead σ once y n
    let ⟨k,leftCost⟩ ← Meter.reserve a m
    let ⟨l,rightCost⟩ ← Meter.reserve b k
    have paid : l ≤ fuel := Nat.le_trans (Nat.le_of_lt (Nat.lt_trans rightCost leftCost))
      (Nat.le_trans bound (Nat.le_trans le spent))
    if same : a = b then
      return ⟨l,paid,by subst b; exact ⟨a,ax,by'⟩⟩
    let ⟨left,less,joined⟩ ← descend (meet σ once depth) a b l
    return ⟨left,Nat.le_trans less paid,retreat ax by' joined⟩


-- Compare beneath a binder and in an operand. Neither the depth nor
-- the allowance is replenished for a nested comparison.
#guard Id.run do
  let σ := arrayPrefix #[] 0
  let x := Raw.lam (.app (.var 0) voidTy)
  let y := Raw.lam (.app (.var 0) voidBody)
  let some rest := meet σ rfl 3 x y 1024 | return false
  let spent := 1024 - rest.val
  return (meet σ rfl 2 x y 1024).isNone && (meet σ rfl 3 x y spent).isSome &&
    (meet σ rfl 3 x y (spent-1)).isNone

-- Either orientation of a dependent comparison can expose a
-- projection. A projection in function position may reveal beta.
#guard Id.run do
  let σ := arrayPrefix #[] 0
  let x := Raw.var 0
  let y := Raw.var 1
  let family := Raw.app (.var 2)
  let choose := Raw.proj false (.proj true (.pair (.pair y x) y))
  let applied := Raw.app (.proj true (.pair (.lam (.var 0)) (.var 3))) x
  let some rest := meet σ rfl 2 (family choose) (family x) 1024 | return false
  let spent := 1024 - rest.val
  return (meet σ rfl 2 (family x) (family choose) spent).isSome &&
    (meet σ rfl 2 (family choose) (family x) (spent-1)).isNone &&
    (meet σ rfl 2 (family choose) (family y) 1024).isNone &&
    (meet σ rfl 2 (family applied) (family x) 1024).isSome &&
    (meet σ rfl 2 (family (.proj false y)) (family y) 1024).isNone

#print axioms meet
end No.LFRelative.Conversion

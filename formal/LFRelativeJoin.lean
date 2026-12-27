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
    let ⟨(a,n),le,ax⟩ ← Meter.head σ once x j
    let ⟨(b,m),bound,by'⟩ ← Meter.head σ once y n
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
#print axioms meet
end No.LFRelative.Conversion

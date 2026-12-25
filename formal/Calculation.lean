import SignedSource

/- Arithmetic in a query can refer to a hidden input or to a variable
   which also occurs directly in the answer. A signed output can accept
   either sort. A natural output imposes a condition on every operand. -/
namespace No.SignedText

inductive Calc where
  | var (i : Nat)
  | lit (z : Int) (natural : Bool)
  | widen (x : Calc)
  | bin (op : Op) (forceInt : Bool) (x y : Calc)
  deriving DecidableEq

namespace Calc

-- An explicit cast can surround a direct variable, literal or calculation.
def inner : Calc → Calc
  | .widen t => t
  | x => x

def cast : Calc → Bool
  | .widen _ => true
  | _ => false

-- Keep the explicit operator choice. In particular, infix subtraction
-- can have a natural sort even when its mathematical result is negative.
def operand : Calc → (Nat → Bool) → Operand
  | .var i, f => .arg i (f i)
  | .lit z n, _ => .lit z n
  | .widen x, f => .widen (x.operand f)
  | .bin op forceInt x y, f =>
    let l := x.operand f
    let r := y.operand f
    let n := !forceInt && l.natural && r.natural
    .bin op n (l.promote n) (r.promote n)

theorem erase (x : Calc) (f g : Nat → Bool) : (x.operand f).erase = (x.operand g).erase := by
  induction x <;> simp_all [operand,Operand.erase]

-- The caller checks variable scope. Repeated occurrences read the same
-- original coordinate, just as in the erased integer expression.
def run : Calc → (Nat → Bool) → Array Int → Option (Int × Bool)
  | .var i, f, a => some (a[i]?.getD 0, f i)
  | .lit z n, _, _ => some (z,n)
  | .widen x, f, a => do
    let (z,n) ← x.run f a
    guard (n = true ∧ 0 ≤ z)
    return (z,false)
  | .bin op forceInt x y, f, a => do
    let (l,m) ← x.run f a
    let (r,n) ← y.run f a
    return (op.eval l r,!forceInt && m && n)

def require : Calc → Bool → Option (List Nat)
  | .var i, want => some (if want then [i] else [])
  | .lit _ n, want => if want && !n then none else some []
  | .widen x, want => if want then none else x.require true
  | .bin _ forceInt x y, want => do
    guard (¬ (want = true ∧ forceInt = true))
    return (← x.require want) ++ (← y.require want)

def variables : Calc → List Nat
  | .var i => [i]
  | .lit .. => []
  | .widen t => t.variables
  | .bin _ _ x y => x.variables ++ y.variables

-- Only variables used in arithmetic are supplied in the hidden row.
-- A direct variable, with or without a cast, is already in the claim.
def computedVars (x : Calc) : List Nat :=
  match x.inner with
  | .bin .. => x.variables
  | _ => []

def supported (count : Nat) (x : Calc) : Prop :=
  (∃ n ids, x.require n = some ids) ∧ ∀ i ∈ x.computedVars, i < count

-- Explicit of_nat additionally checks the value of its immediate
-- operand, even if it occurs in a larger expression of signed sort.
def casts : Calc → List Calc
  | .widen x => x :: x.casts
  | .bin _ _ x y => x.casts ++ y.casts
  | _ => []

variable {x : Calc} {f : Nat → Bool} {a : Array Int} {z : Int} {n : Bool}

theorem run_value (ok : x.run f a = some (z,n)) :
    z = (x.operand f).erase.eval a ∧ n = (x.operand f).natural := by
  induction x generalizing z n with
  | var i => cases ok; exact ⟨rfl,rfl⟩
  | lit t m => cases ok; exact ⟨rfl,rfl⟩
  | widen x ih =>
    rw [run] at ok
    obtain ⟨⟨v,m⟩,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,pair⟩ := Option.bind_eq_some_iff.mp rest
    cases pair
    exact ⟨(ih hit).1,rfl⟩
  | bin op s x y l r =>
    rw [run] at ok
    obtain ⟨⟨u,i⟩,left,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨v,j⟩,right,both⟩ := Option.bind_eq_some_iff.mp rest
    cases both
    obtain ⟨rfl,rfl⟩ := l left
    obtain ⟨rfl,rfl⟩ := r right
    simp only [operand,Operand.erase,Operand.erase_promote,Expr.eval,Operand.natural,and_self]

private def admits (x : Calc) (w : Bool) (f : Nat → Bool) (a : Array Int) :=
  ∃ n, x.run f a = some ((x.operand f).erase.eval a,n) ∧ (w = true → n = true)

private theorem widen_ok (x : Calc) :
    admits (.widen x) false f a ↔ admits x true f a ∧ 0 ≤ (x.operand f).erase.eval a := by
  cases h : x.run f a with
  | none => simp [admits,run,h]
  | some pair =>
    obtain ⟨u,m⟩ := pair
    have ⟨value,_⟩ := run_value h
    simp [admits,run,operand,Operand.erase,h,value,guard,Option.bind_eq_some_iff]

private theorem bin_ok (x y : Calc) (op : Op) (s w : Bool) (can : ¬ (w = true ∧ s = true)) :
    admits (.bin op s x y) w f a ↔ admits x w f a ∧ admits y w f a := by
  cases l : x.run f a with
  | none => simp [admits,run,l]
  | some left =>
    cases r : y.run f a with
    | none => simp [admits,run,l,r]
    | some right =>
      obtain ⟨u,m⟩ := left
      obtain ⟨v,n⟩ := right
      have ⟨hx,_⟩ := run_value l
      have ⟨hy,_⟩ := run_value r
      cases w <;> simp_all [admits,run,operand,Operand.erase,Expr.eval]

theorem correct {x : Calc} {wantNat : Bool} {ids : List Nat} (req : x.require wantNat = some ids)
    (natural : Nat → Bool) (a : Array Int) :
    (∃ n, x.run natural a = some ((x.operand natural).erase.eval a,n) ∧
      (wantNat = true → n = true)) ↔
    (∀ i ∈ ids, natural i = true) ∧ (∀ c ∈ x.casts, 0 ≤ (c.operand natural).erase.eval a) := by
  change admits x wantNat natural a ↔ _
  induction x generalizing ids wantNat with
  | var i =>
    cases req
    cases wantNat <;> simp [admits,operand,run,casts,Operand.erase,Expr.eval]
  | lit z m =>
    cases wantNat <;> cases m <;> cases req <;>
      simp [admits,operand,run,casts,Operand.erase,Expr.eval]
  | widen x ih =>
    cases wantNat with
    | true => contradiction
    | false =>
      rw [widen_ok,ih req,casts,List.forall_mem_cons]
      grind
  | bin op s x y l r =>
    rw [require] at req
    obtain ⟨_,can,pair⟩ := Option.bind_eq_some_iff.mp req
    obtain ⟨js,hx,more⟩ := Option.bind_eq_some_iff.mp pair
    obtain ⟨ks,hy,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [bin_ok x y op s _ (by simpa [guard] using can),l hx,r hy,casts]
    simp only [List.forall_mem_append]
    grind

-- The same slot is used directly and under a cast. A nonnegative
-- result still cannot excuse a negative intermediate at of_nat.
#guard
  let x := var 0
  let term := bin .add false x (widen (bin .sub false x (.lit 2 true)))
  term.require false == some [0] &&
    term.run (fun _ => true) #[3] == some (4,false) &&
    (term.run (fun _ => true) #[1]).isNone &&
    (term.run (fun _ => false) #[2]).isNone

-- Explicit signed zero has the same integer value as natural zero.
-- Neither a natural demand nor an explicit cast can narrow its sort.
#guard
  let z := lit 0 false
  (z.require true).isNone && ((widen z).run (fun _ => true) #[]).isNone &&
    (bin .mul false z (.lit 2 true)).run (fun _ => true) #[] == some (0,false)

#print axioms erase
#print axioms run_value
#print axioms correct
end Calc
end No.SignedText

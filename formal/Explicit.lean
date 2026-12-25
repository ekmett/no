import Lexical

/- Bidirectional reconstruction over explicit, unsimplified syntax.
   Scope indices count type and term binders together. The checker
   consumes explicit annotations and never accepts a type as an object. -/
namespace No.Explicit
open No.Core
open No.Kernel (Grade)

inductive Raw where
  | universe | nat | lt | ne | add | mul | decide
  | var (i : Nat)
  | atom (i : Nat)
  | num (n : Nat)
  | pi (q : Grade) (dom body : Raw)
  | lam (b : Raw)
  | app (f x : Raw)
  | ann (a x : Raw)
  | both (a b : Raw)
  | pair (x y : Raw)
  | proj (left : Bool) (t : Raw)
  | inj (left : Bool) (x : Raw)
  | cases (s l r : Raw)
  | neg (a : Raw)
  | cut (x n : Raw)
  | counter (x n : Raw)
  | unpack (s h : Raw)
  deriving DecidableEq

-- none marks a type variable. Entering a type scope weakens the
-- types of all outer objects, leaving their term indices unchanged.
abbrev Ctx := List (Option Ty)
def under (cs : Ctx) := none :: cs.map (Option.map raiseTy)
def typeCount (cs : Ctx) := cs.countP Option.isNone

-- Ground arithmetic is permitted in the erased indices of comparisons.
-- No argument of a live application is reduced by this reader.
def numeral : Raw → Option Nat
  | .num n => some n
  | .app (.app .add x) y => return (← numeral x) + (← numeral y)
  | .app (.app .mul x) y => return (← numeral x) * (← numeral y)
  | _ => failure

def readTy (cs : Ctx) : Raw → Option Ty
  | .nat => some .nat
  | .atom i => some (.atom (typeCount cs + i))
  | .var i => do
    guard (cs[i]? = some none)
    return .atom (typeCount (cs.take i))
  | .pi .zero .universe b => return .allTy (← readTy (under cs) b)
  | .pi q a b => do
    let dom ← readTy cs a
    return .arr dom (← readTy (some dom::cs) b) q
  | .neg a => return .neg (← readTy cs a)
  | .both a b => return .both (← readTy cs a) (← readTy cs b)
  | .app (.app .lt x) y => return .lt (← numeral x) (← numeral y)
  | .app (.app .ne x) y => return .ne (← numeral x) (← numeral y)
  | _ => none

structure Checked where
  ty : Ty
  term : Evidence

-- Repeated instantiation can expand a compact syntax graph. Stop
-- counting at the traversal limit rather than traversing an oversized
-- type before rejecting it.
def within : Nat → List Ty → Bool
  | _, [] => true
  | 0, _::_ => false
  | n+1, a::rest =>
    match a with
    | .arr x y _ | .both x y => within n (x::y::rest)
    | .neg x | .allTy x => within n (x::rest)
    | _ => within n rest

def fit (want : Option Ty) (actual : Ty) (t : Evidence) : Option Checked := do
  let some expected := want | return ⟨actual,t⟩
  if actual = expected then return ⟨expected,t⟩
  guard (Conv actual expected)
  return ⟨expected,.convert actual t⟩

def expose (c : Checked) := fit (some (nf c.ty)) c.ty c.term

private def sumView : Ty → Option (Ty × Ty)
  | .neg (.both a b) => some (flip a,flip b)
  | _ => none

def infer (cs : Ctx) (want : Option Ty) : Raw → Option Checked
  | .var i => do
    let some a ← cs[i]? | failure
    fit want a (.var ((cs.take i).countP Option.isSome))
  | .num n => fit want .nat (.num n)
  | .decide => return ⟨← want,.decide⟩
  | .ann a x => do
    let goal ← readTy cs a
    let t ← infer cs (some goal) x
    fit want goal t.term
  | .lam body => do
    let a := nf (← want)
    match a with
    | .allTy b => fit want a (.introTy (← infer (under cs) (some b) body).term)
    | .arr dom b _ => fit want a (.lam (← infer (some dom::cs) (some b) body).term)
    | _ => failure
  | .app f x => do
    let fnTerm ← expose (← infer cs none f)
    match fnTerm.ty with
    | .allTy b =>
      let arg ← readTy cs x
      let result := inst b arg
      guard (within 32768 [result])
      fit want result (.elimTy b arg fnTerm.term)
    | .arr a b q =>
      let arg ← infer cs (some a) x
      fit want b (.app q a fnTerm.term arg.term)
    | _ => failure
  | .pair x y => do
    if let some a := want then
      let .both l r := nf a | failure
      let u ← infer cs (some l) x
      let v ← infer cs (some r) y
      fit want (.both l r) (.pair u.term v.term)
    else
      let u ← infer cs none x
      let v ← infer cs none y
      return ⟨.both u.ty v.ty,.pair u.term v.term⟩
  | .proj left x => do
    let p ← expose (← infer cs none x)
    let .both l r := p.ty | failure
    if left then fit want l (.fst r p.term) else fit want r (.snd l p.term)
  | .inj left x => do
    let goal ← want
    let (l,r) ← sumView (nf goal)
    let v ← infer cs (some (if left then l else r)) x
    fit want (either l r) (if left then .inl v.term else .inr v.term)
  | .cases s l r => do
    let goal ← want
    let z ← infer cs none s
    let (a,b) ← sumView (nf z.ty)
    let p ← fit (some (either a b)) z.ty z.term
    let f ← infer cs (some (.arr a goal)) l
    let g ← infer cs (some (.arr b goal)) r
    return ⟨goal,.cases a b p.term f.term g.term⟩
  | .cut x n => do
    let a ← infer cs none x
    let b ← infer cs (some (.neg a.ty)) n
    fit want .void (.cut a.ty a.term b.term)
  | .counter x n => do
    let goal := nf (← want)
    match goal with
    | .neg (.allTy b) =>
      let a ← readTy cs x
      let instanceTy := inst b a
      guard (within 32768 [instanceTy])
      let h ← infer cs (some (.neg instanceTy)) n
      fit want goal (.hide a h.term)
    | .neg (.arr a b _) =>
      let t ← infer cs (some a) x
      let h ← infer cs (some (.neg b)) n
      fit want goal (.counter t.term h.term)
    | _ => failure
  | .unpack s h => do
    let goal ← want
    let p ← expose (← infer cs none s)
    match p.ty with
    | .neg (.allTy b) =>
      let handler ← infer cs (some (.allTy (.arr (.neg b) (raiseTy goal)))) h
      return ⟨goal,.openTy b p.term handler.term⟩
    | .neg (.arr a b q) =>
      let handler ← infer cs (some (.arr a (.arr (.neg b) goal) q)) h
      return ⟨goal,.unpack q a b p.term handler.term⟩
    | _ => failure
  | _ => none

-- Independent readback against raw syntax. Removing conversion steps
-- and type ascriptions must preserve every term node. Check erased type
-- applications too, and translate each proof index back to the mixed
-- lexical telescope. Only binder sorts matter during readback.
def clean : Evidence → Evidence
  | .convert _ e => clean e
  | e => e

def corresponds (cs : Ctx) : Raw → Evidence → Bool
  | .ann _ t, e => corresponds cs t e
  | .var i, e =>
    match clean e with
    | .var j => (cs[i]?.join.isSome) &&
        i == Levels.reindex (cs.map (Option.map fun _ => Grade.many)) j
    | _ => false
  | .num n, e =>
    match clean e with
    | .num m => n == m
    | _ => false
  | .decide, e => match clean e with | .decide => true | _ => false
  | .lam b, e =>
    match clean e with
    | .introTy t => corresponds (none::cs) b t
    | .lam t => corresponds (some .nat::cs) b t
    | _ => false
  | .app f x, e =>
    match clean e with
    | .elimTy _ a t => corresponds cs f t && decide (readTy cs x = some a)
    | .app _ _ t u => corresponds cs f t && corresponds cs x u
    | _ => false
  | .pair x y, e =>
    match clean e with
    | .pair t u => corresponds cs x t && corresponds cs y u
    | _ => false
  | .proj l x, e =>
    match clean e with
    | .fst _ t => l && corresponds cs x t
    | .snd _ t => !l && corresponds cs x t
    | _ => false
  | .inj l x, e =>
    match clean e with
    | .inl t => l && corresponds cs x t
    | .inr t => !l && corresponds cs x t
    | _ => false
  | .cases s l r, e =>
    match clean e with
    | .cases _ _ t u v => corresponds cs s t && corresponds cs l u && corresponds cs r v
    | _ => false
  | .counter x n, e =>
    match clean e with
    | .hide a t => decide (readTy cs x = some a) && corresponds cs n t
    | .counter t u => corresponds cs x t && corresponds cs n u
    | _ => false
  | .unpack p h, e =>
    match clean e with
    | .unpack _ _ _ t u | .openTy _ t u => corresponds cs p t && corresponds cs h u
    | _ => false
  | .cut x n, e =>
    match clean e with
    | .cut _ t u => corresponds cs x t && corresponds cs n u
    | _ => false
  | _, _ => false


def verify (a t : Raw) : Option Checked := do
  let goal ← readTy [] a
  let e ← infer [] (some goal) t
  guard (corresponds [] t e.term && Levels.accepts goal e.term)
  return ⟨goal,e.term⟩

theorem sound {a t c} (ok : verify a t = some c) :
    readTy [] a = some c.ty ∧ corresponds [] t c.term = true ∧
      Has [] (erase c.term) c.ty ∧
      Quantitative.verify [] [] c.ty c.term [] = some [] := by
  cases read : readTy [] a with
  | none => simp [verify,read] at ok
  | some goal =>
    cases got : infer [] (some goal) t with
    | none => simp [verify,read,got] at ok
    | some e =>
      cases matched : corresponds [] t e.term with
      | false => simp [verify,read,got,matched,guard] at ok; contradiction
      | true =>
       cases h : Levels.accepts goal e.term with
       | false => simp [verify,read,got,matched,h,guard] at ok; contradiction
       | true =>
        simp [verify,read,got,matched,h,guard] at ok
        subst c
        have closed := h
        rw [Levels.accepts_eq] at closed
        exact ⟨rfl,matched,Levels.derives h,of_decide_eq_true closed⟩

#print axioms sound
end No.Explicit

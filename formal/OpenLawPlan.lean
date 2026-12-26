import OpenLawCatalog
import ChoiceTape

/- One ordinal per varying result component. The tape's bounds and
   complements apply to each row independently. No product of ordinal
   ranges is needed to describe the caller family. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open EventText.CoreReduct (dimensions)
open Index.Dimensions (Dim join)

inductive Menu where
  | fixed (t : Raw)
  | row (xs : List Raw) (varies : 2 ≤ xs.length) (distinct : xs.Nodup)
  | both (l r : Menu)

namespace Menu

def bases : Menu → List Nat
  | .fixed _ => []
  | .row xs .. => [xs.length]
  | .both l r => l.bases ++ r.bases

def Allows : Menu → Raw → Prop
  | .fixed x,t => t = x
  | .row xs ..,t => t ∈ xs
  | .both l r,.pair x y => l.Allows x ∧ r.Allows y
  | _,_ => False

def positions : Menu → Raw → Option (List Nat)
  | .fixed x,t => if t = x then some [] else none
  | .row xs ..,t => return [← xs.idxOf? t]
  | .both l r,.pair x y => return (← l.positions x) ++ (← r.positions y)
  | _,_ => none

def consume : Menu → List Nat → Option (Raw × List Nat)
  | .fixed t,js => some (t,js)
  | .row xs ..,j::js => return (← xs[j]?,js)
  | .both l r,js => do
    let (x,rest) ← l.consume js
    let (y,tail) ← r.consume rest
    return (.pair x y,tail)
  | _,_ => none

-- Every member has to fit, including all the branches of a pair.
def maximum (terms : List Raw) : Dim :=
  terms.foldl (fun d t =>
    let v := dimensions t
    (max d.1 v.1,max d.2 v.2)) (0,0)

def bound : Menu → Dim
  | .fixed t => dimensions t
  | .row xs .. => maximum xs
  | .both l r => join l.bound r.bound

end Menu

variable {q : Request} {s : Service q}

def Catalog.menu {a : Raw} (c : Catalog s a) : Menu :=
  match h : c.terms with
  | [] => False.elim (c.nonempty h)
  | [x] => .fixed x
  | x::y::ys => .row (x::y::ys) (by simp) (h ▸ c.distinct)

abbrev Supplier (s : Service q) :=
  (a : Raw) → (fuel : Nat) → Option {out : Catalog s a × Nat // out.2 ≤ fuel}

-- Retain source order through the whole tree, even when an unconstrained
-- subtree contains several independent components.
def schedule (provide : Supplier s) : Nat → Need → Raw → Nat → Option (Menu × Nat)
  | 0,_,_,_ | _,_,_,0 => none
  | _+1,.fixed t,_,fuel+1 => some (.fixed t,fuel)
  | d+1,.free,.both a b,fuel+1 => do
    let (l,left) ← schedule provide d .free a fuel
    let (r,rest) ← schedule provide d .free b left
    return (.both l r,rest)
  | d+1,.both n m,.both a b,fuel+1 => do
    let (l,left) ← schedule provide d n a fuel
    let (r,rest) ← schedule provide d m b left
    return (.both l r,rest)
  | _+1,.free,a,fuel+1 => do
    let ⟨(c,left),_⟩ ← provide a fuel
    return (c.menu,left)
  | _,_,_,_ => none

variable {src : EventText.ModuleSource.Source}

structure Recipe (c : Constraints src) where
  menu : Menu
  left : Nat
  origin : ∃ supply : Supplier c.frame,
    schedule supply 256 c.need c.frame.result Eliminators.Signature.revealLimit = some (menu,left)
  bounded : menu.bound.1 + c.frame.binders.length ≤ 32768 ∧
    menu.bound.2 + c.frame.binders.length ≤ 256

def plan (c : Constraints src) (provide : Supplier c.frame) : Option (Recipe c) := do
  let ⟨(m,left),ok⟩ ← (schedule provide 256 c.need c.frame.result Eliminators.Signature.revealLimit).attach
  let limit := m.bound
  if h : limit.1 + c.frame.binders.length ≤ 32768 ∧ limit.2 + c.frame.binders.length ≤ 256 then
    return ⟨m,left,⟨provide,ok⟩,h⟩
  failure

#print axioms Menu.positions
#print axioms Menu.consume
#print axioms plan
end No.OpenLaw

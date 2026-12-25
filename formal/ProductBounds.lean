import AffineProduct
import ScalarPropagation

/- A signed pair of unit affine factors is determined, up to an
   overall sign and operand order, by its two roots and their zeros.
   Intersect all observations before trying to invert the product. -/
namespace No.ProductBounds
open AffineView

structure Axis where
  root : Nat
  zero : Int
  deriving DecidableEq, Hashable

def Axis.view (a : Axis) : View := ⟨false,-a.zero⟩

abbrev Key := Axis × Axis
abbrev Fact := Key × Domain

def value (k : Key) (a : Assignment) :=
  k.1.view.eval (a k.1.root) * k.2.view.eval (a k.2.root)

def holds (a : Assignment) (p : Fact) := p.2.allows (value p.1 a)

private def before (x y : Axis) :=
  decide (x.root < y.root ∨ x.root = y.root ∧ x.zero ≤ y.zero)

def observe (i j : Nat) (l r : View) (d : Domain) : Fact :=
  let x : Axis := ⟨i,l.inverse.eval 0⟩
  let y : Axis := ⟨j,r.inverse.eval 0⟩
  (if before x y then (x,y) else (y,x),d.pull ⟨l.reflected != r.reflected,0⟩)

private theorem product_value (i j : Nat) (l r : View) (a : Assignment) :
    let x : Axis := ⟨i,l.inverse.eval 0⟩
    let y : Axis := ⟨j,r.inverse.eval 0⟩
    (View.mk (l.reflected != r.reflected) 0).eval (value (x,y) a) = l.eval (a i) * r.eval (a j) := by
  cases hl : l.reflected <;> cases hr : r.reflected <;>
    simp [value,Axis.view,View.eval,View.inverse,hl,hr] <;> grind

theorem observed_value (i j : Nat) (l r : View) (d : Domain) (a : Assignment) :
    (View.mk (l.reflected != r.reflected) 0).eval (value (observe i j l r d).1 a) =
      l.eval (a i) * r.eval (a j) := by
  simp only [observe]
  split
  · rw [product_value]
  · have swap (x y : Axis) : value (y,x) a = value (x,y) a := Int.mul_comm ..
    rw [swap,product_value]

theorem observe_iff (i j : Nat) (l r : View) (d : Domain) (a : Assignment) :
    holds a (observe i j l r d) ↔ d.allows (l.eval (a i) * r.eval (a j)) := by
  change (d.pull ⟨l.reflected != r.reflected,0⟩).allows (value (observe i j l r d).1 a) ↔ _
  rw [Domain.transport,observed_value]

-- Reverse the comparison for a reflected product, then shift the
-- second factor by the transported slope of the compared input.
def aligned (i j : Nat) (l r p v : View) (less neg : Bool) : Fact :=
  let (s,d) := Window.shifted l r (p.inverse.comp v) less neg (!p.reflected)
  observe i j l s d

theorem aligned_ok {a : Assignment} {i j l r p v less neg}
    (h : Window.relates less neg true
      (View.eval p (View.eval l (a i) * View.eval r (a j)) - View.eval v (a i))) :
    holds a (aligned i j l r p v less neg) := by
  simp only [aligned,observe_iff]
  exact Window.shifted_ok _ _ _ _ _ _ _ _ (Window.pull_comparison h)

private abbrev Table := Std.HashMap Key Domain
private def atKey (s : Table) (k : Key) : Domain := s[k]?.getD ⟨none,none,[]⟩
private def insert (s : Table) (p : Fact) :=
  s.insert p.1 (ScalarBounds.meet (atKey s p.1) p.2)

-- Share one observation per signed root pair and pair of zeros between
-- the secant sweep and the individual product inverses.
def collect (ps : List Fact) : List Fact := (ps.foldl insert ∅).toList

theorem collect_ok {a : Assignment} {ps : List Fact} (ok : ∀ p ∈ ps, holds a p)
    {p} (hit : p ∈ collect ps) : holds a p := by
  obtain ⟨k,d⟩ := p
  have run (xs : List Fact) (s : Table) (init : ∀ j, (atKey s j).allows (value j a))
      (good : ∀ p ∈ xs, holds a p) :
      ∀ j, (atKey (xs.foldl insert s) j).allows (value j a) := by
    induction xs generalizing s with
    | nil => exact init
    | cons p xs ih =>
      obtain ⟨valid,tail⟩ := List.forall_mem_cons.mp good
      apply ih _ _ tail
      intro j
      simp only [atKey,insert,Std.HashMap.getElem?_insert]
      split
      · next h =>
        obtain rfl := beq_iff_eq.mp h
        exact ScalarBounds.meet_ok (init _) valid
      · exact init _
  have found := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit
  simpa only [atKey,found,Option.getD_some] using
    run ps ∅ (by simp [atKey,Domain.allows]) ok k

private def extract (box : Nat → Domain) (p : Fact) :=
  let ((x,y),d) := p
  if x.root = y.root then [(x.root,Window.product x.view y.view d)]
  else
    let (l,r) := Window.apart x.view y.view d (box x.root) (box y.root)
    [(x.root,l),(y.root,r)]

def derive (box : Nat → Domain) (ps : List Fact) := ps.flatMap (extract box)

theorem derive_ok {a : Assignment} {box : Nat → Domain} {ps : List Fact}
    (seed : ∀ j, (box j).allows (a j)) (ok : ∀ p ∈ ps, holds a p)
    {i w} (hit : (i,w) ∈ derive box ps) : Window.allows w (a i) := by
  obtain ⟨⟨⟨x,y⟩,d⟩,mem,yes⟩ := List.mem_flatMap.mp hit
  have valid := ok _ mem
  simp only [holds,value] at valid
  simp only [extract] at yes
  split at yes
  · next h =>
    simp at yes
    obtain ⟨rfl,rfl⟩ := yes
    rw [← h] at valid
    rw [Window.product_iff]
    exact ⟨valid.1,valid.2.1⟩
  · have bounds := Window.apart_ok _ _ _ (seed _) (seed _) valid
    simp at yes
    rcases yes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bounds.1
    · exact bounds.2

#print axioms observe_iff
#print axioms aligned_ok
#print axioms collect_ok
#print axioms derive_ok
end No.ProductBounds

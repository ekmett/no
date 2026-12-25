import AffineProjection
import ScalarBounds

/- Same-root comparisons after the ordinary solver has already selected
   a finite coordinate. Repeated and reflected ports keep their original
   meanings. Intersecting the selected stream cannot change the order of
   surviving assignments. -/
namespace No.AffineView

-- The exact preimage under doubling uses inward rounding on both
-- endpoints. Only even holes have a preimage.
def Domain.half (d : Domain) : Domain :=
  let bounds := (ScalarBounds.inverse .mul false ⟨d.low,d.high,[]⟩
    ⟨some 2,some 2,[]⟩ .unrestricted).2
  { bounds with excluded := d.excluded.filterMap fun k =>
      if k % 2 = 0 then some (k / 2) else none }

theorem Domain.half_iff (d : Domain) (x : Int) :
    d.half.allows x ↔ d.allows (2*x) := by
  have holes : x ∈ d.half.excluded ↔ 2*x ∈ d.excluded := by
    simp only [half,List.mem_filterMap]
    constructor
    · rintro ⟨k,mem,h⟩
      split at h <;> try contradiction
      have eq := Option.some.inj h
      rwa [show 2*x = k by omega]
    · intro mem
      exact ⟨_,mem,by rw [if_pos (by omega)]; congr; omega⟩
  simp only [allows,← and_assoc,holes]
  exact and_congr (ScalarBounds.inverse_scale 2 x d.low d.high) Iff.rfl

-- The original addresses need not coincide. The allowed domain of
-- left minus right encodes the comparison with zero, including a hole
-- at zero for disequality.
structure Comparison where
  left : Nat
  right : Nat
  difference : Domain

namespace Comparison

-- Strict order uses the adjacent integer endpoint. Swapping ports
-- gives the two reverse comparisons without changing the wire names.
def lower : Domain := ⟨none,some (-1),[]⟩
def atMost : Domain := ⟨none,some 0,[]⟩
def different : Domain := ⟨none,none,[0]⟩

theorem operators (a b : Int) :
    (lower.allows (a-b) ↔ a < b) ∧
    (atMost.allows (a-b) ↔ a ≤ b) ∧
    (different.allows (a-b) ↔ a ≠ b) := by
  simp [lower,atMost,different,Domain.allows]
  omega

def holds (c : Comparison) (a : Assignment) :=
  c.difference.allows (a c.left - a c.right)

def accepts (d : Domain) (z : Int) : Bool :=
  d.low.all (· ≤ z) && d.high.all (z ≤ ·) && !d.excluded.contains z

theorem accepts_iff (d : Domain) (z : Int) : accepts d z ↔ d.allows z := by
  cases l : d.low <;> cases h : d.high <;>
    simp [accepts,Domain.allows,l,h,and_assoc]

def rejected : Domain := ⟨some 1,some 0,[]⟩

def cut (d : Domain) (f g : View) : Domain :=
  if f.reflected == g.reflected then
    if accepts d (f.offset - g.offset) then .unrestricted else rejected
  else
    let k := (f.inverse.comp g).offset
    let delta : View := ⟨f.reflected, if f.reflected then k else -k⟩
    (d.pull delta).half

theorem cut_iff (d : Domain) (f g : View) (r : Int) :
    (cut d f g).allows r ↔ d.allows (f.eval r - g.eval r) := by
  unfold cut
  split
  · next parallel =>
    have eq : f.eval r - g.eval r = f.offset - g.offset := by
      simp [View.eval,beq_iff_eq.mp parallel]
      split <;> omega
    rw [eq]
    split
    · next admitted => exact iff_of_true (Domain.full _) ((accepts_iff ..).mp admitted)
    · next denied =>
      exact iff_of_false (by simp [rejected,Domain.allows]; omega)
        (fun h => denied ((accepts_iff ..).mpr h))
  · next opposite =>
    have flip : (f.inverse.comp g).reflected = true := by
      cases a : f.reflected <;> cases b : g.reflected <;>
        simp [a,b,View.comp,View.inverse] at opposite ⊢
    rw [Domain.half_iff,Domain.transport,View.comparison_delta]
    apply iff_of_eq
    congr 1
    simp [View.eval,flip]
    split <;> omega

-- On an odd numerator strict and inclusive tests agree. This is the
-- quotient-and-remainder branch used by Domain::compare_twice.
def threshold (strict flipped : Bool) (k x : Int) : Prop :=
  let q := k / 2
  if k % 2 = 0 then
    if flipped then (if strict then q < x else q ≤ x)
    else (if strict then x < q else x ≤ q)
  else if flipped then q < x else x ≤ q

theorem compare_twice (f g : View) (opposite : f.reflected ≠ g.reflected) (r : Int) :
    let k := (f.inverse.comp g).offset
    ((cut lower f g).allows r ↔ threshold true f.reflected k r) ∧
    ((cut atMost f g).allows r ↔ threshold false f.reflected k r) ∧
    ((cut different f g).allows r ↔ k % 2 ≠ 0 ∨ r ≠ k / 2) := by
  have flip : (f.inverse.comp g).reflected = true := by
    cases a : f.reflected <;> cases b : g.reflected <;>
      simp [a,b,View.comp,View.inverse] at opposite ⊢
  simp only [cut_iff,View.comparison_delta,flip]
  by_cases even : (f.inverse.comp g).offset % 2 = 0 <;>
    cases left : f.reflected <;>
    simp [lower,atMost,different,Domain.allows,threshold,even] <;> omega

abbrev Table := Nat → Domain

def narrow (f : Forest) (t : Table) (c : Comparison) : Table := fun i =>
  if f.root c.left = i ∧ f.root c.right = i then
    (t i).intersect (cut c.difference (f.view c.left) (f.view c.right))
  else t i

def testAt (f : Forest) (i : Nat) (r : Int) (c : Comparison) : Prop :=
  f.root c.left = i → f.root c.right = i →
    c.difference.allows ((f.view c.left).eval r - (f.view c.right).eval r)

theorem at_root (f : Forest) (gs : List Comparison) (t : Table) (i : Nat) (r : Int) :
    (gs.foldl (narrow f) t i).allows r ↔
      (t i).allows r ∧ ∀ g ∈ gs, testAt f i r g := by
  induction gs generalizing t with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons,ih,List.forall_mem_cons]
    simp only [narrow,testAt]
    split
    · rw [Domain.intersect_iff,cut_iff]
      grind
    · grind

theorem all_roots (f : Forest) (gs : List Comparison) (t : Table) (r : Assignment) :
    (∀ i, (gs.foldl (narrow f) t i).allows (r i)) ↔
      (∀ i, (t i).allows (r i)) ∧
        ∀ g ∈ gs, f.root g.left = f.root g.right → g.holds (f.lift r) := by
  simp only [at_root,testAt,holds,Forest.lift]
  constructor
  · intro hit
    refine ⟨fun i => (hit i).1,?_⟩
    intro g hg same
    rw [same]
    exact (hit _).2 g hg same rfl
  · rintro ⟨prior,valid⟩ i
    refine ⟨prior i,?_⟩
    rintro g hg l r'
    simpa only [l,r'] using valid g hg (l.trans r'.symm)

def tests (f : Forest) (i : Nat) (r : Int) (c : Comparison) : Bool :=
  if f.root c.left = i ∧ f.root c.right = i then
    accepts c.difference ((f.view c.left).eval r - (f.view c.right).eval r)
  else true

private theorem tests_iff (f i r c) : tests f i r c ↔ testAt f i r c := by
  unfold tests testAt
  split
  · rw [accepts_iff]; grind
  · grind

-- Label identity, multiplicity and traversal order are untouched.
-- Even a reflected selected coordinate reads the domain through
-- the inverse of its own view.
theorem ordered (f : Forest) (gs : List Comparison) (t : Table)
    (id : Nat) (values : α → Int) (labels : List α) :
    let root := f.root id
    let view := f.view id
    let actual := ((gs.foldl (narrow f) t) root).image view
    let prior := (t root).image view
    labels.filter (fun a => accepts actual (values a)) =
      (labels.filter (fun a => accepts prior (values a))).filter fun a =>
        gs.all (tests f root (view.inverse.eval (values a))) := by
  dsimp only
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [accepts_iff,Domain.image_iff,at_root,Bool.and_eq_true,List.all_eq_true,tests_iff]
  exact and_comm

#print axioms Domain.half_iff
#print axioms operators
#print axioms cut_iff
#print axioms compare_twice
#print axioms all_roots
#print axioms ordered

end Comparison
end No.AffineView

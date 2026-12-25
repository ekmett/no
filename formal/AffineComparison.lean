import AffineProjection
import ScalarBounds

/- Signed comparisons in ordinary search. Repeated and reflected ports
   keep their original meanings. A signed gap can refute an unbounded
   branch. When search has selected a finite coordinate, intersecting
   its stream preserves the order of surviving assignments. -/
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

-- Keep both original ports until their projections are known. Multiple
-- comparisons can constrain the same signed gap without either coordinate
-- having a finite domain. The Boolean distinguishes r + s from r - s.
structure Gap where
  left : Nat
  right : Nat
  sum : Bool
  deriving DecidableEq

def gapValue (k : Gap) (a : Assignment) : Int :=
  a k.left - (if k.sum then -a k.right else a k.right)

-- The implementation subtracts once, avoiding a temporary negated
-- offset in the pool.
def relative (f g : View) : View :=
  ⟨f.reflected != g.reflected,
   if f.reflected then f.offset - g.offset else g.offset - f.offset⟩

theorem relative_eq (f g : View) : relative f g = f.inverse.comp g := by
  cases sign : f.reflected <;> simp [relative,View.inverse,View.comp,View.eval,sign] <;> omega

def oriented (f : Forest) (i j : Nat) (swapped : Bool) (d : Domain) : Gap × Domain :=
  let left := f.view i
  let h := relative left (f.view j)
  let rev := swapped != left.reflected
  (⟨f.root i, f.root j, h.reflected⟩, d.pull ⟨rev, if rev then h.offset else -h.offset⟩)

theorem oriented_iff (f : Forest) (i j : Nat) (swapped : Bool) (d : Domain) (r : Assignment) :
    let g := oriented f i j swapped d
    let delta := f.lift r i - f.lift r j
    g.2.allows (gapValue g.1 r) ↔ d.allows (if swapped then -delta else delta) := by
  simp only [oriented,relative_eq,gapValue,Forest.lift,Domain.transport,View.comparison_delta]
  apply iff_of_eq
  congr 1
  cases swapped <;> cases (f.view i).reflected <;>
    simp [View.eval] <;> omega

def pair (f : Forest) (c : Comparison) : Gap × Domain :=
  if f.root c.left ≤ f.root c.right then oriented f c.left c.right false c.difference
  else oriented f c.right c.left true c.difference

theorem pair_iff (f : Forest) (c : Comparison) (r : Assignment) :
    (pair f c).2.allows (gapValue (pair f c).1 r) ↔ c.holds (f.lift r) := by
  unfold pair holds
  split
  · exact oriented_iff ..
  · simpa [Int.neg_sub] using oriented_iff f c.right c.left true c.difference r

def addPair (f : Forest) (t : Gap → Domain) (c : Comparison) : Gap → Domain := fun k =>
  if (pair f c).1 = k then (t k).intersect (pair f c).2 else t k

-- The keys can be checked independently. Any one crossed interval or
-- forbidden singleton therefore rejects every assignment at once.
theorem all_pairs (f : Forest) (cs : List Comparison) (t : Gap → Domain) (r : Assignment) :
    (∀ k, (cs.foldl (addPair f) t k).allows (gapValue k r)) ↔
      (∀ k, (t k).allows (gapValue k r)) ∧ ∀ c ∈ cs, c.holds (f.lift r) := by
  induction cs generalizing t with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,ih,List.forall_mem_cons,← and_assoc]
    refine and_congr ?_ Iff.rfl
    simp only [addPair,← pair_iff]
    constructor
    · intro hit
      refine ⟨fun k => ?_,?_⟩
      · specialize hit k
        split at hit
        · exact (Domain.intersect_iff ..).mp hit |>.1
        · exact hit
      · specialize hit (pair f c).1
        rw [if_pos rfl,Domain.intersect_iff] at hit
        exact hit.2
    · rintro ⟨prior,ok⟩ k
      split
      · next same =>
        subst k
        exact (Domain.intersect_iff ..).mpr ⟨prior _,ok⟩
      · exact prior _

-- Search checks just the endpoints and an excluded singleton. It
-- never needs to enumerate the possible values of a signed gap.
def blocked (d : Domain) : Bool :=
  d.low.any fun lo => d.high.any fun hi =>
    decide (hi < lo) || (lo == hi && d.excluded.contains lo)

theorem conflict (f : Forest) (cs : List Comparison) (k : Gap)
    (bad : blocked (cs.foldl (addPair f) (fun _ => .unrestricted) k)) :
    ¬∃ r, ∀ c ∈ cs, c.holds (f.lift r) := by
  rintro ⟨r,ok⟩
  have good := (all_pairs f cs (fun _ => .unrestricted) r).mpr ⟨fun _ => Domain.full _,ok⟩ k
  suffices ∀ (d : Domain) x, d.allows x → blocked d → False from this _ _ good bad
  rintro ⟨lo,hi,xs⟩ x
  cases lo <;> cases hi <;> simp [Domain.allows,blocked] <;> grind

-- The inexpensive screen reads only root IDs and reflection parity.
-- Any blocked key must have received bounds in both directions. A
-- disequality cannot provide either one.
def hasBound (d : Domain) (upper : Bool) : Bool :=
  (if upper then d.high else d.low).isSome

def flipped (f : Forest) (c : Comparison) : Bool :=
  if f.root c.left ≤ f.root c.right then (f.view c.left).reflected
  else !(f.view c.right).reflected

theorem bound_pair (f : Forest) (c : Comparison) (up : Bool) :
    hasBound (pair f c).2 up = hasBound c.difference (up != flipped f c) := by
  have pull (d : Domain) (v : View) :
      hasBound (d.pull v) up = hasBound d (up != v.reflected) := by
    cases up <;> cases sign : v.reflected <;> simp [Domain.pull,hasBound,sign]
  unfold pair flipped
  split <;> simp [oriented,pull]

private theorem bound_at (f : Forest) (k : Gap) (cs : List Comparison)
    (t : Gap → Domain) (up : Bool) :
    hasBound (cs.foldl (addPair f) t k) up = true ↔ hasBound (t k) up = true ∨
      ∃ c ∈ cs, (pair f c).1 = k ∧ hasBound c.difference (up != flipped f c) := by
  have merge (op : Int → Int → Int) (l r : Option Int) :
      (Option.merge op l r).isSome = (l.isSome || r.isSome) := by cases l <;> cases r <;> rfl
  have both (l r : Domain) :
      hasBound (l.intersect r) up = true ↔ hasBound l up = true ∨ hasBound r up = true := by
    cases up <;> simp [hasBound,Domain.intersect,merge]
  induction cs generalizing t with
  | nil => simp
  | cons c cs ih =>
    refine (ih (addPair f t c)).trans ?_
    simp only [List.mem_cons,addPair]
    split
    · rw [both,bound_pair]
      grind
    · grind

theorem directions (f : Forest) (k : Gap) (cs : List Comparison)
    (bad : blocked (cs.foldl (addPair f) (fun _ => .unrestricted) k)) (up : Bool) :
    ∃ c ∈ cs, (pair f c).1 = k ∧ hasBound c.difference (up != flipped f c) := by
  have bound (d : Domain) (h : blocked d) : hasBound d up := by
    cases lo : d.low <;> cases hi : d.high <;> cases up <;>
      simp_all [blocked,hasBound]
  have hit := (bound_at f k cs (fun _ => .unrestricted) up).mp (bound _ bad)
  exact hit.resolve_left (by cases up <;> decide)

#print axioms Domain.half_iff
#print axioms operators
#print axioms cut_iff
#print axioms compare_twice
#print axioms all_roots
#print axioms ordered
#print axioms relative_eq
#print axioms all_pairs
#print axioms directions
#print axioms conflict

end Comparison
end No.AffineView

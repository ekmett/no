import Std

/- Exact signed views in the solver. An edge labelled f from a variable
   to a parent means variable = f(parent). We model a forest by the
   results of find, independently of array layout or compression. -/
namespace No.AffineView

structure View where
  reflected : Bool
  offset : Int

def View.eval (f : View) (r : Int) : Int :=
  if f.reflected then f.offset - r else r + f.offset

def View.inverse (f : View) : View :=
  ⟨f.reflected, if f.reflected then f.offset else -f.offset⟩

def View.comp (f g : View) : View :=
  ⟨f.reflected != g.reflected, f.eval g.offset⟩

@[simp] theorem View.comp_eval (f g : View) (r : Int) :
    (f.comp g).eval r = f.eval (g.eval r) := by
  cases hf : f.reflected <;> cases hg : g.reflected <;> simp [comp,eval,hf,hg] <;> omega

theorem View.comp_assoc (a b c : View) : (a.comp b).comp c = a.comp (b.comp c) := by
  have eq : ((a.comp b).comp c).reflected = (a.comp (b.comp c)).reflected := by
    cases ha : a.reflected <;> cases hb : b.reflected <;> cases hc : c.reflected <;>
      simp [View.comp,ha,hb,hc]
  have law := congr (congrArg View.mk eq) (View.comp_eval a b c.offset)
  exact law

def View.identity : View := ⟨false,0⟩

theorem View.comp_left (v : View) : View.identity.comp v = v := by
  cases v with
  | mk b n => cases b <;> simp [View.identity,View.comp,View.eval]

theorem View.comp_right (v : View) : v.comp View.identity = v := by
  cases v with
  | mk b n => cases b <;> simp [View.identity,View.comp,View.eval]

@[simp] theorem View.cancel (f : View) (r : Int) : f.inverse.eval (f.eval r) = r := by
  cases h : f.reflected <;> simp [inverse,eval,h] <;> omega

@[simp] theorem View.undo (f : View) (r : Int) : f.eval (f.inverse.eval r) = r := by
  cases h : f.reflected <;> simp [inverse,eval,h] <;> omega

theorem View.inv_eq (f : View) (x y : Int) : f.inverse.eval x = y ↔ x = f.eval y :=
  ⟨fun h => by rw [← h, undo], fun h => by rw [h, cancel]⟩

-- When d takes the old root to the new one, observers use its inverse.
def relocate (d : View) (read : Int → α) : Int → α := read ∘ d.inverse.eval

theorem observe (d : View) (read : Int → α) (old : Int) :
    relocate d read (d.eval old) = read old := by simp [relocate]

theorem relocate_comp (f g : View) (read : Int → α) :
    relocate (f.comp g) read = relocate f (relocate g read) := by
  funext x
  have eq : (f.comp g).inverse.eval x = g.inverse.eval (f.inverse.eval x) := by
    rw [View.inv_eq]
    simp
  simp [relocate,eq]

-- A missing endpoint is unbounded. In particular, a natural's lower
-- bound is the explicit constraint 0 ≤ x, including after translation.
structure Domain where
  low : Option Int
  high : Option Int
  excluded : List Int

def Domain.allows (d : Domain) (x : Int) :=
  (∀ l ∈ d.low, l ≤ x) ∧ (∀ h ∈ d.high, x ≤ h) ∧ x ∉ d.excluded

def Domain.pull (d : Domain) (f : View) : Domain :=
  let move := f.inverse.eval
  ⟨(if f.reflected then d.high else d.low).map move,
   (if f.reflected then d.low else d.high).map move, d.excluded.map move⟩

theorem Domain.transport (d : Domain) (f : View) (r : Int) :
    (d.pull f).allows r ↔ d.allows (f.eval r) := by
  have holes : r ∈ d.excluded.map f.inverse.eval ↔ f.eval r ∈ d.excluded := by
    simp [List.mem_map, View.inv_eq]
  simp only [allows,pull,holes]
  cases d with
  | mk low high excluded =>
    cases reflected : f.reflected <;> cases low <;> cases high <;>
      simp [View.inverse,View.eval,reflected] <;> grind

-- The induced equation at two roots. Either orientation of the union
-- has the same meaning. At one root this becomes a fixed-point test.
def edge (x h y : View) := (x.inverse.comp h).comp y

theorem connect (x h y : View) (a b : Int) :
    x.eval a = h.eval (y.eval b) ↔ a = (edge x h y).eval b := by
  rw [edge, View.comp_eval, View.comp_eval, eq_comm (a := a), View.inv_eq, eq_comm (a := x.eval a)]

theorem flip_edge (d : View) (a b : Int) :
    a = d.eval b ↔ b = d.inverse.eval a := by rw [eq_comm (a := b), View.inv_eq]

def View.fixed (d : View) (r : Int) :=
  if d.reflected then d.offset % 2 = 0 ∧ r = d.offset / 2 else d.offset = 0

theorem View.fixed_iff (d : View) (r : Int) : d.fixed r ↔ r = d.eval r := by
  unfold fixed eval
  split <;> omega

abbrev Assignment := Nat → Int

structure Equation where
  x : Nat
  y : Nat
  view : View

def Equation.holds (e : Equation) (a : Assignment) :=
  a e.x = e.view.eval (a e.y)

def Equation.orient (e : Equation) (reverse : Bool) :=
  if reverse then Equation.mk e.y e.x e.view.inverse else e

theorem Equation.orient_iff (e : Equation) (reverse : Bool) (a : Assignment) :
    (e.orient reverse).holds a ↔ e.holds a := by
  cases reverse
  · rfl
  · exact (flip_edge ..).symm

-- An assignment of representatives determines all original coordinates.
-- Cycle constraints that fixed a root must follow it through later merges.
structure Forest where
  root : Nat → Nat
  view : Nat → View
  cycles : Assignment → Prop

def Forest.lift (f : Forest) (r : Assignment) : Assignment :=
  fun i => (f.view i).eval (r (f.root i))

-- The coordinates outside the representatives play no part in the
-- reconstructed assignment. Each surviving coordinate is recoverable.
theorem Forest.same_roots (f : Forest) (r s : Assignment) :
    f.lift r = f.lift s ↔ ∀ i, r (f.root i) = s (f.root i) := by
  constructor
  · intro h i
    have eq := congrArg (f.view i).inverse.eval (congrFun h i)
    simpa only [lift, View.cancel] using eq
  · intro h
    funext i
    exact congrArg (f.view i).eval (h i)

def Forest.edgeAt (f : Forest) (e : Equation) : Equation :=
  ⟨f.root e.x, f.root e.y, edge (f.view e.x) e.view (f.view e.y)⟩

theorem Forest.edge_iff (f : Forest) (e : Equation) (r : Assignment) :
    (f.edgeAt e).holds r ↔ e.holds (f.lift r) :=
  (connect ..).symm

-- Extend to the old roots by reinstating the eliminated coordinate.
def Equation.extend (e : Equation) (r : Assignment) : Assignment :=
  fun i => if i = e.x then e.view.eval (r e.y) else r i

def Forest.attach (f : Forest) (e : Equation) : Forest where
  root i := if f.root i = e.x then e.y else f.root i
  view i := if f.root i = e.x then (f.view i).comp e.view else f.view i
  cycles r := f.cycles (e.extend r)

theorem Forest.attach_lift (f : Forest) (e : Equation) (r : Assignment) :
    (f.attach e).lift r = f.lift (e.extend r) := by
  funext i
  simp [attach, lift, Equation.extend]
  split <;> simp

def Forest.join (f : Forest) (e : Equation) : Forest :=
  if e.x = e.y then
    { f with cycles := fun r => f.cycles r ∧ e.view.fixed (r e.x) }
  else f.attach e

theorem Forest.join_iff (f : Forest) (e : Equation) (w : Assignment) :
    (∃ r, (f.join e).cycles r ∧ (f.join e).lift r = w) ↔
      ∃ r, f.cycles r ∧ f.lift r = w ∧ e.holds r := by
  unfold join
  split
  · rename_i same
    simp only [Equation.holds, View.fixed_iff, same]
    exact exists_congr fun _ => ⟨fun ⟨⟨h,e⟩,q⟩ => ⟨h,q,e⟩, fun ⟨h,q,e⟩ => ⟨⟨h,e⟩,q⟩⟩
  · rename_i distinct
    constructor
    · rintro ⟨r, ok, rfl⟩
      exact ⟨e.extend r, ok, (attach_lift ..).symm, by
        simp [Equation.holds, Equation.extend, Ne.symm distinct]⟩
    · rintro ⟨r, ok, rfl, eq⟩
      have ext : e.extend r = r := by
        funext i
        unfold Equation.extend
        split
        · rename_i h; rw [h]; exact eq.symm
        · rfl
      exact ⟨r, show f.cycles (e.extend r) from ext.symm ▸ ok, by rw [attach_lift, ext]⟩

-- Either endpoint may become the new root. This handles any union-by-size
-- choices, including ties, without a size or ordering assumption.
def Forest.add (f : Forest) (e : Equation) (reverse : Bool) :=
  f.join ((f.edgeAt e).orient reverse)

def Forest.represents (f : Forest) (w : Assignment) :=
  ∃ r, f.cycles r ∧ f.lift r = w

theorem Forest.add_iff (f : Forest) (e : Equation) (reverse : Bool) (w : Assignment) :
    (f.add e reverse).represents w ↔ f.represents w ∧ e.holds w := by
  simp only [add, represents, join_iff, edge_iff, Equation.orient_iff]
  constructor
  · rintro ⟨r, h, rfl, eq⟩; exact ⟨⟨r, h, rfl⟩, eq⟩
  · rintro ⟨⟨r,h,rfl⟩, eq⟩; exact ⟨r,h,rfl,eq⟩

def start : Forest := ⟨id, fun _ => ⟨false, 0⟩, fun _ => True⟩

def insert (f : Forest) (step : Equation × Bool) := f.add step.1 step.2

theorem build_iff (steps : List (Equation × Bool)) (f : Forest) (w : Assignment) :
    (steps.foldl insert f).represents w ↔
      f.represents w ∧ ∀ s ∈ steps, s.1.holds w := by
  induction steps generalizing f with
  | nil => simp
  | cons s steps ih =>
    rw [List.foldl_cons, ih, insert, Forest.add_iff, List.forall_mem_cons, and_assoc]

-- The same original assignment must satisfy all remaining obligations.
-- Use rest for non-affine constraints or an observation of the public answer.
theorem reconstruct (steps : List (Equation × Bool)) (d : Nat → Domain)
    (rest : Assignment → Prop) (w : Assignment) :
    let f := steps.foldl insert start
    ((∀ s ∈ steps, s.1.holds w) ∧ (∀ i, (d i).allows (w i)) ∧ rest w) ↔
      ∃ r, f.cycles r ∧ f.lift r = w ∧
        (∀ i, ((d i).pull (f.view i)).allows (r (f.root i))) ∧ rest (f.lift r) := by
  let f := steps.foldl insert start
  have first : start.represents w :=
    ⟨w, trivial, by funext; simp [start, Forest.lift, View.eval]⟩
  have holds : f.represents w ↔ ∀ s ∈ steps, s.1.holds w := by
    rw [build_iff, and_iff_right first]
  dsimp only
  rw [← holds]
  constructor
  · rintro ⟨⟨r,h,rfl⟩,allowed,ok⟩
    exact ⟨r,h,rfl,fun i => (Domain.transport ..).mpr (allowed i),ok⟩
  · rintro ⟨r,h,rfl,allowed,ok⟩
    exact ⟨⟨r,h,rfl⟩,fun i => (Domain.transport ..).mp (allowed i),ok⟩


-- Normalize comparisons on two views to one signed difference of
-- their representatives. Reflection of the left reverses the test.
theorem View.comparison_delta (f g : View) (r s : Int) :
    let h := f.inverse.comp g
    let d := r - (if h.reflected then -s else s) - h.offset
    f.eval r - g.eval s = if f.reflected then -d else d := by
  cases hf : f.reflected <;> cases hg : g.reflected <;>
    simp [inverse,comp,eval,hf,hg] <;> omega

-- Carry the signed difference r - σ*s to a bound on x*(y-t),
-- where x = g(s), x*y = f(r) and t is the transported slope.
theorem View.product_delta (f g : View) (neg : Bool) (r s y : Int)
    (eq : g.eval s * y = f.eval r) :
    let sign : View := ⟨neg,0⟩
    let h := (f.comp sign).comp g.inverse
    let image : View := ⟨f.reflected,h.offset⟩
    g.eval s * (y + (if h.reflected then 1 else -1)) = image.eval (r - sign.eval s) := by
  cases hf : f.reflected <;> cases hg : g.reflected <;> cases neg <;>
    simp [inverse,comp,eval,hf,hg] at eq ⊢ <;> grind

#print axioms View.comparison_delta
#print axioms View.product_delta

-- When the output is a signed view of a factor, shift the other
-- factor to make the output constant.
theorem View.shift_product (f : View) (x y : Int) :
    x*y = f.eval x ↔ x * (y + (if f.reflected then 1 else -1)) = f.offset := by
  cases h : f.reflected <;> simp [eval,h] <;> grind

#print axioms View.shift_product

-- Two factors with one affine root. In the first factor's
-- coordinates, the second is ±(x-u), where u is its unique zero.
def View.discriminant (f : View) (z : Int) :=
  let u := f.inverse.eval 0
  u*u + (if f.reflected then -4*z else 4*z)

theorem View.square_iff (f : View) (x z : Int) :
    x * f.eval x = z ↔
      (2*x - f.inverse.eval 0)*(2*x - f.inverse.eval 0) = f.discriminant z := by
  cases h : f.reflected <;> simp [discriminant,eval,inverse,h] <;> grind

-- A shared root gives a one-sided product bound even if neither
-- input has a finite endpoint. It can bound a sum of such products.
theorem View.product_bound (f : View) (x : Int) :
    let u := f.inverse.eval 0
    let cap := (u*u)/4
    if f.reflected then x*f.eval x ≤ cap else -cap ≤ x*f.eval x := by
  have eq := (f.square_iff x (x*f.eval x)).mp rfl
  have h : 0 ≤ f.discriminant (x*f.eval x) := by
    rw [← eq,← Int.natAbs_mul_self]
    omega
  cases hf : f.reflected <;> simp [discriminant,hf] at h ⊢ <;> omega

#print axioms View.product_bound

theorem View.roots_iff (f : View) (x z d : Int) (hd : f.discriminant z = d*d) :
    x * f.eval x = z ↔
      2*x = f.inverse.eval 0 - d ∨ 2*x = f.inverse.eval 0 + d := by
  rw [f.square_iff, hd]
  let a := 2*x - f.inverse.eval 0
  change a*a = d*d ↔ _
  constructor
  · intro h
    have : (a-d)*(a+d) = 0 := by grind
    rw [Int.mul_eq_zero] at this
    omega
  · rintro (h | h) <;> grind

-- For an inequality, d is the floor of the square root of the
-- largest discriminant. The endpoints use Euclidean division.
theorem View.window (f : View) (x h d : Int)
    (bound : if f.reflected then h ≤ x * f.eval x else x * f.eval x ≤ h)
    (cap : 0 ≤ d) (high : f.discriminant h < (d+1)*(d+1)) :
    -((d - f.inverse.eval 0) / 2) ≤ x ∧ x ≤ (f.inverse.eval 0 + d) / 2 := by
  let a := 2*x - f.inverse.eval 0
  have val : a*a = f.discriminant (x * f.eval x) := (f.square_iff ..).mp rfl
  have le : f.discriminant (x * f.eval x) ≤ f.discriminant h := by
    cases hf : f.reflected <;> simp [discriminant,hf] at bound ⊢ <;> omega
  have small {b : Int} (hb : b*b = a*a) : b ≤ d := by
    by_cases done : b ≤ d
    · exact done
    have e : d+1 ≤ b := by omega
    have := Int.mul_le_mul e e (by omega) (by omega)
    omega
  have l := small (b := -a) (Int.neg_mul_neg ..)
  have r := small (b := a) rfl
  omega

#print axioms View.window
#print axioms View.square_iff
#print axioms View.roots_iff

-- A product constraint z=k*x on the original wire z=f(r) becomes
-- one congruence on r, even when f reflects or k is negative.
theorem View.product_iff (f : View) (k r : Int) :
    (∃ x, f.eval r = k * x) ↔ k ∣ r - f.inverse.eval 0 := by
  have lift : f.eval r = r - f.inverse.eval 0 ∨ f.eval r = -(r - f.inverse.eval 0) := by
    cases h : f.reflected <;> simp [View.eval, View.inverse, h] <;> omega
  change k ∣ f.eval r ↔ _
  rcases lift with h | h
  · rw [h]
  · rw [h,Int.dvd_neg]

private theorem period_iff (k x : Int) : (k.natAbs : Int) ∣ x ↔ k ∣ x := by
  rcases Int.natAbs_eq k with h|h
  · exact h ▸ Iff.rfl
  · exact (Int.neg_dvd (a := (k.natAbs : Int)) (b := x)).symm.trans (by rw [← h])

def firstResidue (k origin lo : Int) := lo + (origin - lo) % k

theorem residue_iff {k : Int} (nonzero : k ≠ 0) (origin lo r : Int) :
    lo ≤ r ∧ k ∣ r - origin ↔
    ∃ i : Nat, r = firstResidue k origin lo + (k.natAbs : Int) * i := by
  let start := firstResidue k origin lo
  have valid : (k.natAbs : Int) ∣ start - origin := by
    apply (period_iff k _).mpr
    refine ⟨-((origin-lo)/k),?_⟩
    rw [Int.mul_neg]
    have := Int.emod_add_mul_ediv (origin-lo) k
    unfold start firstResidue
    omega
  have low : lo ≤ start := Int.le_add_of_nonneg_right (Int.emod_nonneg _ nonzero)
  have small : start < lo + (k.natAbs : Int) := by
    unfold start firstResidue
    exact Int.add_lt_add_left (Int.emod_lt _ nonzero) _
  rw [← period_iff]
  constructor
  · rintro ⟨h,divides⟩
    have d : (k.natAbs : Int) ∣ r - start := by
      have diff := Int.dvd_sub divides valid
      rwa [show r - origin - (start - origin) = r - start by omega] at diff
    obtain ⟨j,hj⟩ := d
    have positive : 0 ≤ j := by
      apply Classical.byContradiction
      intro neg
      have le := Int.mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) (Int.natCast_nonneg k.natAbs)
      rw [Int.mul_neg_one] at le
      omega
    refine ⟨j.toNat,?_⟩
    rw [Int.toNat_of_nonneg positive]
    change r = start + _
    omega
  · rintro ⟨i,rfl⟩
    have h := Int.mul_nonneg (Int.natCast_nonneg k.natAbs) (Int.natCast_nonneg i)
    change lo ≤ start + _ ∧ _ ∣ start + _ - _
    refine ⟨by omega,?_⟩
    rw [show start + (k.natAbs : Int) * i - origin =
      start - origin + (k.natAbs : Int) * i by omega]
    exact Int.dvd_add valid ⟨i,rfl⟩

-- Use false for a refutation and equality to a fixed value to force
-- that value. Both require accounting for all surviving representatives.
theorem product_filter_iff (f : View) {k : Int} (nonzero : k ≠ 0) (lo hi : Int)
    (holes : List Int) (q : Int → Prop) :
    let point := fun i : Nat => firstResidue k (f.inverse.eval 0) lo + (k.natAbs : Int) * i
    (∀ r, Domain.allows ⟨some lo,some hi,holes⟩ r → (∃ x, f.eval r = k*x) → q (f.eval r)) ↔
    ∀ i, point i ≤ hi → point i ∉ holes → q (f.eval (point i)) := by
  intro point
  simp only [Domain.allows, Option.mem_def, Option.some.injEq, forall_eq', View.product_iff]
  constructor
  · intro h i upper ok
    have d := (residue_iff nonzero (f.inverse.eval 0) lo (point i)).mpr ⟨i,rfl⟩
    exact h _ ⟨d.1, upper, ok⟩ d.2
  · rintro h r ⟨l,u,ok⟩ divides
    obtain ⟨i,rfl⟩ := (residue_iff nonzero _ _ _).mp ⟨l,divides⟩
    exact h i u ok

#print axioms View.product_iff
#print axioms residue_iff
#print axioms product_filter_iff

#print axioms observe
#print axioms relocate_comp
#print axioms Domain.transport
#print axioms connect
#print axioms flip_edge
#print axioms View.fixed_iff
#print axioms Forest.same_roots
#print axioms Forest.join_iff
#print axioms Forest.add_iff
#print axioms reconstruct
end No.AffineView

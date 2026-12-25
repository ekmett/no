import ScalarBounds
import FusedSweep

/- Signed additive regions. A square of a root is a coordinate in the
   collected form. The producer still checks it by the original product. -/
namespace No.QuadraticBounds
open ScalarBounds

def term (a b x : Int) := a*x*x + b*x
def disc (a b z : Int) := b*b + 4*a*z

theorem square (a b x : Int) :
    (2*a*x+b)*(2*a*x+b) = disc a b (term a b x) := by
  simp only [disc,term]
  grind

theorem negative (a b x : Int) : term (-a) (-b) x = -term a b x := by
  simp only [term]
  grind

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  omega

theorem lower {a : Int} (pos : 0 < a) (b x : Int) :
    -(b*b / (4*a)) ≤ term a b x := by
  have h := square_nonneg (2*a*x+b)
  rw [square,disc] at h
  have div : -term a b x ≤ b*b / (4*a) := by
    rw [Int.le_ediv_iff_mul_le (by omega),Int.neg_mul,Int.mul_comm]
    omega
  omega

private theorem disc_le {a : Int} (pos : 0 < a) (b l h : Int) :
    disc a b l ≤ disc a b h ↔ l ≤ h := by
  have hp : 0 < 4*a := by omega
  unfold disc
  constructor
  · intro bound
    exact Int.le_of_mul_le_mul_left (a := 4*a) (by omega) hp
  · intro bound
    have := Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt hp)
    omega

def window (a b d x : Int) :=
  0 ≤ d ∧ -((radius d+b)/(2*a)) ≤ x ∧ x ≤ (radius d-b)/(2*a)

theorem window_iff {a : Int} (pos : 0 < a) (b d x : Int) :
    window a b d x ↔ (2*a*x+b)*(2*a*x+b) ≤ d := by
  by_cases hd : 0 ≤ d
  · have h : 0 < 2*a := by omega
    rw [window, radius_iff _ hd]
    have lo := Int.le_ediv_iff_mul_le (a := -x) (b := radius d+b) h
    have hi := Int.le_ediv_iff_mul_le (a := x) (b := radius d-b) h
    rw [Int.neg_mul,Int.mul_comm x] at lo
    rw [Int.mul_comm x] at hi
    omega
  · have := square_nonneg (2*a*x+b)
    unfold window
    omega

theorem band_iff {a : Int} (pos : 0 < a) (b l h x : Int) :
    l ≤ term a b x ∧ term a b x ≤ h ↔
      window a b (disc a b h) x ∧ ¬window a b (disc a b l - 1) x := by
  rw [window_iff pos,window_iff pos,square,disc_le pos]
  have := disc_le pos b l (term a b x)
  omega

#print axioms square
#print axioms lower
#print axioms negative
#print axioms window_iff
#print axioms band_iff
end No.QuadraticBounds

namespace No.QuadraticBounds
open AffineTape FusedSweep Wiring AffineView

-- Express a product of two signed views as one line on r and r².
def basis (f g : View) : Line Int :=
  ⟨(if f.reflected then -g.offset else g.offset) +
   (if g.reflected then -f.offset else f.offset),
   if f.reflected = g.reflected then 1 else -1,
   f.offset*g.offset⟩

theorem basis_eval (f g : View) (r : Int) :
    f.eval r * g.eval r = (basis f g).bias + term (basis f g).y (basis f g).x r := by
  cases hf : f.reflected <;> cases hg : g.reflected <;>
    simp [basis, View.eval, hf, hg, term] <;> grind

-- The solver combines integer rows. At the very same operation on a
-- field, a producer row gives the AD tape's reverse update.
section
variable {R : Type} [Lean.Grind.CommRing R]

def combine (a : Form R) (k : R) (b : Form R) : Form R :=
  ⟨a.bias+k*b.bias, fun i => a.coeff i+k*b.coeff i⟩

def row (d : Def) (m : Line R) : Form R :=
  ⟨m.bias,fun i => (if i=d.x then m.x else 0) + (if i=d.y then m.y else 0) -
    (if i=d.z then 1 else 0)⟩

theorem fanout (a b : Form R) (k l : R) :
    combine (combine a k b) l b = combine a (k+l) b := by
  simp only [combine, Form.mk.injEq]
  constructor
  · grind
  · funext i
    grind

theorem cancel (a b : Form R) (i : Nat) (unit : b.coeff i*b.coeff i = 1) :
    (combine a (-a.coeff i*b.coeff i) b).coeff i = 0 := by
  simp only [combine]
  grind

def measure (w : Nat → R) (a : Form R) : Nat → R
  | 0 => a.bias
  | n+1 => measure w a n + a.coeff n*w n

theorem measure_combine (w : Nat → R) (a b : Form R) (k : R) (n : Nat) :
    measure w (combine a k b) n = measure w a n + k*measure w b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [measure,ih]
    simp only [combine]
    grind

-- Only equalities may receive a signed scale. The initial observation
-- may be either an equality or an upper bound.
theorem region (w : Nat → R) (a : Form R) (xs : List (R × Form R)) (n : Nat)
    (ok : ∀ t ∈ xs, measure w t.2 n = 0) :
    measure w (xs.foldl (fun u t => combine u t.1 t.2) a) n = measure w a n := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (fun t m => ok t (List.mem_cons_of_mem _ m)),measure_combine,
      ok x (List.mem_cons_self ..)]
    grind
end

section
variable {F : Type} [Lean.Grind.Field F]

theorem measure_eval (w : Nat → F) (a : Form F) (n : Nat) :
    measure w a n = eval n w a := by
  induction n with
  | zero => simp [measure, eval, dot] <;> grind
  | succ n ih =>
    rw [measure, ih]
    simp only [eval, dot]
    grind

theorem move_eq (d : Def) (m : Line F) (a : Form F) :
    move d m a = combine a (a.coeff d.z) (row d m) := by
  simp only [move,step,combine,row,Form.mk.injEq,true_and]
  funext i
  simp only [bump]
  grind

theorem tape {v : Nat → F} {d : Def} {m : Line F} {width}
    (scope : ∀ i ∈ d.gate.reads, i < width)
    (h : v d.z = m.bias + m.x*v d.x + m.y*v d.y) (a : Form F) :
    eval width v (combine a (a.coeff d.z) (row d m)) = eval width v a := by
  rw [← move_eq]
  exact move_eval scope h a

end
#print axioms basis_eval
#print axioms fanout
#print axioms cancel
#print axioms region
#print axioms measure_eval
#print axioms move_eq
#print axioms tape
end No.QuadraticBounds

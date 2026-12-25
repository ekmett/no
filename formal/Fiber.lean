import ScalarBounds
import PolynomialRow
import ScaledObservation
import AffineView
import RankedRuns

/- A coefficient of the difference between two completions may depend
   on one observed coordinate. This coordinate is the original pivot
   wire, including any reflection and offset chosen for that wire. -/
namespace No.Fiber
open AffineView (Assignment View)
open SignedText (Op)

inductive Delta where
  | literal (n : Int)
  | affine (pivot : Nat) (a b : Int)
  deriving DecidableEq

def Delta.root : Delta → Option Nat
  | .literal _ => none
  | .affine i _ _ => some i

def Delta.eval (d : Delta) (v : Assignment) : Int :=
  match d with
  | .literal n => n
  | .affine i a b => a * v i + b

private def polynomial : Delta → SpanRows.Poly
  | .literal n => SpanRows.constant n
  | .affine _ a b => ⟨a,0,b⟩

def Delta.apply (limit : Nat) (op : Op) (l r : Delta) : Option Delta := do
  guard (l.root = none ∨ r.root = none ∨ l.root = r.root)
  let p ← SpanRows.combine op (polynomial l) (polynomial r)
  guard (p.y = 0 ∧ p.x.natAbs ≤ limit ∧ p.bias.natAbs ≤ limit)
  if p.x = 0 then return .literal p.bias
  else return .affine (← l.root <|> r.root) p.x p.bias

def multiplier (pivot : Nat) (seed view : View) : Delta :=
  let f := view.comp seed.inverse
  .affine pivot (if f.reflected then -1 else 1) f.offset

def Delta.unique (runs : Nat → List RankedRuns.Span) (blocked : Nat → Int → Bool) :
    Delta → Bool
  | .literal n => n != 0
  | .affine i a b =>
    match ScaledObservation.solve a (-b) with
    | .impossible => true
    | .free => false
    | .single t => (RankedRuns.rank (runs i) t).isNone || blocked i t

private theorem linear {p : SpanRows.Poly} (flat : p.y = 0) (t : Int) :
    SpanCheck.eval p t = p.x*t + p.bias := by
  simp [SpanCheck.eval,QuadraticBounds.term,flat]
  omega

private def coordinate (k : Option Nat) (v : Assignment) := (k.map v).getD 0

private theorem at_coordinate (d : Delta) (v : Assignment) (k : Option Nat)
    (same : d.root = none ∨ d.root = k) :
    SpanCheck.eval (polynomial d) (coordinate k v) = d.eval v := by
  cases d with
  | literal => exact SpanRows.eval_constant ..
  | affine i a b =>
    have eq := same.resolve_left (by simp [Delta.root])
    rw [← eq, linear (by rfl)]
    rfl

-- The calculation is valid on every assignment, including negative
-- coordinates. Cancellation of the slope forgets the pivot entirely.
theorem Delta.apply_ok {limit op l r d} (hit : Delta.apply limit op l r = some d)
    (v : Assignment) : d.eval v = op.eval (l.eval v) (r.eval v) := by
  simp only [apply,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,compatible,p,combined,_,small,out⟩ := hit
  simp [guard] at compatible small
  let k := l.root <|> r.root
  have roots : (l.root = none ∨ l.root = k) ∧ (r.root = none ∨ r.root = k) := by
    unfold k
    cases left : l.root <;> cases right : r.root <;> simp [left,right] at compatible ⊢
    exact compatible.symm
  rw [← at_coordinate l v k roots.1,← at_coordinate r v k roots.2,
    ← SpanRows.eval_combine combined,linear small.1]
  split at out
  · rename_i flat
    obtain rfl := Option.some.inj out
    simp [eval,flat]
  · obtain ⟨i,slot,done⟩ := Option.bind_eq_some_iff.mp out
    obtain rfl := Option.some.inj done
    change k = some i at slot
    rw [slot]
    rfl

theorem multiplier_ok {pivot seed view v r} (known : v pivot = View.eval seed r) :
    (multiplier pivot seed view).eval v = view.eval r := by
  have signed (f : View) (x : Int) :
      (if f.reflected then -1 else 1) * x + f.offset = f.eval x := by
    cases h : f.reflected <;> simp [View.eval,h] <;> omega
  simp only [multiplier,Delta.eval,signed,known,View.comp_eval,View.cancel]

-- Only the actual pivot needs a certified axis. At its one possible
-- integral zero we must exhibit either a hole or an exclusion proof.
theorem Delta.unique_ok {runs : Nat → List RankedRuns.Span} {blocked : Nat → Int → Bool}
    {d : Delta} {v : Assignment}
    (covers : ∀ i, d.root = some i →
      RankedRuns.Normal (runs i) ∧ v i ∈ RankedRuns.values (runs i))
    (excludes : ∀ i t, blocked i t = true → v i ≠ t)
    (hit : Delta.unique runs blocked d = true) : d.eval v ≠ 0 := by
  cases d with
  | literal => exact bne_iff_ne.mp hit
  | affine i a b =>
    intro zero
    change a*v i+b = 0 at zero
    have possible := (ScaledObservation.solve_iff a (-b) (v i)).mpr (by omega)
    simp only [unique] at hit
    cases eq : ScaledObservation.solve a (-b) with
    | impossible => rw [eq] at possible; exact possible
    | free => rw [eq] at hit; contradiction
    | single t =>
      rw [eq] at possible hit
      change v i = t at possible
      subst t
      obtain ⟨normal,inside⟩ := covers i rfl
      obtain ⟨index,read⟩ := List.mem_iff_getElem?.mp inside
      rw [← RankedRuns.select_eq] at read
      have ranked := (normal.rank_iff _ _).mpr read
      exact excludes i _ (by simpa [ranked] using hit) rfl

#print axioms Delta.apply_ok
#print axioms multiplier_ok
#print axioms Delta.unique_ok

/- Two reads of one slot have the same value. Their offsets may
   range independently. Keep the slope difference intact until its
   nonvanishing is established on the original pivot coordinate. -/
open AffineView (Assignment Domain)

def radius (l r : Domain) : Option Nat := do
  let diff := ScalarBounds.image .sub false r l
  let low ← diff.low
  let high ← diff.high
  return max low.natAbs high.natAbs

variable {l r : Domain} {p q d : Delta} {x y z : Int} {v : Assignment} {bound limit : Nat}

-- This bound also holds at the singular coordinate. There the
-- offsets must coincide, but the collision need not constrain z.
theorem scaled (h : radius l r = some bound) (left : l.allows x) (right : r.allows y)
    (eq : p.eval v * z + x = q.eval v * z + y) :
    (p.eval v - q.eval v) * z = y - x ∧
      (p.eval v - q.eval v).natAbs * z.natAbs ≤ bound := by
  have delta : (p.eval v - q.eval v) * z = y - x := by
    rw [Int.sub_mul]
    omega
  have inside : (ScalarBounds.image .sub false r l).allows (y - x) :=
    ScalarBounds.image_ok .sub false right left (by simp)
  refine ⟨delta,?_⟩
  simp only [radius,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨a,low,b,high,done⟩ := h
  obtain rfl := Option.some.inj done
  have min := inside.1 _ low
  have max := inside.2.1 _ high
  rw [← Int.natAbs_mul,delta]
  omega

theorem radius_ok (h : radius l r = some limit) (left : l.allows x) (right : r.allows y)
    (eq : p.eval v * z + x = q.eval v * z + y)
    (ne : p.eval v ≠ q.eval v) : z.natAbs ≤ limit :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (scaled h left right eq).2

theorem covered (h : radius l r = some bound) (left : l.allows x) (right : r.allows y)
    (eq : p.eval v * z + x = q.eval v * z + y)
    (hit : Delta.apply limit .sub p q = some d) (live : d.eval v ≠ 0) :
    z.natAbs ≤ bound := by
  apply radius_ok h left right eq
  rw [Delta.apply_ok hit,SignedText.Op.eval] at live
  exact fun same => live (by simp [same])

#print axioms scaled
#print axioms radius_ok
#print axioms covered
end No.Fiber

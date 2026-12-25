import ScalarBounds
import PolynomialRow
import QuadraticExtension
import AffineView
import RankedRuns

/- The coefficient of a difference between two completions may depend
   on one observed coordinate, a signed original wire. Arithmetic
   retains the pivot precisely when the result is nonconstant. -/
namespace No.Fiber
open AffineView (Assignment View)
open SignedText (Op)
open SpanRows (Poly)

inductive Delta where
  | literal (n : Int)
  | affine (pivot : Nat) (a b : Int)
  | quadratic (pivot : Nat) (a b c : Int)
  deriving DecidableEq

def Delta.root : Delta → Option Nat
  | .literal _ => none
  | .affine i .. | .quadratic i .. => some i

def Delta.eval (d : Delta) (v : Assignment) : Int :=
  match d with
  | .literal n => n
  | .affine i a b => a * v i + b
  | .quadratic i a b c => QuadraticBounds.term a b (v i) + c

private def polynomial : Delta → Poly
  | .literal n => SpanRows.constant n
  | .affine _ a b => ⟨a,0,b⟩
  | .quadratic _ a b c => ⟨b,a,c⟩

def Delta.ofPoly (pivot : Nat) (p : Poly) : Delta :=
  if p.y ≠ 0 then .quadratic pivot p.y p.x p.bias
  else if p.x ≠ 0 then .affine pivot p.x p.bias
  else .literal p.bias

def Delta.fits (limit : Nat) (d : Delta) : Bool :=
  let p := polynomial d
  decide (p.x.natAbs ≤ limit ∧ p.y.natAbs ≤ limit ∧ p.bias.natAbs ≤ limit)

private def pack (pivot : Option Nat) (p : Poly) : Option Delta := do
  match pivot with
  | some i => return .ofPoly i p
  | none =>
    guard (p.x = 0 ∧ p.y = 0)
    return .literal p.bias

def Delta.apply (limit : Nat) (op : Op) (l r : Delta) : Option Delta := do
  guard (l.root = none ∨ r.root = none ∨ l.root = r.root)
  guard (fits limit l && fits limit r)
  let p ← SpanRows.combine op (polynomial l) (polynomial r)
  let d ← pack (l.root <|> r.root) p
  guard (fits limit d)
  return d

def multiplier (pivot : Nat) (seed view : View) : Delta :=
  let f := view.comp seed.inverse
  .affine pivot (if f.reflected then -1 else 1) f.offset

-- A repeated root names only one singular branch.
def zeros (a b c : Int) := (QuadraticBounds.roots a b c 0).eraseDups

-- The next eligible root receives only the preceding probe's
-- residual budget. A missing rank needs no singular check.
private def probes (axis : List RankedRuns.Span) (check : Int → Nat → Bool × Nat) :
    List Int → Nat → Bool × Nat
  | [],work => (true,work)
  | t::ts,work =>
    if (RankedRuns.rank axis t).isNone then probes axis check ts work
    else
      let result := check t work
      if result.1 then probes axis check ts result.2 else result

def Delta.screen (runs : Nat → List RankedRuns.Span)
    (check : Nat → Int → Nat → Bool × Nat) (work : Nat) (d : Delta) : Bool × Nat :=
  let p := polynomial d
  if p.y = 0 ∧ p.x = 0 then (p.bias != 0,work)
  else
    match d.root with
    | none => (false,work)
    | some i => probes (runs i) (check i) (zeros p.y p.x p.bias) work

def Delta.unique (runs : Nat → List RankedRuns.Span) (blocked : Nat → Int → Bool)
    (d : Delta) : Bool :=
  (d.screen runs (fun i t n => (blocked i t,n)) 0).1

theorem Delta.ofPoly_ok (pivot : Nat) (p : Poly) (v : Assignment) :
    (Delta.ofPoly pivot p).eval v = SpanCheck.eval p (v pivot) := by
  simp only [ofPoly,SpanCheck.eval]
  split
  · exact Int.add_comm ..
  split <;> simp_all [eval,QuadraticBounds.term] <;> omega

theorem multiplier_ok {pivot seed view v r} (known : v pivot = View.eval seed r) :
    (multiplier pivot seed view).eval v = view.eval r := by
  have signed (f : View) (x : Int) :
      (if f.reflected then -1 else 1) * x + f.offset = f.eval x := by
    cases h : f.reflected <;> simp [View.eval,h] <;> omega
  simp only [multiplier,Delta.eval,signed,known,View.comp_eval,View.cancel]

theorem zeros_ok (a b c : Int) :
    (zeros a b c).Nodup ∧ (zeros a b c).length ≤ 2 ∧
      ∀ t, t ∈ zeros a b c ↔ t ∈ QuadraticBounds.roots a b c 0 := by
  have len := QuadraticBounds.roots_length a b c 0
  unfold zeros
  generalize QuadraticBounds.roots a b c 0 = xs at len ⊢
  rcases xs with _ | ⟨x,_|⟨y,_|tail⟩⟩
  · simp
  · simp [List.eraseDups_cons]
  · by_cases same : x = y
    · subst y; simp [List.eraseDups_cons]
    · simp [List.eraseDups_cons,same,Ne.symm same]
  · simp at len

theorem Delta.ofPoly_root (pivot : Nat) (p : Poly) :
    (Delta.ofPoly pivot p).root =
      if p.x = 0 ∧ p.y = 0 then none else some pivot := by
  by_cases quad : p.y = 0 <;> by_cases lin : p.x = 0 <;> simp [ofPoly,quad,lin,root]

private def coordinate (k : Option Nat) (v : Assignment) := (k.map v).getD 0

private theorem at_coordinate (d : Delta) (v : Assignment) (k : Option Nat)
    (same : d.root = none ∨ d.root = k) :
    SpanCheck.eval (polynomial d) (coordinate k v) = d.eval v := by
  cases d with
  | literal => exact SpanRows.eval_constant ..
  | affine i a b | quadratic i a b c =>
    have eq := same.resolve_left (by simp [Delta.root])
    rw [← eq]
    simp [SpanCheck.eval,polynomial,coordinate,Delta.eval,Delta.root,QuadraticBounds.term]
    omega

private theorem packed {i p d} (ok : pack i p = some d) (v : Assignment) :
    d.eval v = SpanCheck.eval p (coordinate i v) := by
  cases i with
  | some i => cases ok; exact Delta.ofPoly_ok _ _ _
  | none =>
    simp [pack,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨x,y⟩,rfl⟩ := ok
    simp [Delta.eval,SpanCheck.eval,QuadraticBounds.term,x,y]

theorem Delta.apply_ok {limit op l r d} (hit : Delta.apply limit op l r = some d)
    (v : Assignment) : d.eval v = op.eval (l.eval v) (r.eval v) := by
  simp only [apply,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,compatible,_,_,p,combined,_,placed,_,_,done⟩ := hit
  obtain rfl := Option.some.inj done
  let k := l.root <|> r.root
  have roots : (l.root = none ∨ l.root = k) ∧ (r.root = none ∨ r.root = k) := by
    unfold k
    cases left : l.root <;> cases right : r.root <;> simp [guard,left,right] at compatible ⊢
    exact compatible.symm
  rw [packed placed v,SpanRows.eval_combine combined,
    at_coordinate l v k roots.1,at_coordinate r v k roots.2]

private theorem probed {axis check ts n t j} (yes : (probes axis check ts n).1 = true)
    (mem : t ∈ ts) (hit : RankedRuns.rank axis t = some j) :
    ∃ k, (check t k).1 = true := by
  induction ts generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    rw [probes] at yes
    rcases List.mem_cons.mp mem with rfl|later
    · simp only [hit,Option.isNone_some,Bool.false_eq_true,if_false] at yes
      by_cases success : (check t n).1 = true
      · exact ⟨n,success⟩
      · simp [success] at yes
    split at yes
    · exact ih yes later
    dsimp only at yes
    split at yes
    · exact ih yes later
    · contradiction

theorem Delta.screen_le {check : Nat → Int → Nat → Bool × Nat}
    (cost : ∀ i t n, (check i t n).2 ≤ n) (runs work d) :
    (Delta.screen runs check work d).2 ≤ work := by
  simp only [screen]
  split
  · exact Nat.le_refl _
  split
  · exact Nat.le_refl _
  rename_i i _
  generalize zeros _ _ _ = ts
  induction ts generalizing work with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [probes]
    split
    · exact ih _
    dsimp only
    split
    · exact Nat.le_trans (ih _) (cost _ _ _)
    · exact cost _ _ _

-- A nonconstant difference can be zero at up to two integer
-- coordinates. Every attainable one must have its own exclusion.
theorem Delta.screen_ok {runs : Nat → List RankedRuns.Span} {check : Nat → Int → Nat → Bool × Nat}
    {work : Nat}
    {d : Delta} {v : Assignment}
    (covers : ∀ i, d.root = some i →
      RankedRuns.Normal (runs i) ∧ v i ∈ RankedRuns.values (runs i))
    (excludes : ∀ i t n, (check i t n).1 = true → v i ≠ t)
    (hit : (Delta.screen runs check work d).1 = true) : d.eval v ≠ 0 := by
  intro eq
  simp only [screen] at hit
  split at hit
  · rename_i flat
    have value := (at_coordinate d v d.root (.inr rfl)).trans eq
    simp [SpanCheck.eval,QuadraticBounds.term,flat.1,flat.2] at value
    exact bne_iff_ne.mp hit value
  · rename_i active
    split at hit <;> try contradiction
    rename_i i slot
    have changed : (polynomial d).y ≠ 0 ∨ (polynomial d).x ≠ 0 := by omega
    have value := (at_coordinate d v (some i) (.inr slot)).trans eq
    have zero : v i ∈ zeros (polynomial d).y (polynomial d).x (polynomial d).bias := by
      rw [(zeros_ok ..).2.2,QuadraticBounds.roots_iff changed]
      exact (Int.add_comm ..).trans value
    obtain ⟨normal,inside⟩ := covers i slot
    obtain ⟨index,read⟩ := List.mem_iff_getElem?.mp inside
    rw [← RankedRuns.select_eq] at read
    have ranked := (normal.rank_iff _ _).mpr read
    obtain ⟨n,required⟩ := probed hit zero ranked
    exact excludes i _ n required rfl

theorem Delta.unique_ok {runs : Nat → List RankedRuns.Span} {blocked : Nat → Int → Bool}
    {d : Delta} {v : Assignment}
    (covers : ∀ i, d.root = some i →
      RankedRuns.Normal (runs i) ∧ v i ∈ RankedRuns.values (runs i))
    (excludes : ∀ i t, blocked i t = true → v i ≠ t)
    (hit : Delta.unique runs blocked d = true) : d.eval v ≠ 0 := by
  exact screen_ok (check:=fun i t n => (blocked i t,n)) (work:=0)
    covers (fun i t _ yes => excludes i t yes) hit

#print axioms Delta.screen_le
#print axioms Delta.screen_ok
#print axioms zeros_ok
#print axioms Delta.ofPoly_ok
#print axioms Delta.ofPoly_root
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

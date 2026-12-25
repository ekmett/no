import IntegerRoot
import IntegerCompare
import QuadraticBounds

/- Compute exact inverse intervals in a live integer pool. Neighboring
   endpoints can straddle zero, a limb or the reserved address range. -/
namespace No.WordPool.Centered
open SharedCalc.Pooled Arithmetic SignedText

abbrev Live (s : Store) (w : Word) (z : Int) := Holds s ⟨w,false⟩ (z,false)

variable {h : Hash} {s t : Store} {a b : Word} {x y : Int}

private theorem literal (s : Store) (n : UInt64) : Live s (single n) n.toNat :=
  ⟨rfl,field false false (.inline (single n)),rfl,Prod.ext (congrArg Int.ofNat (single_exact n).1) rfl⟩

private def operation (h : Hash) (s : Store) (op : Op) :=
  match op with
  | .add => Arithmetic.add h s
  | .sub => Arithmetic.sub h s
  | .mul => Arithmetic.mul h s

private theorem applied (ok : History h s) (room : s.values.size < radix)
    (op : Op) (left : Live s a x) (right : Live s b y) :
    ∃ w t, operation h s op a b = some (w,t) ∧
      Live t w (op.eval x y) ∧ Growth h s t 1 := by
  obtain ⟨la,z,ra,va⟩ := left
  obtain ⟨lb,v,rb,vb⟩ := right
  have eq : operation h s op a b = some (issue h s (op.eval x y)) := by
    have first : z.value = x := congrArg Prod.fst va
    have last : v.value = y := congrArg Prod.fst vb
    cases op <;> simp [operation,add_eq ok room la lb ra rb,sub_eq ok room la lb ra rb,
      mul_eq ok room la lb ra rb,Op.eval,first,last]
  have stored := allocated ok room (op.eval x y,false)
  rw [materialize_eq] at stored
  exact ⟨_,_,eq,stored⟩

private theorem divided (ok : History h s) (room : s.values.size + 3 ≤ radix)
    (left : Live s a x) (right : Live s b y) (pos : 0 < y) :
    ∃ w r t, Arithmetic.divide Binary.wide h s a b = some (w,r,t) ∧
      Live t w (x/y) ∧ Live t r (x%y) ∧ Growth h s t 3 := by
  obtain ⟨la,z,ra,va⟩ := left
  obtain ⟨lb,v,rb,vb⟩ := right
  have step := Binary.divide_eq ok room la lb ra rb
  have first : z.value = x := congrArg Prod.fst va
  have last : v.value = y := congrArg Prod.fst vb
  rw [first,last] at step
  cases result : Arithmetic.divide Binary.wide h s a b with
  | none =>
    rw [result,Division] at step
    omega
  | some out =>
    obtain ⟨q,r,t⟩ := out
    rw [result,Division] at step
    exact ⟨q,r,t,rfl,step.2.2.1,step.2.2.2,step.2.1⟩

-- Domain::centered. The lower endpoint uses floor division of the
-- reflected numerator followed by negation, giving the integer ceiling.
def compute (h : Hash) (s : Store) (u d step : Word) : Option (Word × Word × Store) := do
  let (cap,t) ← Root.solve h s d false
  let (hi,v) ← operation h t .add u cap
  let (upper,_,p) ← Arithmetic.divide Binary.wide h v hi step
  let (lo,q) ← operation h p .sub cap u
  let (lower,_,r) ← Arithmetic.divide Binary.wide h q lo step
  let (neg,last) ← operation h r .sub (single 0) lower
  return (neg,upper,last)

def Spec (h : Hash) (s : Store) (u d k : Int) : Option (Word × Word × Store) → Prop
  | none => d < 0
  | some (lo,hi,t) =>
    let r := ScalarBounds.radius d
    0 ≤ d ∧ Growth h s t 10 ∧ Live t lo (-((r-u)/k)) ∧ Live t hi ((u+r)/k)

theorem compute_ok (ok : History h s) (room : s.values.size + 10 ≤ radix)
    {u d step : Word} {center disc k}
    (origin : Live s u center) (value : Live s d disc) (divisor : Live s step k) (pos : 0 < k) :
    Spec h s center disc k (compute h s u d step) := by
  obtain ⟨_,c,seen,eq⟩ := value
  have same : c.value = disc := congrArg Prod.fst eq
  rw [← same,compute]
  cases root : Root.solve h s d false with
  | none =>
    rw [Root.solve_eq ok seen] at root
    change c.value < 0
    simp at root
    omega
  | some raw =>
    obtain ⟨cap,t⟩ := raw
    obtain ⟨g1,held⟩ := Root.issued ok (by omega) seen root
    have r1 := g1.limit
    obtain ⟨hi,v,first,high,g2⟩ := applied g1.live (by omega) .add (origin.kept g1.same) held
    have g3 := g1.compose g2
    have r2 := g3.limit
    obtain ⟨upper,_,p,second,up,_,g4⟩ := divided g2.live (by omega) high
      (divisor.kept g3.same) pos
    have stage := g3.compose g4
    have r3 := stage.limit
    obtain ⟨lo,q,third,low,g5⟩ := applied g4.live (by omega) .sub
      (held.kept (g2.compose g4).same) (origin.kept stage.same)
    have next := stage.compose g5
    have r4 := next.limit
    obtain ⟨lower,_,r,fourth,down,_,g6⟩ := divided g5.live (by omega) low
      (divisor.kept next.same) pos
    have r5 := (next.compose g6).limit
    obtain ⟨neg,last,fifth,lowerBound,g7⟩ := applied g6.live (by omega) .sub (literal r 0) down
    have sign : 0 ≤ c.value := by rw [Root.solve_eq ok seen] at root;split at root <;> simp_all
    simp only [bind,Option.bind,pure,first,second,third,fourth,fifth,Spec]
    refine ⟨sign,(next.compose g6).compose g7,?_,up.kept ((g5.compose g6).compose g7).same⟩
    simpa [Op.eval] using lowerBound

private theorem less (ok : History h s) (left : Live s a x) (right : Live s b y) :
    lessSigned s a b = some (decide (x < y)) := by
  obtain ⟨sa,p,ra,pv⟩ := left
  obtain ⟨sb,q,rb,qv⟩ := right
  have first : p.value = x := congrArg Prod.fst pv
  have second : q.value = y := congrArg Prod.fst qv
  rw [← first,← second]
  exact lessSigned_eq ok sa sb ra rb

theorem rounded {k d : Int} (pos : 0 < k) (nonnegative : 0 ≤ d) (u x : Int) :
    -((ScalarBounds.radius d-u)/k) ≤ x ∧ x ≤ (u+ScalarBounds.radius d)/k ↔
    (k*x-u)*(k*x-u) ≤ d := by
  have lower := Int.le_ediv_iff_mul_le (a:=-x) (b:=ScalarBounds.radius d-u) pos
  have upper := Int.le_ediv_iff_mul_le (a:=x) (b:=u+ScalarBounds.radius d) pos
  rw [Int.neg_mul,Int.mul_comm] at lower
  rw [Int.mul_comm] at upper
  rw [ScalarBounds.radius_iff _ nonnegative]
  omega

-- Observe membership without losing the pool that names the two
-- endpoints. A negative discriminant gives an empty interval.
def contains (h : Hash) (s : Store) (u d step point : Word) : Option (Bool × Store) := do
  match compute h s u d step with
  | none => return (false,s)
  | some (lo,hi,t) =>
    let below ← lessSigned t point lo
    let above ← lessSigned t hi point
    return (!below && !above,t)

theorem membership (ok : History h s) (room : s.values.size + 10 ≤ radix)
    {u d step point : Word} {center disc k x}
    (origin : Live s u center) (value : Live s d disc) (divisor : Live s step k)
    (arg : Live s point x) (pos : 0 < k) :
    ∃ t, contains h s u d step point = some (decide ((k*x-center)*(k*x-center) ≤ disc),t) ∧
      Growth h s t 10 := by
  have call := compute_ok ok room origin value divisor pos
  rw [contains]
  cases made : compute h s u d step with
  | none =>
    rw [made,Spec] at call
    have square : 0 ≤ (k*x-center)*(k*x-center) := by rw [← Int.natAbs_mul_self];omega
    exact ⟨s,by simp [show ¬(k*x-center)*(k*x-center) ≤ disc by omega],Growth.refl ok _⟩
  | some data =>
    obtain ⟨lo,hi,t⟩ := data
    rw [made,Spec] at call
    obtain ⟨sign,growth,left,right⟩ := call
    have v := arg.kept growth.same
    refine ⟨t,?_,growth⟩
    simp only [less growth.live v left,less growth.live right v,bind,Option.bind,pure,
      Option.some.injEq,Prod.mk.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp [← rounded pos sign center x]

-- Preserve the closed upper interval and remove the closed region
-- where the square is strictly below the lower endpoint.
def band (h : Hash) (s : Store) (u k low high point : Word) := do
  let (outer,t) ← contains h s u high k point
  let (cut,v) ← operation h t .sub low (single 1)
  let (inner,last) ← contains h v u cut k point
  return (outer && !inner,last)

theorem band_ok (ok : History h s) (room : s.values.size + 21 ≤ radix)
    {u step low high point : Word} {center k l r x}
    (origin : Live s u center) (divisor : Live s step k)
    (lower : Live s low l) (upper : Live s high r) (arg : Live s point x) (pos : 0 < k) :
    let z := k*x-center
    ∃ t, band h s u step low high point = some (decide (l ≤ z*z ∧ z*z ≤ r),t) ∧
      Growth h s t 21 := by
  obtain ⟨t,made,outer⟩ := membership ok (by omega) origin upper divisor arg pos
  have size := outer.limit
  obtain ⟨cut,v,next,loaded,more⟩ :=
    applied outer.live (by omega) .sub (lower.kept outer.same) (literal t 1)
  have passed := outer.compose more
  have capacity := passed.limit
  have adjusted : Live v cut (l-1) := loaded
  obtain ⟨last,final,inner⟩ := membership more.live (by omega)
    (origin.kept passed.same) adjusted (divisor.kept passed.same) (arg.kept passed.same) pos
  refine ⟨last,?_,passed.compose inner⟩
  simp only [band,made,next,final,bind,Option.bind,pure,
    Option.some.injEq,Prod.mk.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

-- Instantiating center = -b and step = 2*a gives the solver's
-- collected polynomial, including steps larger than a host word.
theorem polynomial (ok : History h s) (room : s.values.size + 21 ≤ radix)
    {u step low high point : Word} {a b l r x : Int}
    (origin : Live s u (-b)) (divisor : Live s step (2*a))
    (lower : Live s low (QuadraticBounds.disc a b l))
    (upper : Live s high (QuadraticBounds.disc a b r))
    (arg : Live s point x) (pos : 0 < a) :
    let z := QuadraticBounds.term a b x
    ∃ t, band h s u step low high point = some (decide (l ≤ z ∧ z ≤ r),t) ∧
      Growth h s t 21 := by
  obtain ⟨t,call,more⟩ := band_ok ok room origin divisor lower upper arg (by omega)
  refine ⟨t,?_,more⟩
  rw [call]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,QuadraticBounds.band_iff pos,QuadraticBounds.window_iff pos,
    Int.sub_neg]
  omega

-- The same center in the coordinate of the first operand gives a
-- product of two signed unit-affine views. Reflection interchanges
-- the two discriminants.
theorem affine (ok : History h s) (room : s.values.size + 21 ≤ radix)
    {u low high point : Word} {f : AffineView.View} {l r x : Int}
    (origin : Live s u (f.inverse.eval 0))
    (lower : Live s low (f.discriminant (if f.reflected then r else l)))
    (upper : Live s high (f.discriminant (if f.reflected then l else r)))
    (arg : Live s point x) :
    ∃ t, band h s u (single 2) low high point =
      some (decide (l ≤ x*f.eval x ∧ x*f.eval x ≤ r),t) ∧ Growth h s t 21 := by
  have two : Live s (single 2) 2 := literal _ _
  obtain ⟨t,call,more⟩ := band_ok ok room origin two lower upper arg (by decide)
  refine ⟨t,?_,more⟩
  rw [call]
  congr 2
  apply Bool.eq_iff_iff.mpr
  have square := (f.square_iff x (x*f.eval x)).mp rfl
  simp only [decide_eq_true_eq,square]
  cases flag : f.reflected <;> simp [AffineView.View.discriminant,flag] <;> omega

#print axioms compute_ok
#print axioms membership
#print axioms band_ok
#print axioms polynomial
#print axioms affine
end No.WordPool.Centered

import PooledCalc
import AnswerDecimal

/- Euclidean division of language integers. The pool first assigns
   the signed quotient of the magnitudes. A negative dividend with
   nonzero residue also assigns a corrected quotient. Both allocations
   must remain in the history until rewind. -/
namespace No.WordPool.Arithmetic
open AnswerKey SharedCalc.Pooled

structure DivMod (x d q r : Magnitude) : Prop where
  qTrim : (Digits.pooled q).Valid
  rTrim : (Digits.pooled r).Valid
  quotient : number q = number x / number d
  remainder : number r = number x % number d

def shortDivide (x : Magnitude) (d : UInt32) : Magnitude × Magnitude :=
  let (qs,r) := divideLimb d x
  (normalize qs,if r.toUInt32 = 0 then [] else [r.toUInt32])

theorem short_ok (x : Magnitude) {d : UInt32} (pos : 0 < d.toNat) :
    let (q,r) := shortDivide x d
    DivMod x [d] q r := by
  have done := divideLimb_exact d pos x
  have digit (i : UInt32) : number [i] = i.toNat := by
    simp [number,Digits.magnitude,Limbs.value]
  rw [shortDivide]
  cases result : divideLimb d x with
  | mk q r =>
    rw [result] at done
    obtain ⟨trim,quo,rem,fit⟩ := done
    refine ⟨trim,?_,by rw [digit];exact quo,?_⟩
    · split
      · simp [Digits.Valid,LimbOrder.Trimmed]
      · next nonzero =>
        simpa [Digits.Valid,LimbOrder.Trimmed,← UInt32.toNat_inj] using nonzero
    · rw [digit]
      change _ = magnitude x % d.toNat
      rw [← rem,← fit]
      split
      · next zero => rw [zero];rfl
      · exact digit _

def adjust (n : Int) (negativeDivisor : Bool) :=
  if negativeDivisor then n+1 else n-1

private theorem signed_result {x y q r : Magnitude} (law : DivMod x y q r)
    (pos : 0 < number y) (sx sy : Bool) :
    let a := integer x sx
    let b := integer y sy
    let t := integer q (sx != sy)
    let shift := sx && !r.isEmpty
    a / b = (if shift then adjust t sy else t) ∧
      a % b = (if shift then ((number y - number r : Nat) : Int) else number r) := by
  have small : number r < number y := by rw [law.remainder];exact Nat.mod_lt _ pos
  have nz : r.isEmpty = false ↔ 0 < number r := by
    constructor
    · intro live
      exact LimbOrder.lower (base:=base) (i:=0) (by decide) law.rTrim
        (by simpa [List.length_pos_iff] using live)
    · intro nonzero
      by_cases empty : r = []
      · rw [empty] at nonzero;contradiction
      · simp [empty]
  have arith : (number r : Int) + (number y : Int) * number q = number x := by
    rw [law.quotient,law.remainder,← Int.natCast_mul,← Int.natCast_add,Nat.mod_add_div]
  have plus : 0 < integer y false := by simp [integer,pos]
  have minus : integer y true < 0 := by simp [integer,pos]
  dsimp only
  cases sy with
  | false =>
    rw [Int.ediv_emod_unique plus]
    cases sx <;> by_cases empty : 0 < number r <;>
      simp [integer,nz,empty,adjust,Int.mul_sub,Int.mul_neg,Int.ofNat_sub (Nat.le_of_lt small)] <;> omega
  | true =>
    rw [Int.ediv_emod_unique' minus]
    cases sx <;> by_cases empty : 0 < number r <;>
      simp [integer,nz,empty,adjust,Int.mul_add,Int.neg_mul,Int.mul_neg,
        Int.ofNat_sub (Nat.le_of_lt small)] <;> omega

variable {s t : Store} {h : Hash} {a b : Word} {x y : Cell}

private theorem issued (live : History h s) (room : s.values.size < radix)
    {xs : Magnitude} (trim : (Digits.pooled xs).Valid) (negative : Bool) :
    let (w,t) := s.assign h xs negative
    Holds t ⟨w,false⟩ (integer xs negative,false) ∧ Growth h s t 1 := by
  have event := allocated live room (integer xs negative,false)
  rw [materialize_eq,← assign_eq h s trim] at event
  exact event

private def correction (h : Hash) (s : Store) (w : Word) (sy : Bool) :=
  if sy then add h s w (single 1) else sub h s w (single 1)

private theorem correction_eq (live : History h s) (room : s.values.size < radix)
    {w n} (seen : Holds s ⟨w,false⟩ (n,false)) (sy) :
    ∃ z t, correction h s w sy = some (z,t) ∧ Holds t ⟨z,false⟩ (adjust n sy,false) ∧
      Growth h s t 1 := by
  obtain ⟨size,c,read,eq⟩ := seen
  have exact : c.value = n := congrArg Prod.fst eq
  let one := field false false (.inline (single 1))
  have found : WordPool.read s.values (single 1) false = some one := rfl
  have event := allocated live room (adjust n sy,false)
  rw [materialize_eq] at event
  refine ⟨_,_,?_,event⟩
  have unit : one.value = 1 := rfl
  cases sy <;> simp [correction,adjust,add_eq live room size rfl read found,
      sub_eq live room size rfl read found,exact,unit]

-- A successful call preserves both handles and is reversible at
-- any earlier mark. Division by zero performs no assignments.
def Division (h : Hash) (s : Store) (x y : Int) : Option (Word × Word × Store) → Prop
  | none => y = 0
  | some (q,r,t) => y ≠ 0 ∧ Growth h s t 3 ∧
      Holds t ⟨q,false⟩ (x/y,false) ∧ Holds t ⟨r,false⟩ (x%y,false)

def signedDivide (h : Hash) (s : Store) (y q r : Magnitude) (sx sy : Bool) :
    Option (Word × Word × Store) := do
  let (quo,t) := s.assign h q (sx != sy)
  if sx && !r.isEmpty then
    let (v,u) ← correction h t quo sy
    let (rem,final) := u.assign h (difference y r) false
    return (v,rem,final)
  else
    let (rem,final) := t.assign h r false
    return (quo,rem,final)

private theorem finish_eq (live : History h s) (room : s.values.size + 3 ≤ radix)
    {x y q r : Magnitude} (valid : (Digits.pooled y).Valid)
    (pos : 0 < number y) (law : DivMod x y q r) (sx sy) :
    Division h s (integer x sx) (integer y sy) (signedDivide h s y q r sx sy) := by
  have nz : integer y sy ≠ 0 := by cases sy <;> simp [integer] <;> omega
  obtain ⟨quot,rem⟩ := signed_result law pos sx sy
  have initial := issued live (by omega) law.qTrim (sx != sy)
  rw [signedDivide]
  cases made : s.assign h q (sx != sy) with
  | mk w t =>
    rw [made] at initial
    obtain ⟨word,grow⟩ := initial
    have size := grow.limit
    dsimp only at quot rem ⊢
    split
    · next floor =>
      rw [if_pos floor] at quot rem
      obtain ⟨corrected,u,updated,right,more⟩ := correction_eq grow.live (by omega) word sy
      have bound := more.limit
      obtain ⟨trim,eq⟩ := difference_ok valid law.rTrim
      have final := issued more.live (by omega) trim false
      have small : number r < number y := by rw [law.remainder];exact Nat.mod_lt _ pos
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt small),Nat.add_zero] at eq
      simp only [updated,bind,Option.bind,pure]
      cases last : u.assign h (difference y r) false with
      | mk residual v =>
        rw [last] at final
        obtain ⟨value,endState⟩ := final
        rw [Division,quot,rem,← eq]
        exact ⟨nz,(grow.compose more).compose endState,right.kept endState.same,value⟩
    · next straight =>
      rw [if_neg straight] at quot rem
      have final := issued grow.live (by omega) law.rTrim false
      cases last : t.assign h r false with
      | mk residual v =>
        rw [last] at final
        obtain ⟨value,endState⟩ := final
        have full := grow.compose endState
        simp only [Division,quot,rem]
        exact ⟨nz,⟨full.live,full.same,full.monotone,
          Nat.le_trans full.limit (by omega),full.rewind⟩,word.kept endState.same,value⟩

private theorem single_iff {w : Word} {n : UInt64} (ok : singleValue w = some n) :
    w = single n := by
  match w with
  | [x,y,z,t] =>
    rw [singleValue] at ok
    split at ok <;> try contradiction
    next zero =>
      obtain ⟨rfl,rfl,rfl⟩ := zero
      cases ok
      rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => contradiction

theorem native (live : History h s) (u v : UInt64) (nz : 0 < v.toNat) :
    Division h s (u.toNat : Int) (v.toNat : Int) (some (single (u/v),single (u%v),s)) := by
  have holds (n : UInt64) : Holds s ⟨single n,false⟩ (n.toNat,false) :=
    ⟨rfl,field false false (.inline (single n)),rfl,Prod.ext (congrArg Int.ofNat (single_exact n).1) rfl⟩
  refine ⟨by omega,Growth.refl live _,?_,?_⟩
  · simpa [UInt64.toNat_div] using holds (u/v)
  · simpa [UInt64.toNat_mod] using holds (u%v)

abbrev Wide := Magnitude → Magnitude → Magnitude × Magnitude

def dispatch (wide : Wide) (x y : Magnitude) :=
  match y with
  | [d] => shortDivide x d
  | _ => wide x y

private def general (wide : Wide) (h : Hash) (s : Store) (a b : Word) :
    Option (Word × Word × Store) := do
  let x ← read s.values a false
  let y ← read s.values b false
  let (q,r) := dispatch wide (unpack x) (unpack y)
  signedDivide h s (unpack y) q r (negative x) (negative y)

def divide (wide : Wide) (h : Hash) (s : Store) (a b : Word) :
    Option (Word × Word × Store) :=
  if b = single 0 then none else
    match singleValue a,singleValue b with
    | some u,some v => some (single (u/v),single (u%v),s)
    | _,_ => general wide h s a b

-- With two single words neither the magnitude algorithm nor any
-- free pool address is needed. The denominator may itself be zero.
theorem single_divide (live : History h s) (u v : UInt64) (wide : Wide) :
    Division h s (u.toNat : Int) (v.toNat : Int) (divide wide h s (single u) (single v)) := by
  rw [divide,(single_exact u).2,(single_exact v).2]
  by_cases empty : v = 0
  · subst v;rw [if_pos rfl];rfl
  · rw [if_neg (by simp [single,empty])]
    have nonzero : v.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using empty
    exact native live _ _ (Nat.pos_of_ne_zero nonzero)

-- An arbitrary-width magnitude algorithm owes a law only for
-- divisors with two or more limbs that reach the fallback.
def Handles (wide : Wide) (a b : Word) (x y : Cell) :=
  (singleValue a = none ∨ singleValue b = none) → 1 < (unpack y).length →
    let (q,r) := wide (unpack x) (unpack y)
    DivMod (unpack x) (unpack y) q r

private theorem dispatch_ok {wide : Wide} {xs ys : Magnitude} (pos : 0 < number ys)
    (long : 1 < ys.length → let (q,r) := wide xs ys; DivMod xs ys q r) :
    let (q,r) := dispatch wide xs ys
    DivMod xs ys q r := by
  match ys with
  | [] => contradiction
  | [d] =>
    have inside : 0 < d.toNat := by simpa [number,Digits.magnitude,Limbs.value] using pos
    exact short_ok xs inside
  | _::_::_ => exact long (by simp)

theorem divide_ok (live : History h s) (room : s.values.size + 3 ≤ radix)
    (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y)
    {wide : Wide} (complete : Handles wide a b x y) :
    Division h s x.value y.value (divide wide h s a b) := by
  have zero : b = single 0 ↔ y.value = 0 :=
    live.same sb (b:=single 0) rfl rb (y:=field false false (.inline (single 0))) rfl
  rw [divide]
  split
  · next hit => exact zero.mp hit
  next nonzero =>
    have nz := mt zero.mpr nonzero
    have slow (fallback : singleValue a = none ∨ singleValue b = none) :
        Division h s x.value y.value (general wide h s a b) := by
      have first := (unpack_ok (live.canonical ra)).2
      obtain ⟨trim,last⟩ := unpack_ok (live.canonical rb)
      have pos : 0 < number (unpack y) := by
        rw [← last,integer] at nz
        split at nz <;> omega
      have law := dispatch_ok pos (complete fallback)
      rw [general,ra,rb,← first,← last]
      cases made : dispatch wide (unpack x) (unpack y) with
      | mk q r =>
        rw [made] at law
        simp only [bind,Option.bind,made]
        exact finish_eq live room trim pos law _ _
    cases u : singleValue a with
    | none => exact slow (.inl u)
    | some left =>
      cases v : singleValue b with
      | none => exact slow (.inr v)
      | some right =>
        obtain rfl := single_iff u
        obtain rfl := single_iff v
        rw [single_value ra,single_value rb]
        rw [single_value rb] at nz
        exact native live left right (by omega)

-- At the new single-limb boundary nothing depends on the supplied
-- fallback. Negative and zero denominators take their ordinary paths.
theorem small_divisor (live : History h s) (room : s.values.size + 3 ≤ radix)
    (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y)
    (small : y.value.natAbs < base) (wide : Wide) :
    Division h s x.value y.value (divide wide h s a b) := by
  apply divide_ok live room sa sb ra rb
  intro _ long
  obtain ⟨valid,meaning⟩ := unpack_ok (live.canonical rb)
  have lower : base ≤ number (unpack y) := by
    simpa using LimbOrder.lower (by decide : 0 < base) valid
      (show 1 < ((unpack y).map UInt32.toNat).length by simpa)
  rw [← meaning,integer] at small
  split at small <;> omega

#print axioms short_ok
#print axioms native
#print axioms single_divide
#print axioms divide_ok
#print axioms small_divisor
end No.WordPool.Arithmetic

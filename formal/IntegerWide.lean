import IntegerDivide
import IntegerInput

/- Binary long division in numbers/src/nat.rs. The outer traversal
   visits the mutable numerator from its most significant limb down.
   All bit positions are local to one limb, on either host width. -/
namespace No.WordPool.Binary
open AnswerKey Arithmetic

def bit (x : UInt32) (i : Nat) := (x >>> i.toUInt32) &&& 1
def inject (x b : UInt32) := (x <<< 1) ||| b

private theorem bit_ok (x : UInt32) {i} (small : i < 32) :
    (bit x i).toNat = x.toNat / 2^i % 2 := by
  have cast : i.toUInt32.toNat = i := by
    rw [Nat.toUInt32,UInt32.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  rw [bit,UInt32.toNat_and,UInt32.toNat_shiftRight,cast,Nat.mod_eq_of_lt small,
    Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _

private theorem inject_ok (x : UInt32) {b : UInt32} (small : b.toNat < 2) :
    (inject x b).toNat = (x.toNat*2+b.toNat)%base := by
  rw [inject,UInt32.toNat_or,UInt32.toNat_shiftLeft,Nat.shiftLeft_eq]
  change (x.toNat * 2 % base ||| b.toNat) = _
  have eq : x.toNat*2%base = 2^1 * (x.toNat%2^31) := by unfold base;omega
  rw [eq,← Nat.two_pow_add_eq_or_of_lt (show b.toNat < 2^1 from small)]
  unfold base
  omega

def slide : Magnitude → UInt32 → Magnitude
  | [],c => if c = 0 then [] else [c]
  | x::xs,c => inject x c :: slide xs (x >>> 31)

-- A shift and its propagated high bit implement the already checked
-- carry recurrence for multiplier two.
private theorem slide_eq (xs : Magnitude) {b : UInt32} (small : b.toNat < 2) :
    slide xs b = Numeral.push 2 xs b.toUInt64 := by
  induction xs generalizing b with
  | nil => simp [slide,Numeral.push,← UInt64.toNat_inj,← UInt32.toNat_inj]
  | cons x xs ih =>
    let z := x.toUInt64 * 2 + b.toUInt64
    have total : z.toNat = x.toNat*2 + b.toNat := by
      unfold z
      rw [UInt64.toNat_add,UInt64.toNat_mul,UInt32.toNat_toUInt64,UInt32.toNat_toUInt64]
      have fit := x.toNat_lt
      change (x.toNat*2 % 2^64 + b.toNat)%2^64 = _
      omega
    have low : inject x b = z.toUInt32 := by
      rw [← UInt32.toNat_inj,inject_ok x small,UInt64.toNat_toUInt32,total]
    have hi : (x >>> 31).toNat = x.toNat / 2^31 := by
      rw [UInt32.toNat_shiftRight,Nat.shiftRight_eq_div_pow];rfl
    have upper : (x >>> 31).toUInt64 = z >>> 32 := by
      rw [← UInt64.toNat_inj,UInt32.toNat_toUInt64,hi,UInt64.toNat_shiftRight,
        Nat.shiftRight_eq_div_pow,total]
      change _ = (x.toNat*2+b.toNat)/2^32
      omega
    have fit : (x >>> 31).toNat < 2 := by rw [hi];have := x.toNat_lt;omega
    rw [slide,Numeral.push,low,ih fit,upper]

private theorem slide_ok {r : Magnitude} (valid : (Digits.pooled r).Valid)
    {b : UInt32} (small : b.toNat < 2) :
    (Digits.pooled (slide r b)).Valid ∧ number (slide r b) = number r*2+b.toNat := by
  obtain ⟨trim,same⟩ := digits_exact (number r)
  have hit := magnitude_unique valid trim same.symm
  have eq : slide r b = digits (number r*2+b.toNat) := by
    rw [slide_eq _ small]
    conv => lhs; rw [hit]
    exact Numeral.push_eq (by decide) (by simpa) _
  rw [eq]
  exact digits_exact _

def step (d r : Magnitude) (b : UInt32) : UInt32 × Magnitude :=
  let twice := slide r b
  if smaller twice d then (0,twice) else (1,difference twice d)

variable {d r : Magnitude}

theorem step_ok (den : (Digits.pooled d).Valid) (rem : (Digits.pooled r).Valid)
    (low : number r < number d) {b : UInt32} (small : b.toNat < 2) :
    let (q,t) := step d r b
    q.toNat < 2 ∧ (Digits.pooled t).Valid ∧ number t < number d ∧
      number t + number d * q.toNat = number r*2 + b.toNat := by
  obtain ⟨ok,eq⟩ := slide_ok rem small
  rw [step]
  by_cases below : smaller (slide r b) d
  · rw [if_pos below]
    have less := (smaller_iff ok den).mp below
    exact ⟨by decide,ok,less,by simpa⟩
  · rw [if_neg below]
    have ge := Nat.le_of_not_gt (mt (smaller_iff ok den).mpr below)
    obtain ⟨valid,diff⟩ := difference_ok ok den
    exact ⟨by decide,valid,by omega,by simp;omega⟩

def limb (d : Magnitude) (x : UInt32) :
    Nat → UInt32 → Magnitude → UInt32 × Magnitude
  | 0,q,r => (q,r)
  | k+1,q,r =>
    let (digit,t) := step d r (bit x k)
    limb d x k (inject q digit) t

-- The accumulator holds exactly the quotient bits produced so far.
-- The lowest k bits of x have not yet been read, so this update
-- cannot shift out a nonzero quotient bit.
theorem limb_ok (den : (Digits.pooled d).Valid) (rem : (Digits.pooled r).Valid)
    (low : number r < number d) (x : UInt32) {q : UInt32} {k : Nat}
    (bound : k ≤ 32) (fits : q.toNat < 2^(32-k)) :
    let (out,t) := limb d x k q r
    (Digits.pooled t).Valid ∧ number t < number d ∧
      number t + number d*out.toNat =
        2^k*(number r + number d*q.toNat) + x.toNat % 2^k := by
  induction k generalizing r q with
  | zero => exact ⟨rem,low,by simp [Nat.mod_one]⟩
  | succ k ih =>
    have index : k < 32 := by omega
    have digit := bit_ok x index
    have one := step_ok den rem low (b:=bit x k) (by rw [digit];omega)
    rw [limb]
    cases call : step d r (bit x k) with
    | mk v t =>
      rw [call] at one
      obtain ⟨small,valid,inside,total⟩ := one
      have width : 32-k = 32-(k+1)+1 := by omega
      have enough : q.toNat * 2 + v.toNat < 2^(32-k) := by
        rw [width,Nat.pow_succ];omega
      have exact : (inject q v).toNat = q.toNat*2+v.toNat := by
        rw [inject_ok _ small,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le enough
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le 32 k)))]
      have row := ih valid inside (q:=inject q v) (by omega) (by rwa [exact])
      have split : number t + number d*(inject q v).toNat =
          2*(number r + number d*q.toNat) + (bit x k).toNat := by
        rw [exact,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc (number d) q.toNat,
          Nat.mul_comm (number d*q.toNat) 2]
        omega
      dsimp only at row ⊢
      rw [split,digit,Nat.mul_add (2^k),← Nat.mul_assoc] at row
      rw [Nat.pow_succ,Nat.mod_mul]
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using row

-- Unwind from the most significant end. Each position is read once
-- as numerator and then holds the corresponding quotient limb.
def rows (d : Magnitude) : Magnitude → Magnitude × Magnitude
  | [] => ([],[])
  | x::xs =>
    let (qs,r) := rows d xs
    let (q,t) := limb d x 32 0 r
    (q::qs,t)

private theorem cons (x : UInt32) (xs) :
    number (x::xs) = x.toNat + base*number xs := rfl

theorem rows_ok (den : (Digits.pooled d).Valid) (pos : 0 < number d) (xs) :
    let (qs,r) := rows d xs
    qs.length = xs.length ∧ (Digits.pooled r).Valid ∧ number r < number d ∧
      number r + number d*number qs = number xs := by
  induction xs with
  | nil =>
    exact ⟨rfl,by simp [Digits.Valid,LimbOrder.Trimmed],pos,by
      simp [number,Digits.magnitude,Limbs.value]⟩
  | cons x xs ih =>
    rw [rows]
    cases batch : rows d xs with
    | mk qs r =>
      rw [batch] at ih
      obtain ⟨size,trim,low,eq⟩ := ih
      have next := limb_ok den trim low x (q:=0) (k:=32) (by decide) (by decide)
      dsimp only
      cases done : limb d x 32 0 r with
      | mk u t =>
        rw [done] at next
        obtain ⟨valid,inside,exact⟩ := next
        refine ⟨by simp [size],valid,inside,?_⟩
        change number t + number d*u.toNat =
          base*(number r + number d*0) + x.toNat%base at exact
        rw [Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt x.toNat_lt] at exact
        rw [cons,cons,← eq,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (number d) base]
        dsimp only
        rw [← Nat.add_assoc,exact]
        ac_rfl

def wide (xs ys : Magnitude) : Magnitude × Magnitude :=
  let (qs,r) := rows ys xs
  (normalize qs,r)

theorem exact (den : (Digits.pooled d).Valid) (pos : 0 < number d) (xs) :
    let (qs,r) := wide xs d
    DivMod xs d qs r := by
  have result := rows_ok den pos xs
  rw [wide]
  cases got : rows d xs with
  | mk qs r =>
    rw [got] at result
    obtain ⟨_,valid,small,eq⟩ := result
    have both := (Nat.div_mod_unique pos).mpr ⟨eq,small⟩
    obtain ⟨trim,same⟩ := normalized qs
    exact ⟨trim,valid,same.trans both.1.symm,both.2.symm⟩

-- Discharge the remaining condition of the signed wrapper for
-- every live denominator. All zero divisors return no pair.
theorem divide_eq {h : Hash} {s : Store} (live : History h s)
    (room : s.values.size + 3 ≤ radix) {a b : Word} {x y : Cell}
    (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) :
    Division h s x.value y.value (Arithmetic.divide wide h s a b) := by
  apply divide_ok live room sa sb ra rb
  intro _ long
  have valid := (unpack_ok (live.canonical rb)).1
  apply exact valid
  exact LimbOrder.lower (base:=base) (i:=0) (by decide) valid (by simp;omega)

#print axioms step_ok
#print axioms limb_ok
#print axioms rows_ok
#print axioms exact
#print axioms divide_eq
end No.WordPool.Binary

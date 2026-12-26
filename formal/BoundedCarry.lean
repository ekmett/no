import DigitAgreement

/- Integer agreement via one biased carry chain. Each local coefficient
   is already bounded. Digit and quotient bounds remain part of the
   relation. All internal carries are private existential witnesses. -/
namespace No.BoundedCarry
open DigitAgreement

def gold : Nat := 2^64 - 2^32 + 1
def C : Nat := 2^28

def Check (base cap p n : Nat) (left right d : Nat → Nat) : Prop :=
  d 0 = cap ∧ d n = cap ∧ (∀ i ≤ n, d i < 2*cap) ∧
    ∀ i < n, (left i + d i + cap*(base-1)) % p = (right i + base*d (i+1)) % p

variable {base cap p n : Nat} {left right d : Nat → Nat}

private theorem bias (pos : 0 < base) (cap : Nat) :
    cap*(base-1) + cap = cap*base := by
  rw [← Nat.mul_succ,show (base-1).succ = base by omega]

-- The largest coefficient and both ends of the permitted carry
-- interval fit independently. This also covers dishonest carry values.
theorem bounds {l r a b : Nat} (pos : 0 < base)
    (hl : l ≤ cap*(base-1)) (hr : r ≤ cap*(base-1))
    (ha : a < 2*cap) (hb : b < 2*cap) :
    l+a+cap*(base-1) < 2*(cap*base) ∧ r+base*b < 3*(cap*base) := by
  have h := bias pos cap
  have h' := Nat.mul_lt_mul_of_pos_right hb pos
  rw [Nat.mul_assoc] at h'
  rw [Nat.mul_comm base b]
  omega

theorem local_iff {l r a b : Nat} (pos : 0 < base) (room : 3*(cap*base) ≤ p)
    (hl : l ≤ cap*(base-1)) (hr : r ≤ cap*(base-1))
    (ha : a < 2*cap) (hb : b < 2*cap) :
    (l+a+cap*(base-1)) % p = (r+base*b) % p ↔ l+a+cap*(base-1) = r+base*b := by
  obtain ⟨lo,hi⟩ := bounds pos hl hr ha hb
  rw [Nat.mod_eq_of_lt (by omega : l+a+cap*(base-1) < p),
    Nat.mod_eq_of_lt (by omega : r+base*b < p)]

def rhs (q y k j : Nat) := digit B y j + k * digit B q j

def Rows (s : Nat → Nat) (q y : Nat) :=
  ∃ k < C, ∃ d, Check B C gold 8 s (rhs q y k) d

-- Normalize each side separately to construct an honest witness.
def carry (base : Nat) (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (s i + carry base s i) / base

private def low (base : Nat) (s : Nat → Nat) (i : Nat) :=
  (s i + carry base s i) % base

private theorem step (base : Nat) (s : Nat → Nat) (i : Nat) :
    s i + carry base s i = low base s i + base*carry base s (i+1) :=
  (Nat.mod_add_div _ _).symm

private theorem carry_lt (pos : 0 < base) (hc : 0 < cap)
    (ok : ∀ i < n, left i ≤ cap*(base-1)) (i : Nat) (le : i ≤ n) :
    carry base left i < cap := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    rw [carry,Nat.div_lt_iff_lt_mul pos,← bias pos cap]
    exact Nat.add_lt_add_of_le_of_lt (ok i le) (ih (by omega))

-- d is cap plus the difference of the two ordinary carries.
def witness (base cap : Nat) (left right : Nat → Nat) (i : Nat) :=
  cap + carry base left i - carry base right i

theorem interval {a b : Nat} (ha : a < cap) (hb : b < cap) :
    0 < cap+a-b ∧ cap+a-b < 2*cap ∧ cap+a-b+b = cap+a := by omega

private theorem normalize (base : Nat) (s : Nat → Nat) (n : Nat) :
    pack base s n = pack base (low base s) n + carry base s n * base^n := by
  induction n with
  | zero => simp [pack,carry]
  | succ n ih =>
    have row := congrArg (· * base^n) (step base s n)
    rw [pack,pack,ih,Nat.pow_succ]
    grind

-- Congruences are used only after bounding both representatives.
-- The prefix invariant also makes the two endpoint conditions explicit.
theorem sound (pos : 0 < base) (room : 3*(cap*base) ≤ p)
    (hl : ∀ i < n, left i ≤ cap*(base-1)) (hr : ∀ i < n, right i ≤ cap*(base-1))
    (hit : Check base cap p n left right d) :
    pack base left n = pack base right n := by
  obtain ⟨first,last,bound,rows⟩ := hit
  have prefixes (i : Nat) (le : i ≤ n) :
      pack base left i + cap * base^i = pack base right i + d i * base^i := by
    induction i with
    | zero => rw [first]; rfl
    | succ i ih =>
      have row := (local_iff pos room (hl i le) (hr i le)
        (bound i (by omega)) (bound (i+1) le)).mp (rows i le)
      have weighted := congrArg (· * base^i) row
      have shift := congrArg (· * base^i) (bias pos cap)
      have pre := ih (by omega)
      rw [pack,pack,Nat.pow_succ]
      grind
  have eq := prefixes n (Nat.le_refl n)
  rw [last] at eq
  exact Nat.add_right_cancel eq

theorem complete (pos : 0 < base) (hc : 0 < cap)
    (hl : ∀ i < n, left i ≤ cap*(base-1)) (hr : ∀ i < n, right i ≤ cap*(base-1))
    (same : pack base left n = pack base right n) :
    Check base cap p n left right (witness base cap left right) := by
  have digits (s : Nat → Nat) (i : Nat) (_ : i < n) : low base s i < base := Nat.mod_lt _ pos
  rw [normalize,normalize base right] at same
  have last := congrArg (· / base^n) same
  simp only [Nat.add_mul_div_right _ _ (Nat.pow_pos pos),
    Nat.div_eq_of_lt (pack_lt (digits left)),Nat.div_eq_of_lt (pack_lt (digits right)),
    Nat.zero_add] at last
  rw [last] at same
  have eq := pack_injective (digits left) (digits right) (Nat.add_right_cancel same)
  have range (i : Nat) (le : i ≤ n) :=
    interval (carry_lt pos hc hl i le) (carry_lt pos hc hr i le)
  refine ⟨by simp [witness,carry],by simp [witness,last],fun i le => (range i le).2.1,?_⟩
  intro i hi
  apply congrArg (· % p)
  have a := (range i (by omega)).2.2
  have b := congrArg (base * ·) (range (i+1) hi).2.2
  have l := step base left i
  have r := step base right i
  rw [eq i hi] at l
  have shift := bias pos cap
  unfold witness
  grind

theorem check_iff (pos : 0 < base) (hc : 0 < cap) (room : 3*(cap*base) ≤ p)
    (hl : ∀ i < n, left i ≤ cap*(base-1)) (hr : ∀ i < n, right i ≤ cap*(base-1)) :
    (∃ d, Check base cap p n left right d) ↔ pack base left n = pack base right n :=
  ⟨fun ⟨_,hit⟩ => sound pos room hl hr hit,fun same => ⟨_,complete pos hc hl hr same⟩⟩

variable {q y k : Nat} {x c : Nat → Nat}

theorem room : 3*(C*B) < gold := by decide

-- The value digit matters when the quotient is at its upper limit.
theorem rhs_bound (q y : Nat) (limit : k < C) (j : Nat) :
    rhs q y k j ≤ C*(B-1) := by
  have bound (u : Nat) : digit B u j ≤ B-1 :=
    Nat.le_pred_of_lt (digit_lt (by decide : 0 < B) u j)
  exact Nat.le_trans (Nat.add_le_add (bound y) (Nat.mul_le_mul_left k (bound q)))
    (by rw [Nat.add_comm,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ limit)

theorem rhs_pack (size : q < 2^254) (canonical : y < q) (k : Nat) :
    pack B (rhs q y k) 8 = y + k*q := by
  have eq (m : Nat) : pack B (rhs q y k) m =
      pack B (digit B y) m + k * pack B (digit B q) m := by
    induction m with
    | zero => simp [pack]
    | succ m ih =>
      rw [pack,pack,pack,ih,rhs]
      grind
  have fit : q < B^8 := Nat.lt_trans size (by decide)
  rw [eq,pack_digit B (Nat.lt_trans canonical fit),pack_digit B fit]

theorem fixed_iff {s : Nat → Nat} (size : q < 2^254) (canonical : y < q) (limit : k < C)
    (small : ∀ j < 8, s j ≤ C*(B-1)) :
    (∃ d, Check B C gold 8 s (rhs q y k) d) ↔ pack B s 8 = y + k*q := by
  rw [check_iff (by decide) (by decide) (Nat.le_of_lt room) small
    (fun j _ => rhs_bound q y limit j),rhs_pack size canonical]

theorem agreement (pos : 0 < q) (size : q < 2^254) (canonical : y < q)
    (coeff : ∀ i < n, c i < q) (small : mass x n < 2^28) :
    total x c n % q = y ↔ Rows (partialSum B x c n) q y := by
  rw [DigitAgreement.agreement pos size canonical coeff small,Rows]
  apply exists_congr
  intro j
  exact and_congr_right fun limit =>
    (fixed_iff size canonical limit (fun i _ => partial_bound x c n i small)).symm

theorem bytes (pos : 0 < q) (size : q < 2^254) (canonical : y < q)
    (coeff : ∀ i < n, c i < q) (count : n ≤ 2^20) (byte : ∀ i < n, x i < 256) :
    total x c n % q = y ↔ Rows (partialSum B x c n) q y := by
  have bound := mass_le (limit:=255) (x:=x) (n:=n) (fun i hi => Nat.le_pred_of_lt (byte i hi))
  exact agreement pos size canonical coeff
    (Nat.lt_of_le_of_lt (Nat.le_trans bound (Nat.mul_le_mul_left _ count)) (by decide))

private instance (base cap p n : Nat) (l r d : Nat → Nat) : Decidable (Check base cap p n l r d) := by
  unfold Check
  infer_instance

-- Both extremal signed differences at one internal boundary.
#guard
  let l := fun i : Nat => if i = 0 then (C-1)*B else 0
  let r := fun i : Nat => if i = 1 then C-1 else 0
  let high := witness B C l r
  let low := witness B C r l
  high 1 == 2*C-1 && low 1 == 1 &&
    decide (Check B C gold 8 l r high) && decide (Check B C gold 8 r l low) &&
    !decide (Check B C gold 8 l r (fun _ => C))

-- Both ordinary carries may still be nonzero above the eighth digit.
#guard
  let q := 2^254-1
  let r := rhs q (B-1) (C-1)
  r 0 == C*(B-1) && carry B r 8 == 2^26-1 && decide (Check B C gold 8 r r (witness B C r r))

-- Empty input. The endpoint prevents a spurious multiple of B^8.
#guard
  let z := partialSum B (fun _ => 255) (fun _ => 1) 0
  let over := fun j : Nat => if j = 7 then B else 0
  decide (Check B C gold 8 z (rhs 1 0 0) (fun _ => C)) &&
    !decide (Check B C gold 8 over z (witness B C over z))

#print axioms local_iff
#print axioms sound
#print axioms complete
#print axioms fixed_iff
#print axioms agreement
#print axioms bytes
end No.BoundedCarry

import GoldTrace
import Selector

/- Goldilocks row relation for a digit-split request. Every cell of
   the private quotient and the nine biased carries is a field bit.
   The terminal row reads the last running sums directly. -/
namespace No.EarlyTrace
open DigitAgreement BoundedCarry

variable {G : Type} [Lean.Grind.Field G]

-- Only the first n bit positions occur. Expansion uses public powers
-- of two, so each resulting value is linear in the private columns.
def value (e : Air.Encoding G gold) (u : Nat → G) : Nat → G
  | 0 => 0
  | n+1 => value e u n + u n * e.cast (2^n)

def Boolean (u : Nat → G) (n : Nat) : Prop := ∀ i < n, Selector.bit (u i)

structure Witness (G : Type) where
  T : Nat → Nat → G
  k : Nat → G
  d : Nat → Nat → G

def Constraint (e : Air.Encoding G gold) (v : Nat → G) (q y : Nat) (w : Witness G) : Prop :=
  Boolean w.k 28 ∧ (∀ j ≤ 8, Boolean (w.d j) 29) ∧
  value e (w.d 0) 29 = e.cast C ∧ value e (w.d 8) 29 = e.cast C ∧
  ∀ j < 8, v j + value e (w.d j) 29 + e.cast (C*(B-1)) =
    e.cast (digit B y j) + value e w.k 28 * e.cast (digit B q j) +
      e.cast B * value e (w.d (j+1)) 29

private theorem castOne (e : Air.Encoding G gold) : e.cast 1 = 1 := by
  have nz : e.cast 1 ≠ 0 := by
    rw [← WireOpening.zero_cast e,Ne,e.eq]
    decide
  have m := e.mul 1 1
  simp at m
  grind

private theorem value_cast (e : Air.Encoding G gold) {u : Nat → G} {s : Nat → Nat}
    {n : Nat} (h : ∀ i < n, u i = e.cast (s i)) :
    value e u n = e.cast (pack 2 s n) := by
  induction n with
  | zero => rw [value,pack,WireOpening.zero_cast]
  | succ n ih =>
    rw [value,pack,e.add,e.mul,ih (fun i hi => h i (by omega)),h _ (by omega)]

open Classical in
private noncomputable def decoded (u : Nat → G) (n : Nat) :=
  pack 2 (fun i => if u i = 0 then 0 else 1) n

private theorem readBits (e : Air.Encoding G gold) {u : Nat → G} {n : Nat} (h : Boolean u n) :
    decoded u n < 2^n ∧ value e u n = e.cast (decoded u n) := by
  classical
  unfold decoded
  refine ⟨pack_lt (fun i _ => ?_),value_cast e (fun i hi => ?_)⟩
  · split <;> decide
  · rcases Selector.cases_bit (h i hi) with b | b
    · rw [if_pos b,WireOpening.zero_cast e,b]
    · rw [b,if_neg (by grind : (1:G) ≠ 0),castOne e]

def represent (e : Air.Encoding G gold) (a : Nat) (i : Nat) :=
  e.cast (digit 2 a i)

theorem writeBits (e : Air.Encoding G gold) {a n : Nat} (h : a < 2^n) :
    Boolean (represent e a) n ∧ value e (represent e a) n = e.cast a := by
  constructor
  · intro i _
    have small := digit_lt (by decide : 0 < 2) a i
    unfold represent Selector.bit
    rcases (show digit 2 a i = 0 ∨ digit 2 a i = 1 by omega) with b | b
    · rw [b,WireOpening.zero_cast]; grind
    · rw [b,castOne]; grind
  · have eq : ∀ i < n, represent e a i = e.cast (digit 2 a i) := fun _ _ => rfl
    rw [value_cast e eq,pack_digit 2 h]

private theorem equations (e : Air.Encoding G gold) {s : Nat → Nat} {v : Nat → G} {q y k : Nat}
    {d : Nat → Nat} {w : Witness G}
    (term : ∀ j < 8, v j = e.cast (s j))
    (hk : value e w.k 28 = e.cast k)
    (hd : ∀ j ≤ 8, value e (w.d j) 29 = e.cast (d j))
    (lim : ∀ j ≤ 8, d j < 2*C) :
    (value e (w.d 0) 29 = e.cast C ∧ value e (w.d 8) 29 = e.cast C ∧
     ∀ j < 8, v j + value e (w.d j) 29 + e.cast (C*(B-1)) =
       e.cast (digit B y j) + value e w.k 28 * e.cast (digit B q j) +
         e.cast B * value e (w.d (j+1)) 29) ↔
      BoundedCarry.Check B C gold 8 s (rhs q y k) d := by
  have ends (j : Nat) (h : j ≤ 8) : value e (w.d j) 29 = e.cast C ↔ d j = C := by
    have lt := Nat.lt_trans (lim j h) (by decide : 2*C < gold)
    rw [hd j h,e.eq,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by decide : C < gold)]
  rw [ends 0 (by decide),ends 8 (by decide),BoundedCarry.Check,and_iff_right lim]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => ?_
  apply forall_congr'
  intro hj
  rw [term j hj,hk,hd j (by omega),hd (j+1) hj,← e.eq,rhs]
  simp only [e.add,e.mul]

variable {e : Air.Encoding G gold} {v : Nat → G} {s c : Nat → Nat} {q y : Nat}

theorem carry_sound (term : ∀ j < 8, v j = e.cast (s j))
    {w : Witness G} (accept : Constraint e v q y w) : Rows s q y := by
  obtain ⟨bk,bd,h⟩ := accept
  obtain ⟨lt,hk⟩ := readBits e bk
  let d := fun j => decoded (w.d j) 29
  have lim : ∀ j ≤ 8, d j < 2*C := fun j hj => (readBits e (bd j hj)).1
  have hd : ∀ j ≤ 8, value e (w.d j) 29 = e.cast (d j) := fun j hj => (readBits e (bd j hj)).2
  exact ⟨_,lt,d,(equations e term hk hd lim).mp h⟩

def carryWitness (e : Air.Encoding G gold) (T : Nat → Nat → G) (k : Nat) (d : Nat → Nat) :
    Witness G :=
  ⟨T,represent e k,fun i => represent e (d i)⟩

theorem carry_bits (term : ∀ j < 8, v j = e.cast (s j)) (T : Nat → Nat → G)
    {k : Nat} {d : Nat → Nat} (lt : k < C)
    (h : BoundedCarry.Check B C gold 8 s (rhs q y k) d) :
    Constraint e v q y (carryWitness e T k d) := by
  have lim := h.2.2.1
  have digits (i : Nat) (hi : i ≤ 8) :=
    writeBits e (n:=29) (a:=d i) (lim i hi)
  obtain ⟨bk,hk⟩ := writeBits e (n:=28) (a:=k) lt
  exact ⟨bk,fun j hj => (digits j hj).1,
    (equations e (w:=carryWitness e T k d) term hk (fun j hj => (digits j hj).2) lim).mpr h⟩

theorem carry_complete (term : ∀ j < 8, v j = e.cast (s j)) (T : Nat → Nat → G)
    (ok : Rows s q y) : ∃ w : Witness G, w.T = T ∧ Constraint e v q y w := by
  obtain ⟨k,lt,d,h⟩ := ok
  exact ⟨_,rfl,carry_bits term T lt h⟩

-- The same committed bits feed each column. The verifier need not
-- know the bytes. Only the first P + 1 rows and eight limbs are read.
def Check (e : Air.Encoding G gold) (P : Nat) (v : Nat → G)
    (c : Nat → Nat) (q y : Nat) (w : Witness G) : Prop :=
  GoldTrace.Run e P v c w.T ∧ Constraint e (w.T P) q y w

open DigitRequests GoldTrace

theorem column_iff (e : Air.Encoding G gold) {b : Encoding.Bytes} {v : Nat → G}
    {c : Nat → Nat} {q y : Nat} (read : GoldTrace.Reads e b v)
    (pos : 0 < q) (size : q < 2^254) (canonical : y < q)
    (coeff : ∀ i < b.length, c i < q) (small : 255*b.length < 2^28) :
    total (byte b) c b.length % q = y ↔ ∃ w, Check e b.length v c q y w := by
  rw [BoundedCarry.agreement pos size canonical coeff (Nat.lt_of_le_of_lt (mass_bound b) small)]
  constructor
  · intro ok
    let T := fun i j => e.cast (partialSum B (byte b) c i j)
    obtain ⟨w,eq,h⟩ := carry_complete (e:=e) (v:=T b.length) (fun _ _ => rfl) T ok
    exact ⟨w,by rw [Check,eq]; exact ⟨(run_iff read).mpr fun _ _ _ _ => rfl,h⟩⟩
  · rintro ⟨w,run,h⟩
    exact carry_sound (fun _ hj => partial_eq read run (Nat.le_refl _) hj) h

open PrimeField
variable {J : Type} {Q : Modulus}

-- One Boolean table is shared across all requests. Coefficients and
-- the claimed values have canonical representatives in the late field.
def Valid (e : Air.Encoding G gold) (n : Nat) (v : Nat → G) (Q : Modulus)
    (cs : J → List (Residue Q)) (ys : J → Residue Q) (w : J → Witness G) : Prop :=
  Early e n v ∧ ∀ j, Check e n v (coeff Q (cs j)) Q.q (val Q (ys j)) (w j)

theorem linear_iff {b : Encoding.Bytes} (read : GoldTrace.Reads e b v)
    (size : Q.q < 2^254) (small : 255*b.length < 2^28)
    (cs : List (Residue Q)) (len : cs.length = b.length) (y : Residue Q) :
    (∃ w, Check e b.length v (coeff Q cs) Q.q (val Q y) w) ↔
      WireOpening.linear (encoding Q).cast cs b = y := by
  have pos : 0 < Q.q := Nat.lt_trans (by decide) Q.prime.1
  rw [← column_iff e read pos size (val_lt Q y) (fun i _ => coeff_lt Q cs i) small,
    DigitRequests.linear Q b cs len]
  exact ⟨fun h => Fin.ext h,congrArg (val Q)⟩

-- The bytes and private arithmetic witnesses are existential in this
-- statement. No opening or sampling property is inferred from the AIR.
theorem batch_iff (e : Air.Encoding G gold) (n : Nat) (v : Nat → G)
    (cs : J → List (Residue Q)) (ys : J → Residue Q)
    (size : Q.q < 2^254) (small : 255*n < 2^28) (len : ∀ j, (cs j).length = n) :
    (∃ w, Valid e n v Q cs ys w) ↔
      ∃ b : Encoding.Bytes, b.length = n ∧ GoldTrace.Reads e b v ∧
        ∀ j, WireOpening.linear (encoding Q).cast (cs j) b = ys j := by
  constructor
  · rintro ⟨w,bits,pass⟩
    obtain ⟨b,rfl,read⟩ := (early_iff e n v).mp bits
    exact ⟨b,rfl,read,fun j => (linear_iff read size small (cs j) (len j) (ys j)).mp ⟨_,pass j⟩⟩
  · rintro ⟨b,rfl,read,ok⟩
    have rows := fun j => (linear_iff read size small (cs j) (len j) (ys j)).mpr (ok j)
    exact ⟨fun j => Classical.choose (rows j),read.early,fun j => Classical.choose_spec (rows j)⟩

#print axioms carry_sound
#print axioms carry_complete
#print axioms column_iff
#print axioms linear_iff
#print axioms batch_iff
end No.EarlyTrace

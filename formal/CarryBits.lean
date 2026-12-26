import EarlyTrace
import FFT

/- One late Boolean column holds the low-first quotient bits followed
   by the seven internal biased carries. Each public correction column
   acts on these same 231 slots. The terminal sums remain unchanged. -/
namespace No.CarryBits
open DigitAgreement BoundedCarry EarlyTrace
variable {F : Type} [Lean.Grind.Field F] (e : Air.Encoding F gold) (q y : Nat)

def start (j : Nat) := 28+(j-1)*29

def weight (offset n i : Nat) :=
  if offset ≤ i ∧ i < offset+n then e.cast (2^(i-offset)) else 0

def internal (j i : Nat) :=
  if 0 < j ∧ j < 8 then weight e (start j) 29 i else 0

def correction (q j i : Nat) :=
  internal e j i - e.cast (digit B q j) * weight e 0 28 i - e.cast B * internal e (j+1) i

def endpoint (j : Nat) :=
  if 0 < j ∧ j < 8 then 0 else e.cast C

def bias (_q y j : Nat) :=
  e.cast (C*(B-1)) - e.cast (digit B y j) + endpoint e j - e.cast B * endpoint e (j+1)

def unpack (w : Witness F) (i : Nat) :=
  if i < 28 then w.k i else w.d (1+(i-28)/29) ((i-28)%29)

def materialize (T : Nat → Nat → F) (u : Nat → F) : Witness F where
  T := T
  k := u
  d j i := if 0 < j ∧ j < 8 then u (start j+i) else represent e C i

private theorem single (v : Nat → F) {n j : Nat} (lt : j < n) :
    FFT.sum n (fun i => if i = j then v i else 0) = v j := by
  induction n generalizing j v with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [FFT.sum]
      simp only [if_true,Nat.succ_ne_zero,if_false,FFT.sum_zero]
      grind
    | succ j =>
      rw [FFT.sum]
      simp only [Nat.zero_ne_add_one,if_false,Nat.succ.injEq]
      rw [ih (fun i => v (i+1)) (by omega)]
      grind

-- A block of slots contributes exactly the low-first value of the
-- corresponding Boolean column, regardless of all other slots.
theorem block (u : Nat → F) {offset n k : Nat} (room : offset+n ≤ k) :
    FFT.sum k (fun i => u i * weight e offset n i) =
      value e (fun i => u (offset+i)) n := by
  induction n with
  | zero =>
    have off (i : Nat) : weight e offset 0 i = 0 := if_neg (by omega)
    simp only [off,Lean.Grind.Semiring.mul_zero,FFT.sum_zero,value]
  | succ n ih =>
    have add (i : Nat) :
        u i * weight e offset (n+1) i = u i * weight e offset n i +
          (if i = offset+n then u i * e.cast (2^n) else 0) := by
      by_cases edge : i = offset+n
      · subst i
        simp only [weight,if_pos (show offset ≤ offset+n ∧ offset+n < offset+(n+1) by omega),
          if_neg (show ¬(offset ≤ offset+n ∧ offset+n < offset+n) by omega),
          Nat.add_sub_cancel_left,if_true]
        grind
      · have same : offset ≤ i ∧ i < offset+(n+1) ↔ offset ≤ i ∧ i < offset+n := by omega
        simp only [weight,same,if_neg edge]
        grind
    rw [FFT.sum_congr (fun i _ => add i),FFT.sum_add,ih (by omega),
      single (fun i => u i * e.cast (2^n)) (by omega),value]

variable {P : Nat} {T : Nat → Nat → F} {u : Nat → F} {w : Witness F}

private theorem inside {j : Nat} (live : 0 < j ∧ j < 8) :
    start j+29 ≤ 231 := by unfold start; omega

private theorem carry_value (T : Nat → Nat → F) (u : Nat → F) (j : Nat) :
    value e ((materialize e T u).d j) 29 =
      FFT.sum 231 (fun i => u i * internal e j i) + endpoint e j := by
  by_cases live : 0 < j ∧ j < 8
  · simp only [materialize,internal,endpoint,if_pos live,block e u (inside live)]
    grind
  · simp only [materialize,internal,endpoint,if_neg live,Lean.Grind.Semiring.mul_zero,
      FFT.sum_zero,(writeBits e (by decide : C < 2^29)).2]
    grind

theorem row (T : Nat → Nat → F) (u : Nat → F) (j : Nat) :
    T P j + FFT.sum 231 (fun i => u i * correction e q j i) + bias e q y j = 0 ↔
      T P j + value e ((materialize e T u).d j) 29 + e.cast (C*(B-1)) =
        e.cast (digit B y j) + value e u 28 * e.cast (digit B q j) +
          e.cast B * value e ((materialize e T u).d (j+1)) 29 := by
  have expand (i) :
      u i * correction e q j i = u i * internal e j i +
        (-e.cast (digit B q j)) * (u i * weight e 0 28 i) +
        (-e.cast B) * (u i * internal e (j+1) i) := by
    unfold correction
    grind
  have bits : FFT.sum 231 (fun i => u i * weight e 0 28 i) = value e u 28 := by
    simpa only [Nat.zero_add] using block e u (by decide : 0+28 ≤ 231)
  rw [FFT.sum_congr (fun i _ => expand i),FFT.sum_add,FFT.sum_add,
    FFT.sum_scale,FFT.sum_scale,bits,carry_value,carry_value,bias]
  grind

theorem materialized (bits : ∀ i < 231, Selector.bit (u i))
    (eq : ∀ j < 8, T P j + FFT.sum 231 (fun i => u i * correction e q j i) + bias e q y j = 0) :
    Constraint e (T P) q y (materialize e T u) := by
  have ends := writeBits e (by decide : C < 2^29)
  refine ⟨fun i hi => bits i (by omega),?_,ends.2,ends.2,fun j hj => (row e q y T u j).mp (eq j hj)⟩
  intro j _ i hi
  simp only [materialize]
  split
  · rename_i live
    have room := inside live
    exact bits _ (by omega)
  · exact ends.1 _ hi

theorem packed (bits : ∀ i < 231, Selector.bit (u i))
    (eq : ∀ j < 8, T P j + FFT.sum 231 (fun i => u i * correction e q j i) + bias e q y j = 0) :
    ∃ w : Witness F, w.T = T ∧ Constraint e (T P) q y w :=
  ⟨_,rfl,materialized e q y bits eq⟩

omit [Lean.Grind.Field F] in
theorem quotient (w : Witness F) {i : Nat} (bit : i < 28) :
    unpack w i = w.k i := if_pos bit

omit [Lean.Grind.Field F] in
theorem carry (w : Witness F) {j i : Nat} (live : 0 < j ∧ j < 8) (bit : i < 29) :
    unpack w (start j+i) = w.d j i := by
  rw [unpack,start,if_neg (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,
    Nat.mul_comm (j-1),Nat.mul_add_div (by decide : 0 < 29),Nat.div_eq_of_lt bit,
    Nat.add_zero,show 1+(j-1) = j by omega,Nat.mul_add_mod,Nat.mod_eq_of_lt bit]

-- Exactly the assigned slots are recovered. Outside this interval
-- the total functions used for indexing are unconstrained.
theorem slots (T : Nat → Nat → F) (u : Nat → F) {i : Nat} (live : i < 231) :
    unpack (materialize e T u) i = u i := by
  by_cases head : i < 28
  · exact quotient _ head
  · simp only [unpack,if_neg head,materialize]; rw [if_pos (by omega)]
    simp only [start]
    congr 1
    omega

private theorem same {u v : Nat → F} {n : Nat} (agree : ∀ i < n, u i = v i) :
    value e u n = value e v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value,value,ih (fun i hi => agree _ (by omega)),agree n (by omega)]

theorem unpacked (ok : Constraint e (w.T P) q y w) :
    (∀ i < 231, Selector.bit (unpack w i)) ∧
      ∀ j < 8, w.T P j + FFT.sum 231 (fun i => unpack w i * correction e q j i) + bias e q y j = 0 := by
  obtain ⟨bk,bd,first,last,rows⟩ := ok
  constructor
  · intro i hi
    rw [unpack]
    split
    · exact bk _ (by assumption)
    · exact bd _ (by omega) _ (Nat.mod_lt _ (by decide))
  have values (j : Nat) (hj : j ≤ 8) :
      value e ((materialize e w.T (unpack w)).d j) 29 = value e (w.d j) 29 := by
    by_cases live : 0 < j ∧ j < 8
    · apply same
      intro i hi
      simp only [materialize,if_pos live,carry w live hi]
    have ends := (writeBits e (by decide : C < 2^29)).2
    simp only [materialize,if_neg live,ends]
    rcases (show j = 0 ∨ j = 8 by omega) with rfl | rfl
    · exact first.symm
    · exact last.symm
  intro j hj
  rw [row,values j (by omega),values (j+1) hj,same e (fun i hi => quotient w hi)]
  exact rows j hj

-- Both directions retain the very same running sums and input bits.
theorem check_iff (P : Nat) (v : Nat → F) (c : Nat → Nat) (T : Nat → Nat → F) :
    (∃ w : Witness F, w.T = T ∧ EarlyTrace.Check e P v c q y w) ↔
      GoldTrace.Run e P v c T ∧ ∃ u : Nat → F,
        (∀ i < 231, Selector.bit (u i)) ∧
        ∀ j < 8, T P j + FFT.sum 231 (fun i => u i * correction e q j i) + bias e q y j = 0 := by
  constructor
  · rintro ⟨w,rfl,run,ok⟩
    exact ⟨run,unpack w,unpacked e q y ok⟩
  · rintro ⟨run,u,bits,eq⟩
    exact ⟨materialize e T u,rfl,run,materialized e q y bits eq⟩

-- Decode all 231 slots back to the bounded integer witness without
-- introducing another set of constraints for the two public endpoints.
theorem bounded {s : Nat → Nat} (term : ∀ j < 8, T P j = e.cast (s j))
    (bits : ∀ i < 231, Selector.bit (u i))
    (eq : ∀ j < 8, T P j + FFT.sum 231 (fun i => u i * correction e q j i) + bias e q y j = 0) :
    BoundedCarry.Rows s q y :=
  carry_sound term (materialized e q y bits eq)

#print axioms row
#print axioms packed
#print axioms unpacked
#print axioms slots
#print axioms check_iff
#print axioms bounded
end No.CarryBits

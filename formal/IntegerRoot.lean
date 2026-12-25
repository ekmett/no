import IntegerWide
import ScalarBounds

/- Restoring square root with exact remainder. Each new input pair
   extends the processed prefix by a base-four digit and the root by
   one bit. Both public root operations use the same traversal. -/
namespace No.WordPool.Root
open Arithmetic Binary AnswerKey

abbrev State := Magnitude × Magnitude

structure Correct (n : Nat) (s : State) : Prop where
  root : (Digits.pooled s.1).Valid
  residual : (Digits.pooled s.2).Valid
  value : n = number s.1 * number s.1 + number s.2
  bound : number s.2 ≤ 2 * number s.1

def step (s : State) (hi lo : UInt32) : State :=
  let r := slide (slide s.2 hi) lo
  let trial := slide (slide s.1 0) 1
  if smaller r trial then (slide s.1 0,r)
  else (slide s.1 1,difference r trial)

variable {n : Nat} {s : State} {hi lo : UInt32}

theorem step_ok (ok : Correct n s) (high : hi.toNat < 2) (low : lo.toNat < 2) :
    Correct (n*4 + (hi.toNat*2+lo.toNat)) (step s hi lo) := by
  obtain ⟨first,one⟩ := slide_ok ok.residual high
  obtain ⟨second,two⟩ := slide_ok first low
  obtain ⟨even,twice⟩ := slide_ok ok.root (by decide : (0 : UInt32).toNat < 2)
  obtain ⟨odd,increased⟩ := slide_ok ok.root (by decide : (1 : UInt32).toNat < 2)
  obtain ⟨test,limit⟩ := slide_ok even (by decide : (1 : UInt32).toNat < 2)
  simp only [UInt32.toNat_zero,UInt32.toNat_one,Nat.add_zero] at twice increased limit
  have value := ok.value
  have bound := ok.bound
  have square (r : Nat) : r*2*(r*2) = r*r*4 := by
    simp only [Nat.mul_two,Nat.add_mul,Nat.mul_add]
    omega
  rw [step]
  split
  · next less =>
    have reject := (smaller_iff second test).mp less
    refine ⟨even,second,?_,?_⟩
    · dsimp only
      rw [twice,square];omega
    · dsimp only;omega
  · next large =>
    have take := Nat.le_of_not_gt (mt (smaller_iff second test).mpr large)
    obtain ⟨valid,rest⟩ := difference_ok second test
    refine ⟨odd,valid,?_,?_⟩
    · dsimp only
      rw [increased,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,square]
      omega
    · dsimp only;omega

def limb (x : UInt32) : Nat → State → State
  | 0,s => s
  | k+1,s => limb x k (step s (bit x (2*k+1)) (bit x (2*k)))

private theorem split (x i : Nat) :
    x % 2^(i+2) = x % 2^i + 2^i*((x/2^(i+1)%2)*2 + x/2^i%2) := by
  rw [Nat.pow_add,Nat.mod_mul,Nat.pow_succ 2 i,
    show 2^2 = (2:Nat)*2 from rfl,Nat.mod_mul (x:=x/2^i),Nat.div_div_eq_div_mul,
    Nat.mul_comm 2 ((x/(2^i*2))%2),Nat.add_comm (x / 2^i % 2)]

theorem limb_ok (ok : Correct n s) (x : UInt32) {k} (fits : k ≤ 16) :
    Correct (2^(2*k)*n+x.toNat%2^(2*k)) (limb x k s) := by
  induction k generalizing n s with
  | zero => simpa [limb,Nat.mod_one] using ok
  | succ k ih =>
    have high := bit_ok x (show 2*k+1 < 32 by omega)
    have low := bit_ok x (show 2*k < 32 by omega)
    have next := step_ok ok (by rw [high];omega) (by rw [low];omega)
    have rest := ih next (by omega)
    rw [high,low] at rest
    rw [limb,Nat.mul_succ,split,Nat.pow_add]
    have a : 2^(2*k) * (n*4) = 2^(2*k) * 2^2 * n := by rw [Nat.mul_comm n 4,← Nat.mul_assoc]
    rw [Nat.mul_add,a] at rest
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest

def run : Magnitude → State
  | [] => ([],[])
  | x::xs => limb x 16 (run xs)

theorem run_ok (xs) : Correct (number xs) (run xs) := by
  induction xs with
  | nil => exact ⟨by simp [run,Digits.Valid,LimbOrder.Trimmed],
      by simp [run,Digits.Valid,LimbOrder.Trimmed],rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    have done := limb_ok ih x (Nat.le_refl _ : 16 ≤ 16)
    change Correct (base*number xs+x.toNat%base) _ at done
    rw [Nat.mod_eq_of_lt x.toNat_lt,Nat.add_comm] at done
    exact done

theorem interval (ok : Correct n s) :
    number s.1 * number s.1 ≤ n ∧ n < (number s.1+1) * (number s.1+1) := by
  have eq := ok.value
  have low := ok.bound
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

-- Identify the concrete restoring traversal with the scalar solver's
-- mathematical inverse bound, independently of its search algorithm.
theorem radius_eq (ok : Correct n s) :
    (number s.1 : Int) = ScalarBounds.radius (n : Int) := by
  have nz : 0 ≤ (n : Int) := by omega
  obtain ⟨low,high⟩ := interval ok
  have within := (ScalarBounds.radius_iff (number s.1 : Int) nz).mp
    (by rw [← Int.natCast_mul];omega)
  have beyond := mt (ScalarBounds.radius_iff ((number s.1+1 : Nat) : Int) nz).mpr
    (by rw [← Int.natCast_mul];omega)
  omega

theorem exact_iff (ok : Correct n s) : s.2.isEmpty = true ↔ ∃ z : Nat, n = z*z := by
  have eq := ok.value
  constructor
  · intro clear
    have none : s.2 = [] := by simpa using clear
    rw [none,show number [] = 0 from rfl] at eq
    exact ⟨_,eq⟩
  · rintro ⟨z,square⟩
    obtain ⟨low,high⟩ := interval ok
    rw [square] at low high
    have a := Nat.mul_self_le_mul_self_iff.mp low
    have b := Nat.mul_self_lt_mul_self_iff.mp high
    have same : number s.1 = z := by omega
    rw [same] at eq
    have zero : number s.2 = number [] := by change number s.2 = 0;omega
    rw [magnitude_unique ok.residual (by simp [Digits.Valid,LimbOrder.Trimmed]) zero];rfl

def solve (h : Hash) (s : Store) (w : Word) (exactOnly : Bool) :
    Option (Word × Store) := do
  let x ← read s.values w false
  if negative x then none
  else
    let (root,rem) := run (unpack x)
    if exactOnly && !rem.isEmpty then none else some (s.assign h root false)

variable {h : Hash} {pool : Store} {w : Word} {x : Cell}

open scoped Classical in
theorem solve_eq (live : History h pool) (seen : read pool.values w false = some x)
    (exactOnly : Bool) :
    solve h pool w exactOnly =
      if 0 ≤ x.value ∧ (exactOnly = true → ∃ z : Nat, x.value = (z*z : Nat)) then
        some (issue h pool (ScalarBounds.radius x.value)) else none := by
  obtain ⟨_,val⟩ := unpack_ok (live.canonical seen)
  rw [solve,seen]
  simp only [bind,Option.bind]
  cases sign : negative x with
  | true =>
    have pos := (live.canonical seen).2 (of_decide_eq_true sign)
    have neg : x.value < 0 := by
      rw [Cell.value,if_pos (of_decide_eq_true sign)]
      omega
    simp [Int.not_le_of_gt neg]
  | false =>
    rw [sign,integer,if_neg (by decide)] at val
    have ok := run_ok (unpack x)
    have exact := exact_iff ok
    have floor := radius_eq ok
    rw [← val,← floor]
    cases made : run (unpack x) with
    | mk root rem =>
      rw [made] at exact ok
      dsimp only at exact
      have called := assign_eq h pool ok.root false
      simp only [List.isEmpty_iff] at exact
      have square : rem = [] ↔ ∃ z : Nat, (number (unpack x) : Int) = (z : Int)*z := by
        rw [exact]
        constructor
        · rintro ⟨z,eq⟩
          exact ⟨z,by rw [eq,Int.natCast_mul]⟩
        · rintro ⟨z,eq⟩
          rw [← Int.natCast_mul] at eq
          exact ⟨z,by omega⟩
      cases exactOnly <;> simp [called,integer,← square]

theorem issued (live : History h pool) (room : pool.values.size < radix)
    (seen : read pool.values w false = some x) {exactOnly answer t}
    (run : solve h pool w exactOnly = some (answer,t)) :
    SharedCalc.Pooled.Growth h pool t 1 ∧
      SharedCalc.Pooled.Holds t ⟨answer,false⟩ (ScalarBounds.radius x.value,false) := by
  rw [solve_eq live seen] at run
  split at run <;> try contradiction
  have ok := SharedCalc.Pooled.allocated live room (ScalarBounds.radius x.value,false)
  rw [SharedCalc.Pooled.materialize_eq,Option.some.inj run] at ok
  exact ⟨ok.2,ok.1⟩

#print axioms step_ok
#print axioms limb_ok
#print axioms run_ok
#print axioms interval
#print axioms radius_eq
#print axioms exact_iff
#print axioms solve_eq
#print axioms issued
end No.WordPool.Root

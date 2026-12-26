import Compare
import LimbDigits

/- Physical order before the arithmetic scratch rows. Every source slot
   has a full block of digits. Private blocks alone need complementary
   digits, in the same relative order. -/
namespace No.LimbLayout
open Record (Slots)
open LimbDigits
set_option autoImplicit false

def constants (w : Nat) : List Nat := [0,1,base,base-1,2^(top w)-1,count w * base - 1]

def digits (w x : Nat) := (List.range (count w)).map (digit x)
def complements (w x : Nat) :=
  (List.range (count w)).map fun j => limit w j - 1 - digit x j

def digitSlots (w : Nat) (slots : Slots) : Slots :=
  slots.flatMap fun
    | some x => (digits w x).map some
    | none => List.replicate (count w) none

def front (w : Nat) (slots : Slots) : Slots :=
  (constants w).map some ++ digitSlots w slots ++
    List.replicate (slots.count none * count w) none

def inputs (w : Nat) (ins : List Nat) :=
  ins.flatMap (digits w) ++ ins.flatMap (complements w)

def cells (w : Nat) (xs ins : List Nat) :=
  constants w ++ xs.flatMap (digits w) ++ ins.flatMap (complements w)

def bounds (w : Nat) : Slots → Nat → Nat → List Gate
  | [],_,_ => []
  | some _::slots,i,b => bounds w slots (i+count w) b
  | none::slots,i,b =>
    ((List.range (count w)).map fun j =>
      Gate.add (i+j) (b+j) (if j+1 = count w then 4 else 3)) ++
    bounds w slots (i+count w) (b+count w)

def boundGates (w : Nat) (slots : Slots) :=
  bounds w slots 6 (6+slots.length*count w)

def Matches (w : Nat) (xs : List Nat) (v : Values) :=
  v 0 = 0 ∧ v 1 = 1 ∧ v 2 = base ∧ v 5 = count w * base - 1 ∧
  ∀ i < xs.length, ∀ j < count w, v (addr (count w) i j) = digit (Record.values xs i) j

theorem digitSlots_length (w : Nat) (slots : Slots) :
    (digitSlots w slots).length = slots.length * count w := by
  unfold digitSlots
  induction slots with
  | nil => simp
  | cons x xs ih => cases x <;> simp only [List.flatMap_cons,List.length_append,ih] <;>
      simp [digits,Nat.succ_mul,Nat.add_comm]

theorem front_length (w : Nat) (slots : Slots) :
    (front w slots).length = 6 + slots.length * count w + slots.count none * count w := by
  simp [front,constants,digitSlots_length]
  omega

#print axioms front_length
end No.LimbLayout

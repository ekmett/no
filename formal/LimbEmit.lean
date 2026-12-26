import LimbColumns
import BalancedSum

/- Each ring gate has a private block. Products precede the balanced
   sums within a column, then the carry, its slack and its scaled value.
   The final column has no outgoing carry. -/
namespace No.LimbEmit
open LimbDigits (addr digit base)
open LimbColumns (terms carry limit)
set_option autoImplicit false

def high (m x y : Nat) : List Gate :=
  (List.range m).flatMap fun a =>
    (List.range' (m-a) a).map fun b => .mul (addr m x a) (addr m y b) 0

def products (m x y k i : Nat) : List Gate :=
  (List.range (k+1)).map fun a =>
    .mul (addr m x a) (addr m y (k-a)) (i+a)

def productCount (mul : Bool) (k : Nat) := if mul then k+1 else 0

def inputs (m x y : Nat) (mul : Bool) (k i : Nat) : List Nat :=
  (if mul then List.range' i (k+1) else [addr m x k,addr m y k]) ++
    if k = 0 then [] else [i-3]

def values (mul : Bool) (x y : Nat → Nat) (k : Nat) :=
  terms mul x y k ++ if k = 0 then [] else [carry mul x y k]

def root (i : Nat) (xs : List Nat) :=
  if xs.length ≤ 1 then xs.headD 0 else i+(xs.length-2)

def sumGates (i : Nat) (xs : List Nat) : List Gate :=
  if xs.length ≤ 1 then [] else BalancedSum.equation (root i xs) i xs

def sumWords (xs : List Nat) :=
  if xs.length ≤ 1 then [] else BalancedSum.sums xs ++ [xs.sum]

def finish (m z : Nat) (mul : Bool) (k total i : Nat) : List Gate :=
  if k+1 = m then [.eq total (addr m z k)] else
    [.add i (i+1) (if mul then 5 else 1),.mul 2 i (i+2),.add (addr m z k) (i+2) total]

def tailWords (m : Nat) (mul : Bool) (x y : Nat → Nat) (k : Nat) : List Nat :=
  if k+1 = m then [] else
    let c := carry mul x y (k+1)
    [c,limit m mul-c,base*c]

def column (m x y z : Nat) (mul : Bool) (k i : Nat) : List Gate :=
  let xs := inputs m x y mul k i
  let j := i + productCount mul k
  (if mul then products m x y k i else []) ++ sumGates j xs ++
    finish m z mul k (root j xs) (j+(xs.length-1))

def words (m : Nat) (mul : Bool) (x y : Nat → Nat) (k : Nat) :=
  (if mul then terms mul x y k else []) ++ sumWords (values mul x y k) ++
    tailWords m mul x y k

def columnCost (m : Nat) (mul : Bool) (k : Nat) :=
  productCount mul k + ((if mul then k+1 else 2) + (if k = 0 then 0 else 1) - 1) +
    if k+1 = m then 0 else 3

def rows (m x y z : Nat) (mul : Bool) : Nat → Nat → Nat → List Gate
  | 0,_,_ => []
  | r+1,k,i => column m x y z mul k i ++ rows m x y z mul r (k+1) (i+columnCost m mul k)

def payload (m : Nat) (mul : Bool) (x y : Nat → Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | r+1,k => words m mul x y k ++ payload m mul x y r (k+1)

def cells (m : Nat) (mul : Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | r+1,k => columnCost m mul k + cells m mul r (k+1)

def emit (m i : Nat) : Gate → List Gate
  | .eq x y => (List.range m).map fun j => .eq (addr m x j) (addr m y j)
  | .add x y z => rows m x y z false m 0 i
  | .mul x y z => high m x y ++ rows m x y z true m 0 i
  | _ => []

def aux (m : Nat) (w : Values) : Gate → List Nat
  | .add x y _ => payload m false (digit (w x)) (digit (w y)) m 0
  | .mul x y _ => payload m true (digit (w x)) (digit (w y)) m 0
  | _ => []

def cost (m : Nat) : Gate → Nat
  | .add .. => cells m false m 0
  | .mul .. => cells m true m 0
  | _ => 0

theorem inputs_length (m x y mul k i) :
    (inputs m x y mul k i).length = (if mul then k+1 else 2) + if k = 0 then 0 else 1 := by
  cases mul <;> by_cases h : k = 0 <;> simp [inputs,h]

theorem values_length (mul x y k) :
    (values mul x y k).length = (if mul then k+1 else 2) + if k = 0 then 0 else 1 := by
  cases mul <;> by_cases h : k = 0 <;> simp [values,terms,h]

theorem sumWords_length (xs) : (sumWords xs).length = xs.length-1 := by
  unfold sumWords
  split <;> simp [BalancedSum.sums_length] <;> omega

theorem words_length (m mul x y k) : (words m mul x y k).length = columnCost m mul k := by
  simp only [words,List.length_append,sumWords_length,values_length,tailWords,columnCost]
  cases mul <;> by_cases h : k+1 = m <;> simp [h,terms,productCount]

theorem payload_length (m mul x y r k) : (payload m mul x y r k).length = cells m mul r k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => rw [payload,List.length_append,words_length,ih,cells]

theorem aux_length (m : Nat) (w : Values) (g : Gate) : (aux m w g).length = cost m g := by
  cases g <;> simp [aux,cost,payload_length]

#print axioms aux_length
end No.LimbEmit

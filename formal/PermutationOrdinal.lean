import PermutationDigits
import PermutationLayout

/- After contraction, a demand picks from the remaining original
   addresses of its own column type. All explicit pins are already
   part of those column types. There is no second pin payload. -/
namespace No.PermutationRelation.Ordinal
set_option autoImplicit false
open Permutation.Digits (bases rank unrank)

variable {α : Type} [DecidableEq α]

def supported (r : Row α) :=
  r.pin.isNone && r.demand.length ≤ 256 && decide (r.supply.Perm r.demand)

def sizes (rs : List (Row α)) := rs.flatMap fun r => bases r.demand

def digits : List (Row α) → List (List Nat) → List Nat
  | r::rs,j::js => rank r.supply r.demand j ++ digits rs js
  | _,_ => []

def orders : List (Row α) → List Nat → List (List Nat)
  | [],_ => []
  | r::rs,ds =>
    let n := r.demand.length
    unrank r.supply r.demand (ds.take n) :: orders rs (ds.drop n)

def tape (rs : List (Row α)) (p : ChoiceTape.Block) : Tape :=
  ⟨⟨256,p.slots,p.gates⟩,fun v => orders rs (p.choices v),fun js => do
    guard (allowed rs js)
    p.inputs (digits rs js)⟩

def build (rs : List (Row α)) : Option Tape := do
  guard (rs.length ≤ 4096 ∧ (widths rs).sum ≤ 4096)
  guard (rs.all supported)
  return tape rs (← ChoiceTape.build (sizes rs) 0)

#print axioms build
end No.PermutationRelation.Ordinal

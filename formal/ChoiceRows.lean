import ChoiceTape
import UnitFlow
import OneHot

/- A row selects one of its original positions. Labels belong to
   observations, so two positions can agree in one test but differ
   in another. The two endpoints may refer to the same row. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open ChoiceTape (Within)
open OneHot (hot wireValues)
open UnitFlow (Row)

structure Endpoint where
  row : Nat
  labels : List Nat

structure Observation where
  left : Endpoint
  right : Endpoint

def Endpoint.Fits (e : Endpoint) (sizes : List Nat) :=
  sizes[e.row]? = some e.labels.length

def WellFormed (sizes : List Nat) (tests : List Observation) :=
  (∀ n ∈ sizes, 0 < n) ∧
    ∀ t ∈ tests, t.left.Fits sizes ∧ t.right.Fits sizes

def Endpoint.lookup (e : Endpoint) (js : List Nat) : Option Nat := do
  e.labels[← js[e.row]?]?

def Observation.Agrees (t : Observation) (js : List Nat) :=
  ∃ k, t.left.lookup js = some k ∧ t.right.lookup js = some k

def Valid (sizes : List Nat) (tests : List Observation) (js : List Nat) :=
  Within sizes js ∧ ∀ t ∈ tests, t.Agrees js

-- The first public wire is one. All selector positions are contiguous.
def starts : Nat → List Nat → List Nat
  | _,[] => []
  | i,n::ns => i :: starts (i+n) ns

def rows : Nat → List Nat → List Row
  | _,[] => []
  | i,n::ns => (0,List.range' i n) :: rows (i+n) ns

def bits : List Nat → List Nat → List Nat
  | n::ns,j::js => hot n j ++ bits ns js
  | _,_ => []

def decode (v : Values) : Nat → List Nat → List Nat
  | _,[] => []
  | i,n::ns => (wireValues v i n).idxOf 1 :: decode v (i+n) ns

def Units (v : Values) (i : Nat) (sizes : List Nat) :=
  ∀ r ∈ rows i sizes, (r.2.map v).sum = v r.1

#print axioms Valid
#print axioms decode
end No.ChoiceRelation

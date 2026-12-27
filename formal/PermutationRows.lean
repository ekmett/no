import PermutationInverse

/- A source order lists the original supply position at each demand.
   Renamings can use arbitrary mixed addresses. Different observations
   on the same row can rename its variables differently. -/
namespace No.PermutationRelation
set_option autoImplicit false
open Permutation

structure Row (α : Type) where
  supply : List α
  demand : List α
  pin : Option (List Nat) := none

structure Endpoint where
  row : Nat
  labels : List Nat

structure Observation where
  left : Endpoint
  right : Endpoint

variable {α : Type}

def Row.Allows (r : Row α) (order : List Nat) :=
  Assigned r.supply r.demand order ∧ ∀ xs, r.pin = some xs → order = xs

inductive Allowed : List (Row α) → List (List Nat) → Prop where
  | nil : Allowed [] []
  | cons {r : Row α} {j : List Nat} {rs : List (Row α)} {js : List (List Nat)} :
      r.Allows j → Allowed rs js → Allowed (r::rs) (j::js)

def Endpoint.Fits (e : Endpoint) (rs : List (Row α)) :=
  ∃ r, rs[e.row]? = some r ∧ e.labels.length = r.supply.length ∧ e.labels.Nodup

def Observation.Agrees (t : Observation) (js : List (List Nat)) :=
  ∃ x y, js[t.left.row]? = some x ∧ js[t.right.row]? = some y ∧
    addresses t.left.labels x = addresses t.right.labels y

def Valid (rs : List (Row α)) (ts : List Observation) (js : List (List Nat)) :=
  Allowed rs js ∧ ∀ t ∈ ts, t.Agrees js

#print axioms Valid
end No.PermutationRelation

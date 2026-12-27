import ChoicePropagation

namespace No.ChoiceRelation.Propagation
set_option autoImplicit false
open Std (TreeMap)

abbrev Assignment := Nat → Option Nat

def Bounded (ns : List Nat) (f : Assignment) :=
  ∀ i j, f i = some j → ∃ n, ns[i]? = some n ∧ j < n

def Closed {ns : List Nat} {ts : List Observation} (g : Graph ns ts) (f : Assignment) :=
  ∀ i j, f i = some j → ∀ e ∈ g[i]?.getD [], ∃ k, e.next j = some k ∧ f e.dst = some k

structure GraphOK {ns : List Nat} {ts : List Observation} (g : Graph ns ts) : Prop where
  src : ∀ i : Nat, ∀ e ∈ g[i]?.getD [], e.src = i
  reverse : ∀ i : Nat, ∀ e ∈ g[i]?.getD [], ∃ d ∈ g[e.dst]?.getD [], d.dst = i
  safe : ∀ i : Nat, ∀ e ∈ g[i]?.getD [], ∀ j n k, ns[i]? = some n → j < n →
    e.next j = some k → ∃ m, ns[e.dst]? = some m ∧ k < m
  valid : ∀ js : List Nat, ChoiceTape.Within ns js → Closed g (fun i => js[i]?) → Valid ns ts js

abbrev Seen (P : List Nat → Prop) := TreeMap Nat (Fact P)
def digits {P : List Nat → Prop} (m : Seen P) : Assignment :=
  fun i => (m[i]?).map Fact.digit

#print axioms GraphOK
end No.ChoiceRelation.Propagation

import PermutationRows
import PlanExchange

/- Each aligned row has one supply slot per root position. A shared
   order can only match columns whose labels agree in every row.
   A full pin contributes its actual input address alongside the type. -/
namespace No.PermutationRelation
set_option autoImplicit false
open Permutation
open Pattern

structure Aligned (α : Type) where
  row : Row α
  slots : List Nat

namespace Aligned

variable {α : Type} {n : Nat} {cs : List (Aligned α)} {xs : List Nat}

def Fits (c : Aligned α) (n : Nat) :=
  c.slots.Perm (List.range n) ∧ c.row.supply.length = n ∧ c.row.demand.length = n ∧
    ∀ p, c.row.pin = some p → p.length = n

def inputs (c : Aligned α) (xs : List Nat) :=
  let table := c.slots.toArray
  xs.map fun j => table[j]?.getD table.size

def Solution (n : Nat) (cs : List (Aligned α)) (xs : List Nat) :=
  xs.Perm (List.range n) ∧ ∀ c ∈ cs, c.row.Allows (c.inputs xs)

private abbrev Tag (α : Type) := Option α × Option Nat

private def supplyAt (c : Aligned α) (j : Nat) : Tag α :=
  let k := c.slots[j]?.getD c.slots.length
  (c.row.supply[k]?, c.row.pin.map fun _ => k)

private def demandAt (c : Aligned α) (i : Nat) : Tag α :=
  (c.row.demand[i]?, c.row.pin.bind fun p => p[i]?)

private theorem tabulate {ys : List α} (len : ys.length = n) :
    (List.range n).map (fun i => ys[i]?) = ys.map some := by
  apply List.ext_getElem (by simp [len])
  intro i _ h
  have lt : i < ys.length := by simpa using h
  simp [List.getElem?_eq_getElem lt]

private theorem input_perm {c : Aligned α} (fit : c.Fits n) (perm : xs.Perm (List.range n)) :
    (c.inputs xs).Perm (List.range c.row.supply.length) := by
  have base : c.inputs (List.range n) = c.slots := by
    apply List.ext_getElem (by simp [inputs,fit.1.length_eq])
    intro i _ h
    simp [inputs,List.getElem?_eq_getElem h]
  rw [fit.2.1]
  refine List.Perm.trans ?_ fit.1
  rw [← base]
  exact perm.map _

private theorem pair_eq {β : Type} {u v : List (α × β)} :
    u = v ↔ u.map Prod.fst = v.map Prod.fst ∧ u.map Prod.snd = v.map Prod.snd := by
  refine ⟨fun h => by simp [h],?_⟩
  rintro ⟨one,two⟩
  have split (l : List (α × β)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
    induction l <;> simp_all
  rw [← split u,one,two,split]

private theorem row_iff {c : Aligned α} (fit : c.Fits n) (perm : xs.Perm (List.range n)) :
    xs.map c.supplyAt = (List.range n).map c.demandAt ↔ c.row.Allows (c.inputs xs) := by
  rw [pair_eq,Row.Allows,Assigned,matches_iff,and_iff_left (input_perm fit perm)]
  simp only [List.map_map,Function.comp_def,supplyAt,demandAt,inputs,
    List.getElem?_toArray,List.size_toArray,tabulate fit.2.2.1]
  apply and_congr_right
  intro _
  cases pin : c.row.pin with
  | none =>
    simp
    apply List.ext_getElem (by simp [perm.length_eq])
    intros; simp
  | some p =>
    simp only [Option.map_some,Option.bind_some,tabulate (fit.2.2.2 _ pin)]
    simp
    let f := fun j : Nat => c.slots[j]?.getD c.slots.length
    rw [show xs.map (fun x => some (f x)) = (xs.map f).map some by simp [Function.comp_def]]
    exact ⟨fun eq => by simpa [List.filterMap_map,Function.comp_def] using congrArg (List.filterMap id) eq, congrArg (List.map some)⟩


private def supplyColumn (cs : List (Aligned α)) (j : Nat) :=
  cs.map fun c => c.supplyAt j

private def demandColumn (cs : List (Aligned α)) (i : Nat) :=
  cs.map fun c => c.demandAt i

private theorem columns_iff (fit : ∀ c ∈ cs, c.Fits n) (perm : xs.Perm (List.range n)) :
    xs.map (supplyColumn cs) = (List.range n).map (demandColumn cs) ↔ Solution n cs xs := by
  refine ⟨fun eq => ⟨perm,?_⟩,?_⟩
  · intro c mem
    apply (row_iff (fit c mem) perm).mp
    apply List.ext_getElem (by simp [perm.length_eq])
    intro i h k
    have u : i < (xs.map (supplyColumn cs)).length := by simpa using h
    have v : i < ((List.range n).map (demandColumn cs)).length := by simpa using k
    have hit := congrArg (fun l => l[i]?) eq
    simp only [List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,List.getElem_map,
      Option.some.injEq,supplyColumn,demandColumn] at hit
    simpa only [List.getElem_map] using List.map_eq_map_iff.mp hit c mem
  · intro sol
    apply List.ext_getElem (by simp [perm.length_eq])
    intro i h k
    rw [List.getElem_map,List.getElem_map,supplyColumn,demandColumn,List.map_eq_map_iff]
    intro c mem
    have eq := (row_iff (fit c mem) perm).mpr (sol.2 c mem)
    have u : i < (xs.map c.supplyAt).length := by simpa using h
    have v : i < ((List.range n).map c.demandAt).length := by simpa using k
    have hit := congrArg (fun l => l[i]?) eq
    simpa only [List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,List.getElem_map,
      Option.some.injEq] using hit

-- The same columns feed the arithmetic plan. No move is selected at
-- this stage, even when every supply position has a different type.
abbrev Column (α : Type) := List (Option α × Option Nat)

def supplies (n : Nat) (cs : List (Aligned α)) : List (Column α) :=
  (List.range n).map (supplyColumn cs)

def demands (n : Nat) (cs : List (Aligned α)) : List (Column α) :=
  (List.range n).map (demandColumn cs)

theorem assigned_iff (fit : ∀ c ∈ cs, c.Fits n) :
    Assigned (supplies n cs) (demands n cs) xs ↔ Solution n cs xs := by
  simp only [Assigned,supplies,demands,List.length_map,List.length_range,matches_iff]
  have read (perm : xs.Perm (List.range n)) :
      xs.map (fun j => ((List.range n).map (supplyColumn cs))[j]?) =
        (xs.map (supplyColumn cs)).map some := by
    rw [List.map_map]
    refine List.map_congr_left (fun j h => ?_)
    have lt := List.mem_range.mp (perm.subset h)
    simp [List.getElem?_range lt]
  refine ⟨fun h => (columns_iff fit h.2).mp ?_,fun sol => ⟨?_,sol.1⟩⟩
  · rw [read h.2] at h
    simpa [List.filterMap_map,Function.comp_def] using congrArg (List.filterMap id) h.1
  · rw [read sol.1,(columns_iff fit sol.1).mpr sol]

#print axioms assigned_iff

variable [DecidableEq α]

def propose (n : Nat) (cs : List (Aligned α)) : Option (List Nat) := do
  let roots := List.range n
  let moves ← Exchange.align (roots.map (supplyColumn cs)) (roots.map (demandColumn cs))
  return Exchange.move moves roots

theorem proposed (fit : ∀ c ∈ cs, c.Fits n) (hit : propose n cs = some xs) : Solution n cs xs := by
  simp [propose,Option.bind_eq_some_iff] at hit
  obtain ⟨moves,found,rfl⟩ := hit
  apply (columns_iff fit (Exchange.perm moves _).symm).mp
  rw [← Exchange.move_map,Exchange.aligned found]

theorem propose_iff (fit : ∀ c ∈ cs, c.Fits n) :
    (propose n cs).isSome ↔ ∃ xs, Solution n cs xs := by
  refine ⟨fun ok => ?_,?_⟩
  · obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨xs,proposed fit hit⟩
  rintro ⟨xs,sol⟩
  have eq := (columns_iff fit sol.1).mpr sol
  have perm := sol.1.symm.map (supplyColumn cs)
  rw [eq] at perm
  obtain ⟨moves,hit⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr perm)
  simp [propose,hit]


-- Marginals are identical in each row but joint labels conflict.
private def exampleRow (s d : List Nat) (p : Option (List Nat) := none) : Aligned Nat :=
  ⟨⟨s,d,p⟩,List.range s.length⟩

#guard (propose 2 [exampleRow [0,1] [0,1],exampleRow [0,1] [1,0]]).isNone
#guard propose 3 [exampleRow [4,4,4] [4,4,4] (some [2,0,1])] == some [2,0,1]
#guard (propose 2 [exampleRow [1,1] [1,1] (some [0,1]),exampleRow [2,2] [2,2] (some [1,0])]).isNone

#print axioms proposed
#print axioms propose_iff
end Aligned
end No.PermutationRelation

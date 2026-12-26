import RawBounds

/- Check the tree of occurrences without first traversing an untrusted
   graph to compute its dimensions. Siblings share one node allowance. -/
namespace No.EventText.CoreReduct
open Explicit (Raw)
open Eliminators (instantiate)
open Index.Dimensions (Dim next join)

-- For already checked operands, measure substitution without building it.
def expansion (args : List Raw) (t : Raw) : Dim :=
  extent (args.map dimensions) 0 t

theorem expansion_eq (args : List Raw) (t : Raw) :
    expansion args t = dimensions (instantiate args 0 t) :=
  (size_exact args t 0 0).symm

#print axioms expansion_eq

private abbrev Stack := List (Nat × Raw)

private def descend (d : Nat) (t : Raw) (rest : Stack) : Stack :=
  match t with
  | .lam x | .proj _ x | .inj _ x | .neg x => (d,x)::rest
  | .pi _ x y | .app x y | .ann x y | .both x y | .pair x y | .cut x y
  | .counter x y | .unpack x y => (d,x)::(d,y)::rest
  | .cases x y z => (d,x)::(d,y)::(d,z)::rest
  | _ => rest

-- Return unused nodes even on failure. A zero depth stops before
-- inspecting the next constructor, as does an empty node allowance.
private def scan : Nat → Stack → Bool × Nat
  | fuel, [] => (true, fuel)
  | 0, _::_ => (false, 0)
  | fuel+1, (0,_)::_ => (false, fuel+1)
  | fuel+1, (d+1,t)::rest => scan fuel (descend d t rest)

def visit (t : Raw) (fuel : Nat) : Option Nat :=
  let (ok, left) := scan (min fuel 32768) [(256,t)]
  if ok then some (left + (fuel - 32768)) else none

private def nodes : Stack → Nat
  | [] => 0
  | (_,t)::rest => (dimensions t).1 + nodes rest

private def shallow : Stack → Prop
  | [] => True
  | (d,t)::rest => (dimensions t).2 ≤ d ∧ shallow rest

private theorem invariant (t : Raw) (d : Nat) :
    extent [] (d+1) t = extent [] d t := by
  induction t generalizing d <;> simp_all [extent]

private theorem positive (t : Raw) :
    0 < (dimensions t).1 ∧ 0 < (dimensions t).2 := by
  cases t <;> simp [dimensions, extent, next, join]

private theorem descend_eq (d t rest) :
    nodes (descend d t rest) + 1 = (dimensions t).1 + nodes rest ∧
    (shallow (descend d t rest) ↔ (dimensions t).2 ≤ d+1 ∧ shallow rest) := by
  cases t <;> simp [descend, nodes, shallow, dimensions, extent, next, join, invariant,
    Nat.max_le, and_assoc] <;> omega

private theorem scan_iff (fuel work left) :
    scan fuel work = (true,left) ↔ fuel = left + nodes work ∧ shallow work := by
  induction fuel generalizing work with
  | zero =>
    match work with
    | [] => simp [scan,nodes,shallow]
    | (_,t)::rest =>
      have := (positive t).1
      simp only [scan,nodes,Prod.mk.injEq]
      simp
      omega
  | succ fuel ih =>
    match work with
    | [] => simp [scan,nodes,shallow]
    | (0,t)::rest =>
      have := (positive t).2
      simp [scan,shallow]
      omega
    | (d+1,t)::rest =>
      rw [scan,ih,(descend_eq d t rest).2,nodes,shallow]
      rw [← (descend_eq d t rest).1, ← Nat.add_assoc, Nat.succ.injEq]

theorem visit_iff {t fuel left} : visit t fuel = some left ↔
    fuel = left + (dimensions t).1 ∧ (dimensions t).1 ≤ 32768 ∧ (dimensions t).2 ≤ 256 := by
  unfold visit
  cases eq : scan (min fuel 32768) [(256,t)] with
  | mk ok rem =>
    have law (n) := scan_iff (min fuel 32768) [(256,t)] n
    simp only [eq, Prod.mk.injEq, nodes, shallow, Nat.add_zero, and_true] at law
    cases ok
    · have impossible := law (min fuel 32768 - (dimensions t).1)
      simp at impossible ⊢
      omega
    · have success := law rem
      simp at success ⊢
      omega

theorem visit_ok {t fuel left} (hit : visit t fuel = some left) :
    left < fuel ∧ fuel = left + (dimensions t).1 ∧
      (dimensions t).1 ≤ 32768 ∧ (dimensions t).2 ≤ 256 := by
  have := (positive t).1
  exact ⟨by have := visit_iff.mp hit; omega, visit_iff.mp hit⟩

#print axioms visit_ok
#print axioms visit_iff

-- Work counts constructor inspections, including those before a rejection.
-- The residual in scan also measures work. The reader never runs a second
-- traversal to count it.
private def inspections (fuel : Nat) (work : Stack) : Nat :=
  fuel - (scan fuel work).2

private theorem scan_balance (fuel work) :
    inspections fuel work + (scan fuel work).2 = fuel ∧
    inspections fuel work ≤ nodes work := by
  induction fuel generalizing work with
  | zero => cases work <;> simp [inspections,scan]
  | succ fuel ih =>
    match work with
    | [] => simp [inspections,scan]
    | (0,_)::_ => simp [inspections,scan]
    | (d+1,t)::rest =>
      have := ih (descend d t rest)
      have := (descend_eq d t rest).1
      simp only [inspections,scan,nodes] at *
      omega

private theorem inspections_step (fuel d t rest) :
    inspections (fuel+1) ((d+1,t)::rest) =
      inspections fuel (descend d t rest) + 1 := by
  have := (scan_balance fuel (descend d t rest)).1
  simp only [inspections,scan] at *
  omega

def visitCost (t : Raw) (fuel : Nat) :=
  inspections (min fuel 32768) [(256,t)]

theorem visit_cost (t fuel) :
    visitCost t fuel ≤ min fuel 32768 ∧ visitCost t fuel ≤ (dimensions t).1 ∧
    ∀ left, visit t fuel = some left → visitCost t fuel = (dimensions t).1 := by
  have balance := scan_balance (min fuel 32768) [(256,t)]
  simp only [nodes,Nat.add_zero] at balance
  unfold visitCost
  refine ⟨Nat.sub_le ..,balance.2,?_⟩
  intro left hit
  have := (visit_ok hit).2.1
  unfold visit at hit
  cases eq : scan (min fuel 32768) [(256,t)] with
  | mk ok rem =>
    rw [eq] at hit balance
    cases ok <;> simp at hit
    simp only at balance
    omega

#print axioms inspections_step
#print axioms visit_cost
end No.EventText.CoreReduct

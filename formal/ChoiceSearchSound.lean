import ChoiceCoverSound
import ChoiceGraph
import ChoiceMerge

/- Every assigned digit is reassembled in source order, including
   positions whose labels coincide under every observation. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open ChoiceTape (Within)

namespace Propagation
variable {ns js : List Nat} {ts : List Observation} {g : Graph ns ts}
    {done : Picks}

private theorem collect (is : List Nat) (full : ∀ i ∈ is, ∃ j, done[i]? = some j) :
    (is.mapM fun i => done[i]?) = some (is.map fun i => done[i]?.getD 0) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨j,hit⟩ := full i List.mem_cons_self
    simp [hit,ih (fun k mem => full k (List.mem_cons_of_mem _ mem))]

private theorem within (len : js.length = ns.length)
    (ok : Bounded ns (fun i => js[i]?)) : Within ns js := by
  induction ns generalizing js with
  | nil =>
    cases js <;> simp_all [Within.nil]
  | cons n ns ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      obtain ⟨_,atHead,lt⟩ := ok 0 j rfl
      cases atHead
      exact .cons lt (ih (Nat.succ.inj len) (fun k => ok (k+1)))

theorem finish_ok (h : GraphOK g)
    (bounded : Bounded ns (fun i => done[i]?))
    (closed : Closed g (fun i => done[i]?))
    (full : ∀ i, i < ns.length → ∃ j, done[i]? = some j) :
    ∃ js proof, finish ns ts done = .found js proof := by
  let js := (List.range ns.length).map fun i => done[i]?.getD 0
  have len : js.length = ns.length := by simp [js]
  have same : (fun i : Nat => js[i]?) = (fun i : Nat => done[i]?) := by
    funext i
    by_cases low : i < ns.length
    · obtain ⟨_,hit⟩ := full i low
      simp [js,List.getElem?_range low,hit]
    · rw [List.getElem?_eq_none (by omega : js.length ≤ i)]
      cases hit : done[i]? with
      | none => rfl
      | some j =>
        obtain ⟨_,cell,_⟩ := bounded i j hit
        rw [List.getElem?_eq_none (by omega : ns.length ≤ i)] at cell
        contradiction
  rw [← same] at bounded closed
  have ok := h.valid js (within len bounded) closed
  have active : inRange ns js && ts.all (agrees js.toArray) := by
    simpa [Valid,List.all_eq_true,range_iff,agrees_iff] using ok
  refine ⟨js,ok,?_⟩
  rw [finish,collect _ (fun i hi => full i (List.mem_range.mp hi))]
  change checked ns ts js = _
  simp [checked,active]

-- The propagation branch has neither an internal failure nor a need
-- to retry a component under a different preceding assignment.
theorem solveWith_graph {fuel : Nat} (admit : preflight ns ts)
    (built : graph ns ts = some g) (fallback : Nat → Outcome ns ts) :
    solveWith ns ts fuel fallback ≠ .failed ∧ solveWith ns ts fuel fallback ≠ .unsupported := by
  have valid := graph_ok (preflight_iff.mp admit).1 built
  rw [solveWith,if_pos admit]
  dsimp only
  split <;> try simp
  rw [built]
  dsimp only
  generalize leftDef : fuel - _ = left
  have result := search_ok valid left
  cases run : search g left with
  | error stop =>
    rw [run] at result
    cases stop <;> simp at result ⊢
  | ok pair =>
    rw [run] at result
    obtain ⟨done,_⟩ := pair
    obtain ⟨_,_,proposed⟩ := finish_ok valid result.1 result.2.1 result.2.2
    simp [proposed]

#print axioms finish_ok
#print axioms solveWith_graph
end Propagation

open Propagation (graph solveWith_graph)
variable {ns : List Nat} {ts : List Observation}

-- The only way to differ from the original billed walk is to deliver
-- a complete, checked assignment. In particular, the failed fast path
-- cannot lose a solution or cause a new exhaustion at any allowance.
theorem Cover.fallback_eq {fuel : Nat} :
    fallback ns ts fuel = propose ns ts fuel ∨
      ∃ js h, fallback ns ts fuel = .found js h := by
  by_cases fit : (estimate ns ts).cost ≤ fuel
  · cases built : matrix ns ts
    simp only [fallback,propose,preparation,if_pos fit,built]
    split
    · rename_i xs ok _
      exact .inr ⟨xs,ok,rfl⟩
    · exact .inl rfl
  · simp [fallback,propose,preparation,fit]

#print axioms Cover.fallback_eq

-- The fallback handles precisely the observations for which graph
-- construction returned none. Failure can only come from a completed
-- cover search. A preflight refusal or exhausted budget is distinct.
theorem search_complete {fuel : Nat} (admit : preflight ns ts)
    (finished : search ns ts fuel ≠ .exhausted) :
    (∃ js h, search ns ts fuel = .found js h) ↔
    ∃ js, Valid ns ts js := by
  constructor
  · rintro ⟨js,h,_⟩; exact ⟨js,h⟩
  intro yes
  cases built : graph ns ts with
  | none =>
    unfold ChoiceRelation.search solveWith at finished ⊢
    simp only [if_pos admit,built] at finished ⊢
    split at finished <;> try contradiction
    rename_i room
    rw [if_pos room]
    generalize fuel - _ = left at finished ⊢
    rcases Cover.fallback_eq (ns:=ns) (ts:=ts) (fuel:=left) with same|hit
    · rw [same] at finished ⊢
      exact (Cover.complete (preflight_iff.mp admit).1 finished).mpr yes
    · exact hit
  | some g =>
    have outcome : search ns ts fuel ≠ .failed ∧
        search ns ts fuel ≠ .unsupported :=
      solveWith_graph (fuel:=fuel) admit built (Cover.fallback ns ts)
    cases answer : search ns ts fuel with
    | found js h => exact ⟨js,h,rfl⟩
    | impossible no => exact False.elim (no yes.choose yes.choose_spec)
    | failed => exact False.elim (outcome.1 answer)
    | unsupported => exact False.elim (outcome.2 answer)
    | exhausted => contradiction

#print axioms search_complete
end No.ChoiceRelation

import ChoiceSearchSound
import ChoiceMergeCost

/- An input selects one search procedure. The graph admits a fixed
   upper bound. When no graph is available, the finite trace
   bounds the fallback even if a forward pass finishes earlier. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open Propagation (graph seedCost graph_ok)
open LFRelative.ExactCover (Visited setup charge length_le_charge)

def initialCost (ns : List Nat) (ts : List Observation) :=
  3 * ns.length + ns.sum + 2 * ts.length + 6 * budget ns ts

def allowance (ns : List Nat) (ts : List Observation) (work : Nat) : Prop :=
  match graph ns ts with
  | some g => work = ns.sum * seedCost g
  | none =>
    let (n,ps) := Cover.matrix ns ts
    let r := Cover.review ns ts
    ∃ trace out, Visited n r [.split (Cover.supported n ps ts)] trace out ∧
      work = Cover.preparation ns ts + setup n ps + charge r trace

variable {ns : List Nat} {ts : List Observation} {work fuel : Nat}

theorem finite_allowance (ok : WellFormed ns ts) : ∃ work, allowance ns ts work := by
  unfold allowance
  cases graph ns ts with
  | some g => exact ⟨_,rfl⟩
  | none =>
    have result := Cover.billed ok
    cases eq : Cover.matrix ns ts
    rw [eq] at result
    obtain ⟨trace,out,seen,_⟩ := result
    exact ⟨_,trace,out,seen,rfl⟩

private theorem fallback_paid (ok : WellFormed ns ts) (no : graph ns ts = none)
    (budgeted : allowance ns ts work) (enough : work ≤ fuel) :
    Cover.propose ns ts fuel ≠ .exhausted ∧ Cover.propose ns ts fuel ≠ .unsupported := by
  unfold allowance at budgeted
  rw [no] at budgeted
  cases eq : Cover.matrix ns ts with
  | mk n ps =>
    rw [eq] at budgeted
    obtain ⟨trace,out,seen,rfl⟩ := budgeted
    have room : Cover.preparation ns ts ≤ fuel := by omega
    have fits : setup n ps ≤ fuel - Cover.preparation ns ts := by omega
    let left := fuel - Cover.preparation ns ts - setup n ps
    have paid : charge (Cover.review ns ts) trace ≤ left := by unfold left; omega
    have hit := seen.exact left left
    rw [if_pos (And.intro (Nat.le_trans (length_le_charge _ _) paid) paid)] at hit
    unfold left at hit
    have live := Cover.in_range ok
    rw [eq] at live
    unfold Cover.supported at hit
    simp only [Cover.propose,Cover.resume,eq,if_pos room,LFRelative.ExactCover.searchWith,
      live,Bool.and_true,decide_eq_true_eq,if_pos fits,hit]
    cases out with
    | none => simp
    | some xs =>
      simp only [Propagation.checked]
      split <;> simp

#print axioms finite_allowance

-- Local success cannot short-circuit any unchecked row. A checked
-- assignment is guaranteed exactly when the original relation holds.
theorem search_funded (admit : preflight ns ts) (budgeted : allowance ns ts work)
    (room : initialCost ns ts + work ≤ fuel) :
    search ns ts fuel ≠ .exhausted ∧ search ns ts fuel ≠ .unsupported ∧
      ((∃ js h, search ns ts fuel = .found js h) ↔ ∃ js, Valid ns ts js) := by
  suffices done : search ns ts fuel ≠ .exhausted ∧ search ns ts fuel ≠ .unsupported from
    ⟨done.1,done.2,search_complete admit done.1⟩
  have wf := (preflight_iff.mp admit).1
  have enough : initialCost ns ts ≤ fuel := by omega
  have left : work ≤ fuel - initialCost ns ts := by omega
  unfold search solveWith
  unfold initialCost at enough left
  simp only [if_pos admit,if_pos enough]
  cases built : graph ns ts with
  | none =>
    dsimp only
    generalize fuel - _ = rest at left ⊢
    rcases Cover.fallback_eq (ns:=ns) (ts:=ts) (fuel:=rest) with same|⟨_,_,hit⟩
    · rw [same]
      exact fallback_paid wf built budgeted left
    · simp [hit]
  | some g =>
    unfold allowance at budgeted
    rw [built] at budgeted
    subst work
    have valid := graph_ok wf built
    have paid := Propagation.search_paid valid _ left
    dsimp only
    cases h : Propagation.search g _ with
    | error stop =>
      rw [h] at paid
      cases stop <;> simp [Propagation.Paid] at paid ⊢
    | ok result =>
      obtain ⟨done,l⟩ := result
      have good := Propagation.search_ok valid (fuel - initialCost ns ts)
      unfold initialCost at good
      rw [h] at good
      obtain ⟨_,_,solved⟩ := Propagation.finish_ok valid good.1 good.2.1 good.2.2
      simp [solved]

theorem search_total (admit : preflight ns ts) :
    ∃ bound, ∀ fuel ≥ bound,
      search ns ts fuel ≠ .exhausted ∧ search ns ts fuel ≠ .unsupported ∧
      ((∃ js h, search ns ts fuel = .found js h) ↔ ∃ js, Valid ns ts js) := by
  obtain ⟨work,rate⟩ := finite_allowance (preflight_iff.mp admit).1
  exact ⟨initialCost ns ts + work,fun _ h => search_funded admit rate h⟩

#print axioms search_funded
#print axioms search_total
end No.ChoiceRelation

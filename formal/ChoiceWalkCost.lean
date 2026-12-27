import ChoiceCost
import ChoiceWalk

/- Each unassigned row reserves a complete outgoing visit. On first
   assignment this allowance moves to the queue. A repeated assignment
   consumes just its own job, including on cycles and parallel edges. -/
namespace No.ChoiceRelation.Propagation
set_option autoImplicit false
open Std (TreeMap)
variable {ns : List Nat} {ts : List Observation} {P : List Nat → Prop}
    {g : Graph ns ts} {seen : Seen P} {x : Fact P} {jobs : List (Job ns ts P)}

private def reserve (g : Graph ns ts) (seen : Seen P) (is : List Nat) :=
  (is.map fun i => if (seen[i]?).isSome then 0 else rowCost g i).sum

private theorem moved (g : Graph ns ts) (fresh : seen[x.row]? = none)
    (is : List Nat) :
    reserve g seen is = reserve g (seen.insert x.row x) is + is.count x.row * rowCost g x.row := by
  induction is with
  | nil => simp [reserve]
  | cons i is ih =>
    by_cases same : x.row = i
    · subst i
      have absent : x.row ∉ seen := by simpa using fresh
      simp [reserve,absent,Nat.add_mul] at ih ⊢
      omega
    · simp [reserve,same,Ne.symm same] at ih ⊢
      omega

private def price : Job ns ts P → Nat
  | .assign _ => 1
  | .visit _ es => 1+2*es.length

private def account (g : Graph ns ts) (seen : Seen P) (jobs : List (Job ns ts P)) :=
  (jobs.map price).sum + reserve g seen (List.range ns.length)

private theorem transfer (g : Graph ns ts) (jobs : List (Job ns ts P))
    (fresh : seen[x.row]? = none) (legal : Legal ns x) :
    account g seen (.assign x::jobs) =
      account g (seen.insert x.row x) (.visit x (g[x.row]?.getD [])::jobs) + 1 := by
  obtain ⟨_,hit,_⟩ := legal
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hit
  simp only [account,moved g fresh,List.count_range,if_pos bound,Nat.one_mul,
    List.map_cons,List.sum_cons,price,rowCost]
  omega

private theorem Paid.step {fuel work left : Nat} {α : Type} {z : Except (Stop P) (α × Nat)}
    (h : Paid fuel left z) (eq : work = left + 1) : Paid (fuel+1) work z := by
  cases z with
  | ok => simp only [Paid] at h ⊢; omega
  | error stop => cases stop <;> simp only [Paid] at h ⊢ <;> omega

private theorem metered (ok : GraphOK g) (valid : ∀ js, P js → Valid ns ts js)
    (keyed : Keyed ns seen) (ready : ∀ j ∈ jobs, Ready g j) (fuel : Nat)
    (room : account g seen jobs ≤ fuel) :
    Paid fuel (account g seen jobs) (walk g valid seen jobs fuel) := by
  induction fuel generalizing seen jobs with
  | zero =>
    cases jobs with
    | nil => simp [walk,Paid]
    | cons j jobs => cases j <;> simp [account,price] at room
  | succ fuel ih =>
    cases jobs with
    | nil => simp [walk,Paid]
    | cons job jobs =>
      obtain ⟨first,later⟩ := List.forall_mem_cons.mp ready
      cases job with
      | assign x =>
        rw [walk]
        cases hit : seen[x.row]? with
        | none =>
          have moved := transfer g jobs hit first
          exact (ih (keyed.insert first)
            (jobs:=.visit x (g[x.row]?.getD []) :: jobs)
            (List.forall_mem_cons.mpr ⟨⟨first,List.Subset.refl _⟩,later⟩) (by omega)).step moved
        | some y =>
          have same := (keyed x.row y hit).1.symm
          have debit : account g seen (.assign x::jobs) = account g seen jobs + 1 := by
            simp only [account,List.map_cons,List.sum_cons,price]; omega
          simp only [dif_pos same]
          split
          · exact (ih keyed later (by omega)).step debit
          · simp only [Paid]; omega
      | visit x es =>
        rcases first with ⟨legal,sub⟩
        cases es with
        | nil =>
          have debit : account g seen (.visit x []::jobs) = account g seen jobs + 1 := by
            simp only [account,List.map_cons,List.sum_cons,price,List.length_nil]; omega
          rw [walk]
          exact (ih keyed later (by omega)).step debit
        | cons e es =>
          have mem := sub List.mem_cons_self
          have src := (ok.src _ _ mem).symm
          rw [walk]
          have next := follow_checked ok valid legal e mem fuel
          cases hit : follow valid x e fuel with
          | error stop =>
            rw [follow,dif_pos src] at hit
            split at hit
            · cases hit
              simp only [Paid,account,List.map_cons,List.sum_cons,price]
              omega
            · contradiction
          | ok y =>
            rw [hit] at next
            have debit : account g seen (.visit x (e::es)::jobs) =
                account g seen (.assign y :: .visit x es :: jobs) + 1 := by
              simp only [account,List.map_cons,List.sum_cons,price,List.length_cons]; omega
            exact (ih keyed (jobs:=.assign y :: .visit x es :: jobs)
              (List.forall_mem_cons.mpr ⟨next.1,List.forall_mem_cons.mpr
                ⟨⟨legal,fun _ h => sub (List.mem_cons_of_mem _ h)⟩,later⟩⟩) (by omega)).step debit

theorem walk_paid (ok : GraphOK g) (valid : ∀ js, P js → Valid ns ts js)
    (x : Fact P) {n fuel : Nat} (atRow : ns[x.row]? = some n) (lt : x.digit < n)
    (room : seedCost g ≤ fuel) :
    Paid fuel (seedCost g) (walk g valid ∅ [.assign x] fuel) := by
  have eq : account g ∅ [.assign x] = seedCost g := by
    simp [account,price,reserve,seedCost]
  rw [←eq] at room ⊢
  exact metered (seen:=∅) (jobs:=[.assign x]) ok valid (by simp [Keyed])
    (List.forall_mem_singleton.mpr ⟨n,atRow,lt⟩) fuel room

#print axioms walk_paid
end No.ChoiceRelation.Propagation

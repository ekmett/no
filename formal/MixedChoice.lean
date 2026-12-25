import MixedSchema
import ScheduleFit

/- The signature already checked the lexical level of each clause
   parameter. Carry that fact through coverage and return inversion
   to the bounded matcher used by the executable schedule. -/
namespace No.Coverage.Schedule.Data

private theorem bounded {r : Clause} {ps : Parameters} (same : Corresponds r ps) :
    ∀ i ∈ r.params, i < 4096 := by
  intro i member
  obtain ⟨⟨b,j⟩,hit,eq⟩ := List.mem_filterMap.mp member
  cases b with
  | premise => contradiction
  | param hidden =>
    cases eq
    have recorded : (i,slotRole (.param hidden)) ∈ ps.map (fun (i,p) => (i.val,p.role)) := by
      rw [same]
      exact List.mem_filterMap.mpr ⟨_,hit,rfl⟩
    obtain ⟨⟨k,p⟩,_,matched⟩ := List.mem_map.mp recorded
    exact (Prod.mk.inj matched).1 ▸ k.isLt

private theorem returned {d r needed test ks cs}
    (ok : checkSpineBy d r needed test ks cs = true) :
    ∀ c ∈ cs, ∀ i ∈ vars c.result, i ∈ r.params := by
  induction cs generalizing ks with
  | nil => simp
  | cons c cs ih =>
    rw [checkSpineBy,Option.any_eq_true] at ok
    obtain ⟨m,_,step⟩ := ok
    simp only [Bool.and_eq_true] at step
    refine List.forall_mem_cons.mpr ⟨?_,ih step.2⟩
    intro i mem
    exact List.contains_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp step.1.1.2 i mem)).1

variable {d : Checked} {q : OrderedPlan}

theorem return_bound (ok : CoverageAt d.group.dispatch q.toPlan) {r : Clause} {c : Call}
    (member : q ∈ d.group.members) (clause : r ∈ q.clauses) (call : c ∈ r.calls) :
    ∀ i ∈ vars c.result, i < 4096 := by
  have checked := coversBy.calls ok.pass clause
  exact fun i hit => bounded (d.roles _ member _ clause) i (returned checked c call i hit)

theorem Valid.return_bound (ok : Valid d) {r : Clause} {c : Call}
    (member : q ∈ d.group.members) (clause : r ∈ q.clauses) (call : c ∈ r.calls) :
    ∀ i ∈ vars c.result, i < 4096 :=
  Data.return_bound (ok.coverage member) member clause call

theorem head_bound (member : q ∈ d.group.members) (ok : CoverageAt d.group.dispatch q.toPlan) :
    ∀ r ∈ q.clauses, ∀ i ∈ learn r.inputs, i < 4096 := by
  intro r clause i seen
  have test := coversBy.rule ok.pass clause
  simp only [validBy,headFits,Bool.and_eq_true] at test
  exact bounded (d.roles _ member _ clause) i
    (List.contains_iff.mp (List.all_eq_true.mp test.1.1.2 i (List.mem_append_left _ seen)))

theorem Valid.head_bound (ok : Valid d) (member : q ∈ d.group.members) :
    ∀ r ∈ q.clauses, ∀ i ∈ learn r.inputs, i < 4096 :=
  Data.head_bound member (ok.coverage member)

theorem first_match {sig xs} (member : q ∈ d.group.members)
    (cov : CoverageAt d.group.dispatch q.toPlan) (shape : shapes q.toPlan)
    (profile : matchesInputs sig (d.family q.family).params q.toPlan)
    (inputs : arguments sig (d.family q.family).params xs) :
    ∃ r args, Fold.select xs q.clauses = some (r,args) ∧ Fold.First xs q.clauses r ∧
      r ∈ q.clauses ∧ request (assignment args) r.inputs = xs ∧
      Fold.Tracks (assignment args) (assignment args) (learn r.inputs) ∧
      Resumes d.group.dispatch q.toPlan r xs (learn r.inputs) r.calls (assignment args) := by
  have canonical := input profile shape inputs
  obtain ⟨_,member',_,matching,_⟩ := localResume cov shape canonical
  obtain ⟨r,args,selected,first,owner,head,trace⟩ :=
    Fold.first_match canonical.2.1 (head_bound member cov) ⟨_,member',_,matching⟩
  refine ⟨r,args,selected,first,owner,head,trace,?_⟩
  rw [← head]
  exact selectedResume cov owner (by rw [head]; exact canonical.2.1)

theorem Valid.first (ok : Valid d) {xs : Row} (member : q ∈ d.group.members)
    (inputs : arguments d.sig (d.family q.family).params xs) :
    ∃ r args, Fold.select xs q.clauses = some (r,args) ∧ Fold.First xs q.clauses r ∧
      r ∈ q.clauses ∧ request (assignment args) r.inputs = xs ∧
      Fold.Tracks (assignment args) (assignment args) (learn r.inputs) ∧
      Resumes d.group.dispatch q.toPlan r xs (learn r.inputs) r.calls (assignment args) := by
  obtain ⟨_,shape,profile⟩ := ok.profiles q member
  exact first_match member (ok.coverage member) shape profile inputs

#print axioms Valid.head_bound
#print axioms Valid.first
#print axioms Valid.return_bound
end No.Coverage.Schedule.Data

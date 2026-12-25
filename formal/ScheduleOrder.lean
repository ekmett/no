import ScheduleText

/- Structural descent of the actual projected requests. Every call may
   choose a different decreasing position. The surrounding prefix must
   be unchanged under the very substitution instantiating this clause.
   No bound on the remaining positions can be assumed. -/
namespace No.Coverage.Schedule

def lexSmaller (r : Clause) (c : Call) : List Nat → Bool
  | [] => false
  | i :: is => decreases i r c ||
      (decide (c.inputs[i]? = r.inputs[i]?) && lexSmaller r c is)

def lexOrder : List Nat → WellFoundedRelation Row
  | [] => emptyWf
  | i :: is => invImage (fun xs => (size (xs[i]?.getD (.var 0)),xs))
      (Prod.lex Nat.lt_wfRel (lexOrder is))

theorem lexStrict {r c is} (ok : lexSmaller r c is = true) (s) :
    (lexOrder is).rel (request s c.inputs) (request s r.inputs) := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    simp only [lexSmaller,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply Prod.lex_def.mpr
    rcases ok with smaller | ⟨same,rest⟩
    · exact .inl (strict smaller s)
    · exact .inr ⟨by simp only [request,List.getElem?_map,same],ih rest⟩

-- Even a partial relation can have a well-founded call graph. Only the
-- actual arguments and output need values, independent of whether any
-- constructor exists at those types or every result can be matched.
def ordered (p : OrderedPlan) :=
  (vars p.output).all (· < p.inputs.length) &&
    p.clauses.all fun r =>
      headFits p.toPlan r &&
      checkSpineBy (.single p.toPlan) r (vars r.result)
        (fun _ c _ => lexSmaller r c p.positions) (learn r.inputs) r.calls

def Calls (p : Plan) (child parent : Row) :=
  ∃ r ∈ p.clauses, ∃ c ∈ r.calls, ∃ s,
    child = request s c.inputs ∧ parent = request s r.inputs

private theorem lexSteps {p : OrderedPlan} (ok : ordered p = true)
    {r : Clause} (member : r ∈ p.clauses) : ∀ c ∈ r.calls, lexSmaller r c p.positions = true := by
  have steps := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r member)).2
  exact checkSpineBy.each steps (fun _ _ _ _ h => h)

theorem terminating {p : OrderedPlan} (ok : ordered p = true) : WellFounded (Calls p.toPlan) := by
  apply Subrelation.wf _ (lexOrder p.positions).wf
  rintro _ _ ⟨r,hr,c,hc,s,rfl,rfl⟩
  exact lexStrict (lexSteps ok hr c hc) s

def checkTermination (text : String) : Option OrderedPlan := do
  let p ← parseOrdered text
  guard (ordered p)
  return p

theorem checkedTermination {text p} (ok : checkTermination text = some p) :
    WellFounded (Calls p.toPlan) := by
  simp [checkTermination,Option.bind_eq_some_iff,guard] at ok
  exact terminating ok.2

-- The stronger local judgment checks every output inversion and
-- closes every parameter. Forgetting those obligations retains the
-- exact order test on the same request spine.
theorem coversWith_ordered {p : OrderedPlan}
    (ok : coversWith p.toPlan (fun r c => lexSmaller r c p.positions) = true) :
    ordered p = true := by
  obtain ⟨input,rules⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp input).1,?_⟩
  apply List.all_eq_true.mpr
  intro r mem
  have checked := List.all_eq_true.mp rules r mem
  obtain ⟨head,calls⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  exact Bool.and_eq_true_iff.mpr ⟨head,checkSpineBy.weaken calls
    (fun _ h => List.mem_append_right _ h)
    (fun _ _ _ _ _ h => (Bool.and_eq_true_iff.mp h).1)⟩

-- One pass through the calls checks exactly the conjunction of the
-- two independent judgments, for any number of selected coordinates.
theorem coversWith_iff {p : OrderedPlan} :
    coversWith p.toPlan (fun r c => lexSmaller r c p.positions) = true ↔
      covers p.toPlan = true ∧ ordered p = true :=
  ⟨fun ok => ⟨coversWith_covers ok,coversWith_ordered ok⟩,
   fun ⟨cov,ord⟩ => coversWith.weaken cov (fun _ hr _ hc _ => lexSteps ord hr _ hc)⟩

theorem ordered_singleton {p : Plan} (ok : accepts p = true) :
    ordered ⟨p,[]⟩ = true := by
  apply coversWith_ordered
  refine coversWith.weaken (accepts_coversWith ok) ?_
  intro r _ c _ dec
  simp [OrderedPlan.positions,lexSmaller,dec]

theorem checkTermination_of_checked {text p} (ok : checkText text = some p) :
    checkTermination text = some ⟨p,[]⟩ := by
  simp [checkText,Option.bind_eq_some_iff,guard] at ok
  have parsed := ok.1
  unfold parse at parsed
  obtain ⟨⟨q,t⟩,read,rest⟩ := Option.bind_eq_some_iff.mp parsed
  cases t with
  | nil =>
    have eq : q = p := Option.some.inj rest
    subst q
    simp [checkTermination,read,guard,ordered_singleton ok.2]
  | cons => contradiction

#print axioms coversWith_iff
#print axioms checkTermination_of_checked
#print axioms lexStrict
#print axioms checkedTermination
end No.Coverage.Schedule

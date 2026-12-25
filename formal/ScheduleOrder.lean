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
      checkSpine p.toPlan r (vars r.result)
        (fun _ c => lexSmaller r c p.positions) (learn r.inputs) r.calls

def Calls (p : Plan) (child parent : Row) :=
  ∃ r ∈ p.clauses, ∃ c ∈ r.calls, ∃ s,
    child = request s c.inputs ∧ parent = request s r.inputs

theorem terminating {p : OrderedPlan} (ok : ordered p = true) : WellFounded (Calls p.toPlan) := by
  apply Subrelation.wf _ (lexOrder p.positions).wf
  rintro _ _ ⟨r,hr,c,hc,s,rfl,rfl⟩
  apply lexStrict
  have steps := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r hr)).2
  suffices ∀ cs ks, checkSpine p.toPlan r (vars r.result)
      (fun _ d => lexSmaller r d p.positions) ks cs = true →
      c ∈ cs → lexSmaller r c p.positions = true from this _ _ steps hc
  intro cs
  induction cs with
  | nil => simp
  | cons d ds ih =>
    intro ks good mem
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp good
    rcases List.mem_cons.mp mem with rfl | later
    · exact (Bool.and_eq_true_iff.mp first).2
    · exact ih _ rest later

def checkTermination (text : String) : Option OrderedPlan := do
  let p ← parseOrdered text
  guard (ordered p)
  return p

theorem checkedTermination {text p} (ok : checkTermination text = some p) :
    WellFounded (Calls p.toPlan) := by
  simp [checkTermination,Option.bind_eq_some_iff,guard] at ok
  exact terminating ok.2

-- The original schedule checks discharge every obligation of this
-- narrower theorem with the very same selected input.
private theorem singleton {p : Plan} (ok : accepts p = true) :
    ordered ⟨p,[]⟩ = true := by
  simp only [ordered,OrderedPlan.positions,accepts,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  refine ⟨ok.1.1.2,?_⟩
  intro r hr
  have validRule := ok.2 r hr
  simp only [valid,Bool.and_eq_true] at validRule
  refine ⟨validRule.1.1,?_⟩
  suffices ∀ ks cs, checkCalls p r ks cs = true → checkSpine p r (vars r.result)
      (fun _ c => lexSmaller r c [p.order]) ks cs = true from
    this _ _ validRule.1.2
  intro ks cs
  induction cs generalizing ks with
  | nil => simp [checkCalls,checkSpine,List.all_append]
  | cons d ds ih =>
    intro good
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨data,step⟩ := Bool.and_eq_true_iff.mp first
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨data,?_⟩,ih _ rest⟩
    simp [lexSmaller,(Bool.and_eq_true_iff.mp step).1]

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
    simp [checkTermination,read,guard,singleton ok.2]
  | cons => contradiction

#print axioms checkTermination_of_checked
#print axioms lexStrict
#print axioms checkedTermination
end No.Coverage.Schedule

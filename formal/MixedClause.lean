import MixedInput
import FoldGround

/- Check a clause at its own family telescope and each premise at the
   callee's telescope. Slot types use clause levels, while family domains
   and results use positions in the corresponding input row. -/
namespace No.Coverage.Schedule.Data

def Known (sig : Signature) (env : Env) (s : Sub) (ks : List Nat) :=
  ∀ i ∈ ks, ∃ a, env i = some a ∧ Typed sig (s i) (act s a)

private def application (sig : Signature) (env : Env) (t : Telescope) (xs : Row) (y : P) :=
  t.params.zipIdx.all (fun (p,i) => inScope i p.domain) &&
    inScope t.params.length t.result &&
    argumentsAt sig env t.params xs &&
    has sig env y (act (assignment xs) t.result)

def clauses (sig : Signature) (family : String → Telescope) (bindings : Clause → Env)
    (g : Group) :=
  g.members.all fun q => q.clauses.all fun r =>
    let check := application sig (bindings r)
    check (family q.family) r.inputs r.result &&
      r.calls.all fun c => check (family c.family) c.inputs c.result

-- A parameter may depend on preceding inputs. Reading the whole row
-- at once is sound because its domain was checked at the prefix length.
-- A successful check of the original patterns also works after
-- appending declarations. All original constructor lookups win.
theorem clauses_append {sig family bindings g}
    (ok : clauses sig family bindings g) (extra : Signature) :
    clauses (sig ++ extra) family bindings g := by
  have lift {env x t} (old : has sig env x t) : has (sig ++ extra) env x t :=
    (has_append old extra (ok:=fun _ => true) (by simp)).1
  have step {env t xs y} (old : application sig env t xs y) :
      application (sig ++ extra) env t xs y := by
    simp only [application,Bool.and_eq_true,argumentsAt_iff] at old ⊢
    refine ⟨⟨old.1.1,old.1.2.1,?_⟩,lift old.2⟩
    intro i p pos
    obtain ⟨v,hit,typed⟩ := old.1.2.2 i p pos
    exact ⟨v,hit,lift typed⟩
  simp only [clauses,Bool.and_eq_true,List.all_eq_true] at ok ⊢
  exact fun p member r clause =>
    ⟨step (ok p member r clause).1,fun c call => step ((ok p member r clause).2 c call)⟩

private theorem domain_scope {t : Telescope} {xs : Row}
    (scope : t.params.zipIdx.all fun (p,i) => inScope i p.domain)
    (len : xs.length = t.params.length) {i : Nat} {p : Parameter}
    (slot : t.params[i]? = some p) : inScope xs.length p.domain := by
  have prior := List.all_eq_true.mp scope (p,i) (List.mem_zipIdx_iff_getElem?.mpr slot)
  have lt : i < xs.length := len.symm ▸ (List.getElem?_eq_some_iff.mp slot).choose
  exact List.all_eq_true.mpr fun j mem =>
    decide_eq_true (Nat.lt_trans (of_decide_eq_true (List.all_eq_true.mp prior j mem)) lt)

-- Inverting the actual values recovers all levels of the input row.
-- Conversely the recovered levels suffice to type the next call,
-- including a result whose sort depends on those very inputs.
private theorem application_act {sig env t xs y} (ok : application sig env t xs y) (s : Sub) :
    (arguments sig t.params (request s xs) ↔ Known sig env s (learn xs)) ∧
    (Typed sig (act s y) (act (assignment (request s xs)) t.result) ↔
      Known sig env s (vars y)) := by
  simp only [application,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨scope,result⟩,inputs⟩,out⟩ := ok
  obtain ⟨len,args⟩ := argumentsAt_iff.mp inputs
  have each {i : Nat} {p : Parameter} (slot : t.params[i]? = some p) :
      ∃ x, xs[i]? = some x ∧ (request s xs)[i]? = some (act s x) ∧
        (Typed sig (act s x) (act (assignment (request s xs)) p.domain) ↔
          Known sig env s (vars x)) := by
    obtain ⟨x,hit,checked⟩ := args i p slot
    refine ⟨x,hit,by simp [request,hit],?_⟩
    rw [← assignment_act (domain_scope scope len slot) s]
    exact has_act checked s
  constructor
  · rw [arguments_iff]
    constructor
    · intro supplied j mem
      obtain ⟨x,row,here⟩ := List.mem_flatMap.mp mem
      obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp row
      have lt : i < t.params.length := len ▸ (List.getElem?_eq_some_iff.mp hit).choose
      have atIx := List.getElem?_eq_getElem lt
      obtain ⟨_,seen,sub,law⟩ := each atIx
      cases Option.some.inj (hit.symm.trans seen)
      obtain ⟨_,found,typed⟩ := supplied.2 i _ atIx
      cases Option.some.inj (found.symm.trans sub)
      exact law.mp typed j here
    · intro known
      refine ⟨by simp [request,len],?_⟩
      intro i p slot
      obtain ⟨x,hit,sub,law⟩ := each slot
      exact ⟨_,sub,law.mpr fun j mem =>
        known j (List.mem_flatMap.mpr ⟨x,List.mem_of_getElem? hit,mem⟩)⟩
  · rw [← assignment_act (xs:=xs) (dom:=t.result) (by rwa [len]) s]
    exact has_act out s

-- Keep the declaring clause for variables, and the resolved family
-- and whole input row for the index of an answer.
def contract (sig : Signature) (family : String → Telescope) (bindings : Clause → Env) : Contract :=
  ⟨fun p xs => arguments sig (family p.family).params xs,
   fun p xs y => Typed sig y (act (assignment xs) (family p.family).result),
   fun r s i => ∃ a, bindings r i = some a ∧ Typed sig (s i) (act s a)⟩

theorem reentry {sig family bindings g} {q : OrderedPlan} (ok : clauses sig family bindings g)
    (member : q ∈ g.members) (shape : shapes q.toPlan = true)
    (inputs : matchesInputs sig (family q.family).params q.toPlan = true) :
    Reentry q.toPlan (contract sig family bindings) g.dispatch := by
  simp only [clauses,List.all_eq_true,Bool.and_eq_true] at ok
  have rules := ok q member
  constructor
  · exact input inputs shape
  · intro r s hr
    exact (application_act (rules _ hr).1 s).1.mp
  · intro r c s hr hc _ m found _ _ known
    change arguments sig (family (g.dispatch.plan m).family).params _ = true
    rw [Group.resolved_name found]
    exact (application_act ((rules _ hr).2 c hc) s).1.mpr known
  · intro r c s hr hc m found typed
    apply (application_act ((rules _ hr).2 c hc) s).2.mp
    rw [←Group.resolved_name found]
    exact typed
  · intro r s hr
    exact (application_act (rules _ hr).1 s).2.mpr

-- Follow the schedule in call order. A premise adds bindings only
-- after its own input row checks and its answer has been inverted.
theorem inferClause {sig family bindings g} {q : OrderedPlan} {r : Clause} {s : Sub}
    {Q : Call → Prop} (ok : clauses sig family bindings g)
    (cov : CoverageAt g.dispatch q.toPlan) (member : q ∈ g.members) (clause : r ∈ q.clauses)
    (input : arguments sig (family q.family).params (request s r.inputs))
    (step : ∀ c ∈ r.calls,
      arguments sig (family c.family).params (request s c.inputs) →
      Typed sig (act s c.result) (act (assignment (request s c.inputs)) (family c.family).result) ∧ Q c) :
    Known sig (bindings r) s r.params ∧
    Typed sig (act s r.result) (act (assignment (request s r.inputs)) (family q.family).result) ∧
    ∀ c ∈ r.calls, Q c := by
  simp only [clauses,List.all_eq_true,Bool.and_eq_true] at ok
  obtain ⟨head,calls⟩ := ok q member r clause
  obtain ⟨enter,exit⟩ := application_act head s
  obtain ⟨known,proofs⟩ := Fold.walk
      (K:=fun i => ∃ a, bindings r i = some a ∧ Typed sig (s i) (act s a))
      (Q:=Q) (coversBy.calls cov.pass clause) (enter.mp input) (by
    intro c hc facts
    obtain ⟨args,out⟩ := application_act (calls c hc) s
    obtain ⟨answer,proof⟩ := step c hc (args.mpr facts)
    exact ⟨out.mp answer,proof⟩)
  obtain ⟨params,ready⟩ := List.forall_mem_append.mp known
  exact ⟨params,exit.mpr ready,proofs⟩

#print axioms reentry
#print axioms inferClause
end No.Coverage.Schedule.Data

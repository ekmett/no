import AmbientSlots

/- Local variables can act as payloads when all constructor splits
   remain exhaustive after closing the context over fresh symbols.
   Check the unchanged schedule with that larger signature. -/
namespace No.Coverage.Schedule.Data.Live.Ambient

def unchanged (d : Checked) (r : Clause) :=
  r.inputs.all (prior d) && prior d r.result &&
  (r.calls.all fun c => c.inputs.all (prior d) && prior d c.result) &&
  (r.params.all fun i => (d.bindings r i).any (prior d))

def profile (d : Checked) (ctx : Context) (p : OrderedPlan) :=
  d.group.covered p && shapes p.toPlan &&
  matchesInputs (extend d ctx) (d.family p.family).params p.toPlan &&
  matchesOutput (extend d ctx) p.toPlan &&
  clean d (d.family p.family) && p.clauses.all (unchanged d)

def covers (d : Checked) (ctx : Context) :=
  ready d ctx && clauses (extend d ctx) d.family d.bindings d.group &&
    d.group.members.all (profile d ctx)

structure Covered (d : Checked) (ctx : Context) : Prop where
  valid : ready d ctx
  rules : clauses (extend d ctx) d.family d.bindings d.group
  steps : ∀ p ∈ d.group.members, d.group.covered p
  shapesAt : ∀ p ∈ d.group.members, shapes p.toPlan
  inputs : ∀ p ∈ d.group.members, matchesInputs (extend d ctx) (d.family p.family).params p.toPlan
  outputs : ∀ p ∈ d.group.members, matchesOutput (extend d ctx) p.toPlan
  families : ∀ p ∈ d.group.members, clean d (d.family p.family)
  unchanged : ∀ p ∈ d.group.members, ∀ r ∈ p.clauses, Ambient.unchanged d r

theorem covered {d ctx} (ok : covers d ctx) : Covered d ctx := by
  simp only [covers,profile,Bool.and_eq_true,List.all_eq_true,and_assoc] at ok
  obtain ⟨clean,rules,all⟩ := ok
  exact ⟨clean,rules,fun p h => (all p h).1,fun p h => (all p h).2.1,
    fun p h => (all p h).2.2.1,fun p h => (all p h).2.2.2.1,
    fun p h => (all p h).2.2.2.2.1,fun p h => (all p h).2.2.2.2.2⟩

theorem terminates {d ctx} (ok : covers d ctx) : WellFounded d.group.Calls :=
  Group.terminates (Group.ordered_of_coverage (covered ok).steps)

private theorem requests {d xs} (ok : ∀ p ∈ xs, prior d p) (s : Sub) :
    (request s xs).map (reopen d) = request (reopen d ∘ s) xs := by
  rw [request,request,List.map_map]
  exact List.map_congr_left fun x h => commute (ok _ h) s

-- Transfer every argument through the same reopening, including
-- premises at nonconsecutive positions in the telescope.
theorem reopen_derivation {d ctx f xs y} (ok : Covered d ctx)
    (proof : Group.Derives d.group f xs y)
    (given : arguments (extend d ctx) (d.family f).params xs) :
    Typed (extend d ctx) y (act (assignment xs) (d.family f).result) ∧
    ∃ t, Fold.Execution d.group (argument d ctx) Fold.anyClause
      f (xs.map (reopen d)) (reopen d y) t := by
  induction proof with
  | @apply p r s member owner _ _ ih =>
    obtain ⟨known,out,children⟩ := inferClause (Q:=fun c =>
      ∃ t, Fold.Execution d.group (argument d ctx) Fold.anyClause c.family
        ((request s c.inputs).map (reopen d)) (reopen d (act s c.result)) t)
      ok.rules (Group.coverage ok.steps member) member owner given ih
    have clear := ok.unchanged p member r owner
    simp only [unchanged,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true] at clear
    obtain ⟨⟨⟨lhs,rhs⟩,calls⟩,bindings⟩ := clear
    have each (i : Nat) b (hit : r.slots[i]? = some b) : ∃ a,
        Fold.Placed d.group (argument d ctx) Fold.anyClause p r (reopen d ∘ s) i b a := by
      cases b with
      | param h =>
        have mem := Fold.parameter hit
        obtain ⟨a,slot,typed⟩ := known i mem
        obtain ⟨b,pos,stable⟩ := bindings i mem
        cases Option.some.inj (slot.symm.trans pos)
        obtain ⟨valid,t,obj⟩ := recovered ok.valid typed
        rw [commute stable s] at valid
        exact ⟨(h,t),rfl,a,slot,valid,obj⟩
      | premise name ins value =>
        have mem : (⟨i,name,ins,value⟩ : Call) ∈ r.calls :=
          List.mem_filterMap.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩
        obtain ⟨t,child⟩ := children _ mem
        obtain ⟨left,right⟩ := calls _ mem
        rw [requests left,commute right] at child
        exact ⟨(false,t),rfl,child⟩
    obtain ⟨args,len,supplied⟩ := RuleTree.tabulate each
    rw [requests lhs,commute rhs]
    exact ⟨out,_,Fold.Execution.fromSlots member owner trivial len supplied⟩

-- Substitution of the nominal markers commutes with the dependent
-- telescope. Each field's domain is checked at the prefix it sees.
theorem close_arguments {d ctx p xs} (ok : Covered d ctx) (member : p ∈ d.group.members)
    (given : argumentsAt d.sig (env ctx) (d.family p.family).params xs) :
    arguments (extend d ctx) (d.family p.family).params (request (close d) xs) ∧
    (request (close d) xs).map (reopen d) = xs := by
  have schema := ok.families p member
  simp only [clean,Bool.and_eq_true,List.all_eq_true] at schema
  obtain ⟨size,fields⟩ := argumentsAt_iff.mp given
  constructor
  · apply arguments_iff.mpr
    refine ⟨by simp [request,size],?_⟩
    intro i t pos
    obtain ⟨a,atI,h⟩ := fields i t pos
    obtain ⟨yep,_⟩ := close_typed h
    have bound : i < xs.length := size.symm ▸ (List.getElem?_eq_some_iff.mp pos).choose
    have scope : inScope xs.length t.domain := by
      have atPair := (schema.2 (t,i) (List.mem_zipIdx_iff_getElem?.mpr pos)).2
      exact List.all_eq_true.mpr fun j mem =>
        decide_eq_true (Nat.lt_trans (of_decide_eq_true (List.all_eq_true.mp atPair j mem)) bound)
    rw [assignment_act scope] at yep
    exact ⟨_,by rw [request,List.getElem?_map,atI]; rfl,yep⟩
  · apply List.ext_getElem? (fun i => ?_)
    rw [List.getElem?_map,request,List.getElem?_map]
    cases hit : xs[i]? with
    | none => rfl
    | some a =>
      have bound := (List.getElem?_eq_some_iff.mp hit).choose
      rw [size] at bound
      obtain ⟨v,pos,read⟩ := fields i _ (List.getElem?_eq_getElem bound)
      cases Option.some.inj (hit.symm.trans pos)
      exact congrArg some (close_typed read).2

-- No restriction to a single grade or a single constructor per payload
-- sort is needed. The extension itself must pass the coverage checks.
theorem exists_execution {d ctx p xs} (ok : covers d ctx) (member : p ∈ d.group.members)
    (given : argumentsAt d.sig (env ctx) (d.family p.family).params xs) :
    ∃ y t, has d.sig (env ctx) y (act (assignment xs) (d.family p.family).result) ∧
      Fold.Execution d.group (argument d ctx) Fold.anyClause p.family xs y t := by
  have valid := covered ok
  obtain ⟨sealedInput,left⟩ := close_arguments valid member given
  have laws (q) (hq : q ∈ d.group.members) :=
    And.intro (valid.shapesAt q hq) (reentry valid.rules hq (valid.shapesAt q hq) (valid.inputs q hq))
  obtain ⟨y,derivation,_⟩ :=
    Group.solve valid.steps laws (p,request (close d) xs) member sealedInput
  obtain ⟨typed,t,proof⟩ := reopen_derivation valid derivation sealedInput
  have priorResult := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (valid.families p member)).1).1
  have objectType := (recovered valid.valid typed).1
  rw [commute priorResult,assigned,left] at objectType
  rw [left] at proof
  exact ⟨_,t,objectType,proof⟩

theorem live_answer {metadata headers frozen plan d ctx p x}
    (built : Live.check metadata headers frozen plan = some d)
    (covered : covers d ctx) (member : p ∈ d.group.members)
    (world : admits d ctx p)
    (given : argumentsAt d.sig (env ctx) (d.family p.family).params [x]) :
    WellFounded d.group.Calls ∧
    ∃ y t, typed d ctx p.family x y ∧
      Fold.Execution d.group (argument d ctx) Fold.anyClause p.family [x] y t ∧
      ∀ bits : Usage.Env, bits.length ≤ (Levels.keys (ctx.map Prod.fst)).length →
        execute d ctx bits x = execute d ctx bits y := by
  obtain ⟨y,t,answer,proof⟩ := exists_execution covered member given
  have valid : typed d ctx p.family x y := Bool.and_eq_true_iff.mpr ⟨given,answer⟩
  exact ⟨terminates covered,y,t,valid,proof,fun _ fit =>
    (linked built member world fit valid proof).2.2.2.2.2⟩

#print axioms terminates
#print axioms reopen_derivation
#print axioms close_arguments
#print axioms exists_execution
#print axioms live_answer

end No.Coverage.Schedule.Data.Live.Ambient

import ScopedPremise

/- Answer fidelity for the canonical, closed STLC interpretation.
   The diagram for each rule includes all inputs and results, including
   the omitted arguments. One finite table covers the entire derivation. -/
namespace No.Stlc.Hoas.Normalized
open No.Core No.Coverage
open No.Coverage.Schedule (Plan Clause Call request Closed DerivesVia Transport)
open No.Kernel (Grade)
open ScopedPremise (row template inspect)

private def literal (roles : List String) : Row :=
  let m := P.app (rigid roles "lit") (.var 0)
  let d := P.app (rigid roles "ofLit") (.var 0)
  [m,m,rigid roles "base",.app (rigid roles "evLit") (.var 0),d,d]

private def lambda (roles : List String) : Row :=
  let f := P.var 0
  let a := P.var 1
  let b := P.var 2
  let m := EvalScope.abstraction roles f
  let d := [a,f,b,P.var 3].foldl P.app (rigid roles "ofLam")
  [m,m,.app (.app (rigid roles "arr") a) b,.app (rigid roles "evLam") f,d,d]

-- Extend the joint parent/first/second diagram. The third input uses
-- exactly the recovered body and the earlier answer. The last result
-- is both the answer of this call and the conclusion of the clause.
private def application (roles : List String) : Row :=
  let f := P.var 1
  let v := P.var 3
  let w := P.var 4
  let e₃ := P.var 7
  let a := P.var 8
  let b := P.var 9
  let db := P.var 12
  let dv := P.var 13
  let dw := P.var 14
  template roles ++ [.app f v,w,b,e₃,.app (.app db v) dv,
    [a,f,b,db].foldl P.app (rigid roles "ofLam"),dv,dw,dw]

private def leaf (shape : Row) (r : Clause) :=
  r.calls.isEmpty && matchesRow shape (r.inputs ++ [r.result])

private def diagram (r : Clause) (first second third : Call) :=
  r.inputs ++ first.inputs ++ second.inputs ++ third.inputs ++
    [first.result,second.result,third.result,r.result]

private def fits (roles : List String) (r : Clause) (first second third : Call) :=
  decide (r.inputs.length = 5 ∧ first.inputs.length = 5 ∧
    second.inputs.length = 5 ∧ third.inputs.length = 5) &&
  matchesRow (application roles) (diagram r first second third)

private def checkApp (p : Plan) (ev ty : Axis) (r : Clause) :
    Option (List String × Grade) := do
  let [first,second,third] := r.calls | failure
  let (roles,q) ← inspect p ev ty r first second third
  guard (fits roles r first second third)
  return (roles,q)

def recognize (p : Plan) : Option (List String × Grade) := do
  let [ev,ty] := p.axes | failure
  let (roles,q) ← p.clauses.findSome? (checkApp p ev ty)
  guard (p.clauses.any (leaf (literal roles)) && p.clauses.any (leaf (lambda roles)))
  return (roles,q)

variable {p : Plan} {ty : Axis} {roles : List String} {q : Grade}

private structure Model (p : Plan) (ty : Axis) (roles : List String) (q : Grade) : Prop where
  valid : Coverage.Schedule.accepts p = true
  evaluation : ∃ ev, p.axes = [ev,ty] ∧ ev.input = .var 3 ∧
    ev.domain = EvalScope.judgment roles (.var 0) (.var 1) ∧
    ∃ i j k, EvalScope.grammar p ev roles i j k = true
  typing : typingAxis p ty roles q = true
  order : p.order = 3
  lit : ∃ r ∈ p.clauses, leaf (literal roles) r = true
  lam : ∃ r ∈ p.clauses, leaf (lambda roles) r = true
  app : ∃ r ∈ p.clauses, ∃ first second third extra d,
    r.calls = [first,second,third] ∧
    typingModel p ty extra = some (roles,q) ∧ link roles first second third = some d ∧
    fits roles r first second third = true

private theorem checked (ok : Coverage.Schedule.accepts p = true)
    (recognized : recognize p = some (roles,q)) : ∃ ty, Model p ty roles q := by
  unfold recognize at recognized
  split at recognized
  · rename_i ev ty axes
    obtain ⟨⟨names,g⟩,found,rest⟩ := Option.bind_eq_some_iff.mp recognized
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨l,hl,lit,lam⟩,rfl,rfl⟩ := rest
    obtain ⟨r,mem,app⟩ := List.exists_of_findSome?_eq_some found
    unfold checkApp at app
    split at app
    · rename_i first second third calls
      obtain ⟨⟨_,_⟩,seen,rest⟩ := Option.bind_eq_some_iff.mp app
      simp [guard,Option.bind_eq_some_iff] at rest
      obtain ⟨shape,rfl,rfl⟩ := rest
      unfold inspect at seen
      obtain ⟨seed,_,seen⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨⟨_,_⟩,typing,seen⟩ := Option.bind_eq_some_iff.mp seen
      simp [guard,Option.bind_eq_some_iff] at seen
      obtain ⟨⟨valid,src,dst,evIndex⟩,_,⟨_,linked⟩,_,_,rfl,rfl⟩ := seen
      simp only [EvalScope.Model.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
      obtain ⟨grammar,_,input,domain,order,_⟩ := valid
      rw [src,dst] at domain
      rw [evIndex] at input
      exact ⟨ty,ok,⟨ev,axes,input,domain,_,_,_,grammar⟩,
        model_valid typing,order.symm.trans evIndex,
        ⟨l,hl,lit⟩,lam,r,mem,first,second,third,_,_,calls,typing,linked,shape⟩
    · contradiction
  · contradiction

-- There is one permitted kind of change, witnessed by an actual typed
-- substitution. Record both the protected columns and the usage check.
structure Step (p : Plan) (ty : Axis) (roles : List String) (table : List Raw)
    (q : Grade) (xs ys : Row) : Prop where
  witness : ∃ (a b : Tp) (f v : Term) (db : Of [a] f b) (dv : Of [] v a),
    Normal p ty roles table q db dv xs ∧ ys = normalizeTyping roles table db dv xs
  protectedCols : Transport p (interpret (symbols roles table)) xs ys
  live : Levels.exec [] (project q (interpret (symbols roles table)
    (Coverage.Schedule.part ys ty.input))) [] = some []

abbrev Derives (p : Plan) (ty : Axis) (roles : List String) (table : List Raw) (q : Grade) :=
  DerivesVia p (Step p ty roles table q)

def Live (q : Grade) {m a} (d : Of [] m a) :=
  q = .one → Levels.exec [] (project .one (proof d)) [] = some []

variable {table : List Raw} {m n f v w : Term} {a b : Tp}

private theorem atomic {rule : Row} {m v a} {e : Eval m v} {d : Of [] m a} {y : P}
    (model : Model p ty roles q)
    (ok : ∃ r ∈ p.clauses, leaf rule r = true)
    (s : Coverage.Sub) (inst : rule.map (act s) = row roles table e d ++ [y]) :
    Derives p ty roles table q (row roles table e d) y := by
  obtain ⟨r,mem,hit⟩ := ok
  obtain ⟨empty,matched⟩ := Bool.and_eq_true_iff.mp hit
  have none := List.isEmpty_iff.mp empty
  obtain ⟨t,eq⟩ := instanceOf matched s
  rw [inst,List.map_append,List.map_singleton] at eq
  have left := List.append_inj_left' eq (by simp)
  have right := List.singleton_inj.mp (List.append_inj_right' eq (by simp))
  rw [←left,←right]
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp model.valid).2 r mem
  exact .apply mem (Coverage.Schedule.parameters valid
    (by rw [request,left]; exact ScopedPremise.closed _ _ _ _) (by simp [none])) (by simp [none])

private theorem instantiated {r : Clause} {first second third : Call}
    (matched : fits roles r first second third = true) (table : List Raw)
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a) (db : Of [a] f b) (dv : Of [] v a)
    (dw : Of [] w b) :
    ∃ s, request s r.inputs = row roles table (.app e₁ e₂ e₃) (.app d₁ d₂) ∧
      request s first.inputs = row roles table e₁ d₁ ∧
      request s second.inputs = row roles table e₂ d₂ ∧
      request s third.inputs =
        [termCall roles table f v,quoteTm roles table w,quoteTp roles b,
          EvalScope.quoteEval roles table e₃,proofCall roles table db dv] ∧
      act s first.result = quoteOf roles table (.lam db) ∧
      act s second.result = quoteOf roles table dv ∧
      act s third.result = quoteOf roles table dw ∧
      act s r.result = quoteOf roles table dw := by
  let tm := quoteTm roles table
  let ev {m v} (e : Eval m v) := EvalScope.quoteEval roles table e
  let vals := assignment [tm m,box roles table (EvalScope.closure f),tm n,tm v,tm w,
    ev e₁,ev e₂,ev e₃,quoteTp roles a,quoteTp roles b,
    quoteOf roles table d₁,quoteOf roles table d₂,box roles table (.abs (.abs (proof db))),
    quoteOf roles table dv,quoteOf roles table dw]
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at matched
  obtain ⟨⟨h,i,j,k⟩,shape⟩ := matched
  obtain ⟨s,eq⟩ := instanceOf shape vals
  simp only [diagram,List.map_append] at eq
  change request s r.inputs ++ request s first.inputs ++ request s second.inputs ++
    request s third.inputs ++ _ =
    row roles table (.app e₁ e₂ e₃) (.app d₁ d₂) ++ row roles table e₁ d₁ ++
      row roles table e₂ d₂ ++ [termCall roles table f v,tm w,quoteTp roles b,ev e₃,
        proofCall roles table db dv] ++ [quoteOf roles table (.lam db),quoteOf roles table dv,
          quoteOf roles table dw,quoteOf roles table dw] at eq
  obtain ⟨args,out⟩ := List.append_inj eq (by simp [request,h,i,j,k,row])
  obtain ⟨rest,last⟩ := List.append_inj args (by simp [request,h,i,j,row])
  obtain ⟨both,arg⟩ := List.append_inj rest (by simp [request,h,i,row])
  obtain ⟨root,fn⟩ := List.append_inj both (by simp [request,h,row])
  exact ⟨s,root,fn,arg,last,by simpa using out⟩

private theorem apply_clause (model : Model p ty roles q)
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a) (db : Of [a] f b) (dv : Of [] v a)
    (dw : Of [] w b) (live : Live q (.app d₁ d₂))
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    (left : Derives p ty roles table q (row roles table e₁ d₁) (quoteOf roles table (.lam db)))
    (right : Derives p ty roles table q (row roles table e₂ d₂) (quoteOf roles table dv))
    (child : Derives p ty roles table q (row roles table e₃ (db.apply dv)) (quoteOf roles table dw)) :
    Derives p ty roles table q (row roles table (.app e₁ e₂ e₃) (.app d₁ d₂))
      (quoteOf roles table dw) := by
  obtain ⟨r,mem,first,second,third,_,_,calls,profile,shape,matched⟩ := model.app
  obtain ⟨s,root,fn,arg,last,fnOut,argOut,childOut,out⟩ :=
    instantiated matched table e₁ e₂ e₃ d₁ d₂ db dv dw
  have normal := third_typing (ks:=Coverage.Schedule.learn second.inputs) (s:=s) (t:=s)
    profile shape (fun i hi => List.mem_append_left _ hi) (fun _ _ => rfl)
    e₁ e₂ d₁ d₂ db dv live available fnOut (by rw [arg]; rfl) argOut
  have step : Step p ty roles table q (request s third.inputs)
      (normalizeTyping roles table db dv (request s third.inputs)) :=
    ⟨⟨_,_,_,_,db,dv,normal,rfl⟩, normal.transport model.order, normal.resources_after⟩
  have normalized : normalizeTyping roles table db dv (request s third.inputs) =
      row roles table e₃ (db.apply dv) := by rw [last]; rfl
  rw [normalized] at step
  rw [←root,←out]
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp model.valid).2 r mem
  apply DerivesVia.apply mem
  · apply Coverage.Schedule.parameters valid (by rw [root]; exact ScopedPremise.closed _ _ _ _)
    simp only [calls,List.forall_mem_cons,fnOut,argOut,childOut]
    exact ⟨closed_of _ _ _,closed_of _ _ _,closed_of _ _ _,by simp⟩
  · simp only [calls,List.forall_mem_cons,fn,arg,fnOut,argOut,childOut]
    exact ⟨left,right,.convert step child,by simp⟩

-- The induction hypothesis works in *every* table containing the required
-- terms. In an application the three children and any fresh closures made
-- by substitution therefore use a single numbering, even under nesting.
private theorem simulate (model : Model p ty roles q)
    {e : Eval m v} {d : Of [] m a} {out : Of [] v a} (h : Pres e d out) :
    ∃ required : List Raw, ∀ table : List Raw, (∀ x ∈ required, x ∈ table) →
      Live q d → Derives p ty roles table q (row roles table e d) (quoteOf roles table out) := by
  induction h with
  | @lit n =>
    refine ⟨[],fun table _ _ => ?_⟩
    exact atomic model model.lit (assignment [.symbol (2*n+1)]) rfl
  | @lam a f b db =>
    refine ⟨atomsOf (.lam db),fun table _ _ => ?_⟩
    exact atomic model model.lam (assignment [box roles table (EvalScope.closure f),
      quoteTp roles a,quoteTp roles b,box roles table (.abs (.abs (proof db)))]) rfl
  | @app m f e₁ a b d₁ db n v e₂ d₂ dv w e₃ dw _ _ _ left right last =>
    obtain ⟨l,ih₁⟩ := left
    obtain ⟨r,ih₂⟩ := right
    obtain ⟨z,ih₃⟩ := last
    refine ⟨l ++ r ++ z ++ premiseAtoms db dv,?_⟩
    intro table available live
    simp only [List.forall_mem_append] at available
    obtain ⟨⟨⟨hl,hr⟩,hz⟩,fields⟩ := available
    obtain ⟨one,two⟩ := live_children (q:=q) d₁ d₂ live
    have three : Live q (db.apply dv) :=
      fun linear => third_residual e₁ e₂ d₁ d₂ db dv (s:=[]) (by simp) (live linear)
    exact apply_clause model e₁ e₂ e₃ d₁ d₂ db dv dw live fields
      (ih₁ table hl one) (ih₂ table hr two) (ih₃ table hz three)

private theorem member (model : Model p ty roles q) (table : List Raw)
    (e : Eval m v) (d : Of [] m a) :
    Coverage.Schedule.Input p (row roles table e d) := by
  obtain ⟨ev,axes,input,domain,i,j,k,grammar⟩ := model.evaluation
  obtain ⟨r,mem,first,second,third,_,_,_,_,_,shape⟩ := model.app
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp model.valid).2 _ mem
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at shape
  simp only [Coverage.Schedule.valid,Bool.and_eq_true,beq_iff_eq] at valid
  refine ⟨shape.1.1.symm.trans valid.1.1.1,ScopedPremise.closed _ _ _ _,?_⟩
  rw [axes]
  intro axis h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [input,domain]
    exact EvalScope.canonical grammar table e
  · have typing := model.typing
    simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at typing
    rw [typing.1.1.1.2.2.2.1,typing.1.1.1.2.2.2.2.1]
    exact canonical_of model.typing table d

-- Supply a closed typing and evaluation. The checked clause family has
-- a derivation ending at the very answer returned by the typed schedule.
theorem certified {text} (ok : Coverage.Schedule.checkText text = some p)
    (recognized : recognize p = some (roles,q)) (e : Eval m v) (d : Of [] m a)
    (live : Live q d) :
    ∃ ty ∈ p.axes, typingAxis p ty roles q = true ∧ ∃ table, ∃ out : Of [] v a,
      Totality.run No.Stlc.Schedule.rules
        (No.Stlc.Schedule.rank (No.Stlc.Schedule.goal e d) + 1) (No.Stlc.Schedule.goal e d) =
        some out ∧
      Pres e d out ∧
      Coverage.Schedule.Input p (row roles table e d) ∧
      (∃ y : Coverage.Schedule.Result p (row roles table e d), y.val = quoteOf roles table out) ∧
      interpret (symbols roles table) (quoteOf roles table d) = proof d ∧
      Derives p ty roles table q (row roles table e d) (quoteOf roles table out) ∧
      interpret (symbols roles table) (quoteOf roles table out) = proof out ∧
      Levels.exec [] (project q (proof out)) [] = some [] := by
  simp [Coverage.Schedule.checkText,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨ty,model⟩ := checked ok.2 recognized
  obtain ⟨out,ran,post⟩ := No.Stlc.Schedule.complete (No.Stlc.Schedule.goal e d)
  change Of [] v a at out
  have h : Pres e d out := post
  obtain ⟨support,ih⟩ := simulate model h
  let table := support ++ EvalScope.atomsEval e ++ atomsOf d ++ atomsOf out
  have typing := model.typing
  simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at typing
  obtain ⟨names,_,allowed,_⟩ := typing.1.1.1
  obtain ⟨ev,axes,_⟩ := model.evaluation
  have answer : Coverage.Schedule.Compatible p (Coverage.Schedule.target p (row roles table e d))
      (quoteOf roles table out) := by
    rw [Coverage.Schedule.target,output_schema model.typing]
    exact compatible model.typing (canonical_of model.typing table out)
  refine ⟨ty,by simp [axes],model.typing,table,out,ran,h,member model table e d,
    ⟨⟨_,closed_of _ _ _,answer⟩,rfl⟩,interpret_of names _ (fun i hi => by simp [table,hi]),
    ih table (fun x hx => by simp [table,hx]) live,
    interpret_of names _ (fun i hi => List.mem_append_right _ hi),?_⟩
  cases q with
  | zero => contradiction
  | many => exact (represents out).unlimited
  | one =>
    have entry := live rfl
    rw [project_ok] at entry ⊢
    obtain ⟨value,_,pres,residual⟩ := verified e d (s:=[]) (by simp) entry
    have := Pres.functional h pres
    subst value
    exact residual

#print axioms certified

end No.Stlc.Hoas.Normalized

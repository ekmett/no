import EvalScope
import HoasPremise

/- The evaluation and typing interpretations must use the same role
   assignment, the same ground dictionary and the same continuation.
   This is a bridge for the canonical application clause, not a global
   normalization procedure for arbitrary LF declarations. -/
namespace No.Stlc.Hoas.ScopedPremise
open No.Core No.Coverage
open No.Coverage.Schedule (Plan Clause Call request learn Input Closed Follows)
open No.Kernel (Grade)
open EvalScope (Model Args quoteEval atomsEval closed_eval)

-- These numbers are the formal columns of one semantic application,
-- independent of constructor and clause levels in the input plan.
def template (roles : List String) : Row :=
  let m := P.var 0
  let f := P.var 1
  let n := P.var 2
  let v := P.var 3
  let w := P.var 4
  let e₁ := P.var 5
  let e₂ := P.var 6
  let e₃ := P.var 7
  let a := P.var 8
  let b := P.var 9
  let d₁ := P.var 10
  let d₂ := P.var 11
  let eval := EvalScope.branch roles ⟨m,f,n,v,w,e₁,e₂,e₃⟩
  let ofApp := [m,a,b,n,d₁,d₂].foldl P.app (rigid roles "ofApp")
  let arr := P.app (.app (rigid roles "arr") a) b
  [EvalScope.application roles m n,w,b,eval.1,ofApp] ++
    [m,EvalScope.abstraction roles f,arr,e₁,d₁] ++ [n,v,a,e₂,d₂]

-- Demand a single simultaneous instance covering all three spines.
private def binds (roles : List String) (r : Clause) (first second : Call) : Bool :=
  r.inputs.length == 5 && first.inputs.length == 5 && second.inputs.length == 5 &&
  (learn second.inputs).all (learn r.inputs).contains &&
  validate ⟨template roles,[],[r.inputs ++ first.inputs ++ second.inputs]⟩

def row (roles : List String) (table : List Raw) {dest Γ m v a}
    (e : EvalAt dest m v) (d : Of Γ m a) : Row :=
  [quoteTm roles table m,quoteTm roles table v,quoteTp roles a,
    quoteEval roles table e,quoteOf roles table d]

variable {p : Plan} {r : Clause} {first second third : Call} {roles : List String}
    {m n f v w : Term} {a b : Tp} {table : List Raw}

theorem closed (roles table) {dest Γ m v a} (e : EvalAt dest m v) (d : Of Γ m a) :
    ∀ x ∈ row roles table e d, Closed x := by
  simp only [row,List.forall_mem_cons]
  exact ⟨closed_tm _ _ _,closed_tm _ _ _,closed_tp _ _,closed_eval _ _ _,closed_of _ _ _,by simp⟩

private theorem simultaneous (ok : binds roles r first second = true) (table : List Raw)
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a) :
    ∃ s, request s r.inputs = row roles table (.app e₁ e₂ e₃) (.app d₁ d₂) ∧
      request s first.inputs = row roles table e₁ d₁ ∧
      request s second.inputs = row roles table e₂ d₂ := by
  let tm := quoteTm roles table
  let vals := assignment [tm m,box roles table (EvalScope.closure f),tm n,tm v,tm w,
      quoteEval roles table e₁,quoteEval roles table e₂,quoteEval roles table e₃,
      quoteTp roles a,quoteTp roles b,quoteOf roles table d₁,quoteOf roles table d₂]
  simp only [binds,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨root,len⟩,_⟩,_⟩,accepted⟩ := ok
  obtain ⟨xs,hit,s,aligned⟩ := all_cases (s:=vals) accepted .nil (by simp [Satisfies])
  obtain rfl := List.mem_singleton.mp hit
  simp only [List.map_append] at aligned
  change request s r.inputs ++ request s first.inputs ++ request s second.inputs =
    row roles table (.app e₁ e₂ e₃) (.app d₁ d₂) ++ row roles table e₁ d₁ ++
      row roles table e₂ d₂ at aligned
  obtain ⟨both,last⟩ := List.append_inj aligned (by simp [row,request,len,root])
  obtain ⟨parent,first⟩ := List.append_inj both (by simp [row,request,root])
  exact ⟨s,parent,first,last⟩


variable {ev ty : Axis} {q : Kernel.Grade}

def inspect (p : Plan) (ev ty : Axis) (r : Clause) (first second third : Call) :
    Option (List String × Grade) := do
  let seed ← EvalScope.model p ev
  let (labels,g) ← typingModel p ty seed.labels
  let d := { seed with labels }
  guard (d.valid p ev && decide (d.source = 0 ∧ d.target = 1 ∧ d.evidence = 3))
  let _ ← EvalScope.locate d r third
  let _ ← link labels first second third
  guard (binds labels r first second)
  guard (third.inputs[2]? = r.inputs[2]?)
  return (labels,g)

-- The complete parent row fixes the source and evidence before either
-- recursive answer. Subsequent matches preserve both.
private theorem childPositions {d : Model} {x s t}
    (site : EvalScope.linked d r third x = true)
    (cols : d.source = 0 ∧ d.target = 1 ∧ d.evidence = 3)
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a)
    (parent : request s r.inputs = row d.labels table (.app e₁ e₂ e₃) (.app d₁ d₂))
    (fixed : Coverage.Schedule.Agree s t (learn r.inputs)) :
    (request t third.inputs)[1]? = some (quoteTm d.labels table w) ∧
    (request t third.inputs)[3]? = some (quoteEval d.labels table e₃) := by
  have root : d.view (request t r.inputs) =
      some (EvalScope.branch d.labels (EvalScope.values d.labels table e₁ e₂ e₃)) := by
    rw [Coverage.Schedule.request_eq fixed,parent]
    simp only [Model.view,cols.1,cols.2.1,cols.2.2]
    rfl
  have evidence := (EvalScope.view_at
    (EvalScope.child site (EvalScope.bound_values site root)).2).2
  rw [cols.2.1,cols.2.2] at evidence
  exact evidence

private theorem input {t d}
    (valid : EvalScope.grammar p ev roles i j k = true)
    (shape : link roles first second third = some d)
    (axes : p.axes = [ev,ty]) (arity : p.inputs.length = 5)
    (evIndex : ev.input = .var 3 ∧
      ev.domain = EvalScope.judgment roles (.var 0) (.var 1))
    (e₃ : Eval (subst v f) w) (db : Of [a] f b) (dv : Of [] v a)
    (dst : (request t third.inputs)[1]? = some (quoteTm roles table w))
    (cod : (request t third.inputs)[2]? = some (quoteTp roles b))
    (proof : (request t third.inputs)[3]? = some (quoteEval roles table e₃))
    (normal : Normal p ty roles table q db dv (request t third.inputs)) :
    Input p (normalizeTyping roles table db dv (request t third.inputs)) := by
  have answer := normal.indexed
  have eq : normalizeTyping roles table db dv (request t third.inputs) =
      row roles table e₃ (db.apply dv) := by
    rw [(linked shape).1] at dst cod proof ⊢
    simp [Fields.row,request] at dst cod proof
    simp [normalizeTyping,Fields.row,request,row,dst,cod,proof]
  rw [eq] at answer ⊢
  refine ⟨by rw [arity]; rfl,closed _ _ _ _,?_⟩
  rw [axes]
  intro axis h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · rw [evIndex.1,evIndex.2]
    exact EvalScope.canonical valid table e₃ (e₃.closed (db.apply dv))
  · exact answer


-- One dictionary for both axes. It contains the original proofs, the
-- returned proof bodies and all new fields made by instantiation.
def Enters (p : Plan) (ty : Axis) (roles : List String) (q : Grade)
    (r : Clause) (first second third : Call)
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a) (db : Of [a] f b) (dv : Of [] v a) :=
  let table := atomsEval (.app e₁ e₂ e₃) ++ atomsOf (.app d₁ d₂) ++ premiseAtoms db dv
  ∃ s tree t,
    request s r.inputs = row roles table (.app e₁ e₂ e₃) (.app d₁ d₂) ∧
    request s first.inputs = row roles table e₁ d₁ ∧
    request s second.inputs = row roles table e₂ d₂ ∧
    Follows p r (request s r.inputs) (learn r.inputs) [first,second,third] s tree ∧
    Reached p tree t first second third s (quoteOf roles table (.lam db)) (quoteOf roles table dv) ∧
    Normal p ty roles table q db dv (request t third.inputs) ∧
    Input p (normalizeTyping roles table db dv (request t third.inputs))

theorem enters (localOk : Coverage.Schedule.accepts p = true) (mem : r ∈ p.clauses)
    (axes : p.axes = [ev,ty]) (calls : r.calls = [first,second,third])
    (ok : inspect p ev ty r first second third = some (roles,q))
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a) (db : Of [a] f b) (dv : Of [] v a)
    (live : q = .one → Levels.exec [] (project .one (proof (.app d₁ d₂))) [] = some []) :
    Enters p ty roles q r first second third e₁ e₂ e₃ d₁ d₂ db dv := by
  unfold inspect at ok
  obtain ⟨seed,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨labels,g⟩,model,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [Option.bind_eq_some_iff,guard] at ok
  obtain ⟨⟨valid,cols⟩,⟨x,hit⟩,⟨d,shape⟩,ready,index,rfl,rfl⟩ := ok
  let table := atomsEval (.app e₁ e₂ e₃) ++ atomsOf (.app d₁ d₂) ++ premiseAtoms db dv
  obtain ⟨s,parent,fn,arg⟩ := simultaneous ready table e₁ e₂ e₃ d₁ d₂
  have site := EvalScope.located hit
  have rules := List.all_eq_true.mp (Bool.and_eq_true_iff.mp localOk).2 _ mem
  simp only [binds,Bool.and_eq_true,List.all_eq_true,List.contains_iff,beq_iff_eq] at ready
  obtain ⟨⟨⟨⟨arity,_⟩,_⟩,early⟩,_⟩ := ready
  simp only [Coverage.Schedule.valid,Bool.and_eq_true,beq_iff_eq] at rules
  obtain ⟨tree,trace,_,_⟩ := Coverage.Schedule.selected (t:=s) localOk mem (by
    rw [parent]
    exact closed _ _ _ _)
  rw [calls] at trace
  have available (x) (h : x ∈ premiseAtoms db dv) : x ∈ table := List.mem_append_right _ h
  have schema := output_schema (model_valid model)
  obtain ⟨t,fixed,normal,reached⟩ := follows_normal model shape trace early e₁ e₂ d₁ d₂ db dv
    live available (by rw [fn,Coverage.Schedule.target,schema]; rfl)
      (by rw [arg,Coverage.Schedule.target,schema]; rfl)
  refine ⟨s,tree,t,parent,fn,arg,trace,reached,normal,?_⟩
  obtain ⟨dst,evidence⟩ := childPositions site cols e₁ e₂ e₃ d₁ d₂ parent fixed
  have cod : (request t third.inputs)[2]? = some (quoteTp labels b) := by
    have root := (Coverage.Schedule.request_eq fixed).trans parent
    rw [request,List.getElem?_map,index,← List.getElem?_map]
    rw [show r.inputs.map (act t) = _ from root]
    rfl
  simp only [Model.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨grammar,_,argIndex,domain,_⟩ := valid
  rw [cols.2.2] at argIndex
  rw [cols.1,cols.2.1] at domain
  exact input grammar shape axes (rules.1.1.1.symm.trans arity) ⟨argIndex,domain⟩
    e₃ db dv dst cod evidence normal


-- Choose the two answers using the typed interpreter on the actual
-- subderivations. The application closure and its argument therefore
-- require no free choice of interpretations or of return witnesses.
theorem scheduled {text : String} (accepted : Coverage.Schedule.checkText text = some p)
    (mem : r ∈ p.clauses) (axes : p.axes = [ev,ty]) (calls : r.calls = [first,second,third])
    (ok : inspect p ev ty r first second third = some (roles,q))
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a)
    (live : q = .one → Levels.exec [] (project .one (proof (.app d₁ d₂))) [] = some []) :
    let fuel := No.Stlc.Schedule.rank (No.Stlc.Schedule.goal (.app e₁ e₂ e₃) (.app d₁ d₂))
    ∃ db : Of [a] f b, ∃ dv : Of [] v a,
      Totality.run No.Stlc.Schedule.rules fuel (No.Stlc.Schedule.goal e₁ d₁) = some (.lam db) ∧
      Totality.run No.Stlc.Schedule.rules fuel (No.Stlc.Schedule.goal e₂ d₂) = some dv ∧
      Enters p ty roles q r first second third e₁ e₂ e₃ d₁ d₂ db dv := by
  simp [Coverage.Schedule.checkText,Option.bind_eq_some_iff,guard] at accepted
  obtain ⟨db,dv,_,fn,arg,_⟩ := Hoas.scheduled e₁ e₂ e₃ d₁ d₂
  exact ⟨db,dv,fn,arg,enters accepted.2 mem axes calls ok e₁ e₂ e₃ d₁ d₂ db dv live⟩

#print axioms enters
#print axioms scheduled

-- Interpretations explain local obligations only. Recursive acceptance
-- still requires the separate, unconditional field inheritance proof.
def explain (p : Plan) (r : Clause) (c : Call) (axis : Axis) : Option String := do
  let [ev,ty] := p.axes | failure
  let [first,second,third] := r.calls | failure
  guard (c.position = third.position)
  let site := s!"{r.name} premise {third.position}"
  if axis.input = ev.input then
    let semantics ← EvalScope.model p ev
    let _ ← EvalScope.locate semantics r third
    return site ++ " index normalization conditional on canonical evaluation"
  guard (axis.input = ty.input)
  let (_,q) ← inspect p ev ty r first second third
  let grade := if q = .one then "1" else "w"
  let condition := if q = .one then "canonical typing and linear usage" else "canonical typing"
  return site ++ s!" substitution under grade {grade} with arguments [0,{grade}] conditional on {condition}"

end No.Stlc.Hoas.ScopedPremise

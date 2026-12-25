import HoasTyping

/- Normalize the two computed columns of the third presApp request.
   The first two answers and the argument value must be the actual
   quotations of canonical STLC derivations. A projected constructor
   match alone does not provide those witnesses. -/
namespace No.Stlc.Hoas
open No.Core No.Coverage
open No.Coverage.Schedule (Canonical part Plan Call learn observed request Agree)

variable {roles : List String} {table : List Raw} {Γ : Context} {f v : Term} {a b : Tp}
  {first second third : Call} {d : Fields} {ks : List Nat} {s t : Coverage.Sub}

def termCall (roles : List String) (table : List Raw) (f v : Term) :=
  P.app (box roles table (.abs (encode (liftIndex object) f))) (quoteTm roles table v)

def proofCall (roles : List String) (table : List Raw)
    (db : Of (a::Γ) f b) (dv : Of Γ v a) :=
  P.app (.app (box roles table (.abs (.abs (proof db)))) (quoteTm roles table v))
    (quoteOf roles table dv)

-- Recover the function, body and result type by inverting the first
-- answer. The term and evidence arguments must come from the second
-- request and answer. Both answers use the same table.
theorem actual_request (shape : link roles first second third = some d)
    (known : ∀ i ∈ learn second.inputs, i ∈ observed ks first.result)
    (stable : Agree s t (observed ks first.result))
    (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (fn : act s first.result = quoteOf roles table (.lam db))
    (value : (request s second.inputs)[1]? = some (quoteTm roles table v))
    (arg : act t second.result = quoteOf roles table dv) :
    request t third.inputs = [termCall roles table f v,act t d.target,quoteTp roles b,
      act t d.evaluation,proofCall roles table db dv] := by
  rw [← Coverage.Schedule.agree (s:=s) (t:=t) (x:=first.result)
    (fun i hi => stable i (List.mem_append_right _ hi))] at fn
  rw [← Coverage.Schedule.request_eq (s:=s) (t:=t) (xs:=second.inputs)
    (fun i hi => stable i (known i hi))] at value
  have fields := (linked shape).1
  rw [fields]
  unfold link at shape
  split at shape
  · rename_i _ hit inputs result _
    dsimp only at shape
    split at shape
    · rename_i checked
      obtain rfl := Option.some.inj shape
      simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      simp only [hit,act,quoteOf,P.app.injEq] at fn
      simp only [inputs,request,List.map_cons,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.some.injEq,act] at value
      rw [result,act] at arg
      simp only [Fields.row,request,List.map_cons,List.map_nil,act,termCall,proofCall]
      rw [fn.1.1.2,fn.2,value,arg,checked.2.2.1,fn.1.2]
    · contradiction
  · contradiction

def premiseAtoms (db : Of (a::Γ) f b) (dv : Of Γ v a) :=
  atomsOf (.lam db) ++ atomsTm v ++ atomsOf dv ++
    atomsTm (subst v f) ++ atomsOf (db.apply dv)

theorem interpret_calls (ok : validNames roles = true) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table) :
    let read := interpret (symbols roles table)
    read (termCall roles table f v) = encode object (subst v f) ∧
    read (proofCall roles table db dv) = proof (db.apply dv) ∧
    read (quoteTm roles table (subst v f)) = encode object (subst v f) ∧
    read (quoteOf roles table (db.apply dv)) = proof (db.apply dv) := by
  simp only [premiseAtoms,List.forall_mem_append] at available
  obtain ⟨⟨⟨⟨fn,value⟩,arg⟩,src⟩,out⟩ := available
  refine ⟨?_,?_,interpret_tm ok _ src,interpret_of ok _ out⟩
  · rw [termCall,interpret,interpret_box (fn _ (by simp [atomsOf])),interpret_tm ok _ value,beta_index]
    rfl
  · rw [proofCall,interpret,interpret,interpret_box (fn _ (by simp [atomsOf])),
      interpret_tm ok _ value,interpret_of ok _ arg,proof_apply]
    rfl

def normalizeTyping (roles : List String) (table : List Raw)
    (db : Of (a::Γ) f b) (dv : Of Γ v a) (xs : Row) :=
  (xs.set 0 (quoteTm roles table (subst v f))).set 4 (quoteOf roles table (db.apply dv))

-- Normalize by quotation of typed witnesses. Only the two computed
-- columns change. Constructor membership belongs to the normalized
-- proof, not to an application headed by a table reference.
structure Normal (p : Plan) (axis : Axis) (roles : List String) (table : List Raw)
    (q : Kernel.Grade) (db : Of [a] f b) (dv : Of [] v a) (xs : Row) : Prop where
  term : interpret (symbols roles table) (part xs (.var 0)) = encode object (subst v f)
  typing : interpret (symbols roles table) (part xs axis.input) = proof (db.apply dv)
  term_eq : interpret (symbols roles table) (part xs (.var 0)) =
    interpret (symbols roles table) (part (normalizeTyping roles table db dv xs) (.var 0))
  typing_eq : interpret (symbols roles table) (part xs axis.input) =
    interpret (symbols roles table) (part (normalizeTyping roles table db dv xs) axis.input)
  indexed : Canonical p axis (part (normalizeTyping roles table db dv xs) axis.input)
    (part (normalizeTyping roles table db dv xs) axis.domain)
  resources : Levels.exec [] (project q (interpret (symbols roles table) (part xs axis.input))) [] =
    some []

theorem third_typing {p axis extra q}
    (model : typingModel p axis extra = some (roles,q))
    (shape : link roles first second third = some d)
    (known : ∀ i ∈ learn second.inputs, i ∈ observed ks first.result)
    (stable : Agree s t (observed ks first.result))
    {m n} (e₁ : Eval m (.lam f)) (e₂ : Eval n v)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a) (db : Of [a] f b) (dv : Of [] v a)
    (live : q = .one → Levels.exec [] (project .one (proof (.app d₁ d₂))) [] = some [])
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    (fn : act s first.result = quoteOf roles table (.lam db))
    (value : (request s second.inputs)[1]? = some (quoteTm roles table v))
    (arg : act t second.result = quoteOf roles table dv) :
    Normal p axis roles table q db dv (request t third.inputs) := by
  have valid := model_valid model
  have facts := valid
  simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at facts
  obtain ⟨names,_,allowed,input,domain,_⟩ := facts.1.1.1
  obtain ⟨term,typing,source,result⟩ := interpret_calls names db dv available
  have live' : Levels.exec [] (project q (proof (db.apply dv))) [] = some [] := by
    cases q with
    | zero => contradiction
    | many => exact (represents (db.apply dv)).unlimited
    | one => exact third_residual e₁ e₂ d₁ d₂ db dv (s:=[]) (by simp) (live rfl)
  rw [actual_request shape known stable db dv fn value arg]
  constructor
  · exact term
  · rw [input]; exact typing
  · exact term.trans source.symm
  · rw [input]; exact typing.trans result.symm
  · rw [input,domain]
    exact canonical_of valid table (db.apply dv)
  · rw [input]
    change Levels.exec [] (project q (interpret (symbols roles table) (proofCall roles table db dv)))
      [] = some []
    rw [typing]
    exact live'

open No.Coverage.Schedule (Follows Result target)

def Reached (p : Plan) {root} (tree : Totality.Body (Result p) root) (t : Coverage.Sub)
    (first second third : Call) (s : Coverage.Sub) (fn arg : P) :=
  ∃ k₁, tree = .call (request s first.inputs) k₁ ∧
    ∃ y₁ : Result p (request s first.inputs), ∃ u k₂,
      y₁.val = fn ∧ act u first.result = fn ∧ k₁ y₁ = .call (request u second.inputs) k₂ ∧
      ∃ y₂ : Result p (request u second.inputs), ∃ k₃,
        y₂.val = arg ∧ act t second.result = arg ∧ k₂ y₂ = .call (request t third.inputs) k₃

private def result {p axis q xs} (valid : typingAxis p axis roles q = true)
    {m a} (d : Of [] m a)
    (ty : target p xs = ofType roles (quoteTm roles table m) (quoteTp roles a)) : Result p xs :=
  ⟨quoteOf roles table d,closed_of _ _ _,by rw [ty]; exact compatible valid (canonical_of valid _ _)⟩

private theorem second_value {p axis q} (valid : typingAxis p axis roles q = true)
    (shape : link roles first second third = some d) {term ty}
    (index : target p (request s second.inputs) = ofType roles term ty) :
    (request s second.inputs)[1]? = some term := by
  have bound : 1 < (request s second.inputs).length := by
    unfold link at shape
    split at shape
    · rename_i _ _ fields _ _
      simp [request,fields]
    · contradiction
  rw [target,output_schema valid] at index
  simp only [ofType,act,P.app.injEq,assignment,List.getElem?_eq_getElem bound,
    Option.getD_some] at index
  rw [List.getElem?_eq_getElem bound,index.1.2]

-- The two returned proofs are actual members of the projected result
-- families. Following those answers constructs the third request and
-- preserves every binding that was known at entry to the clause.
theorem follows_normal {p axis extra q r root tree}
    (model : typingModel p axis extra = some (roles,q))
    (shape : link roles first second third = some d)
    (trace : Follows p r root ks [first,second,third] s tree)
    (early : ∀ i ∈ learn second.inputs, i ∈ ks)
    {m n} (e₁ : Eval m (.lam f)) (e₂ : Eval n v)
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a) (db : Of [a] f b) (dv : Of [] v a)
    (live : q = .one → Levels.exec [] (project .one (proof (.app d₁ d₂))) [] = some [])
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    (fn : target p (request s first.inputs) =
      ofType roles (quoteTm roles table (.lam f)) (quoteTp roles (.arr a b)))
    (arg : target p (request s second.inputs) =
      ofType roles (quoteTm roles table v) (quoteTp roles a)) :
    ∃ t, Agree s t ks ∧ Normal p axis roles table q db dv (request t third.inputs) ∧
      Reached p tree t first second third s (quoteOf roles table (.lam db)) (quoteOf roles table dv) := by
  have valid := model_valid model
  obtain ⟨k₁,rfl,_,next₁⟩ := next_call trace
  let y₁ := result valid (.lam db) fn
  obtain ⟨u,fixed,firstHit,trace₂⟩ := next₁ y₁
  obtain ⟨k₂,step₂,known,next₂⟩ := next_call trace₂
  have same : request u second.inputs = request s second.inputs :=
    Coverage.Schedule.request_eq (fun i hi => fixed i (early i hi))
  rw [← same] at arg
  let y₂ := result valid dv arg
  obtain ⟨t,stable,secondHit,trace₃⟩ := next₂ y₂
  obtain ⟨k₃,step₃,_⟩ := next_call trace₃
  exact ⟨t,fun i hi => (stable i (List.mem_append_left _ hi)).trans (fixed i hi),
    third_typing model shape known stable e₁ e₂ d₁ d₂ db dv live available firstHit
      (second_value valid shape arg) secondHit,
    k₁,rfl,y₁,u,k₂,rfl,firstHit,step₂,y₂,k₃,rfl,secondHit,step₃⟩

-- Discharge the live field check using the parent's own usage, before
-- the proof is applied to its arguments. The linear and unrestricted
-- signatures differ even though they have the same application spine.
theorem recorded_usage {p axis extra q}
    (model : typingModel p axis extra = some (roles,q))
    {m n} (e₁ : Eval m (.lam f)) (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a)
    (db : Of [a] f b)
    (live : q = .one → Levels.exec [] (project .one (proof (.app d₁ d₂))) [] = some []) :
    ∃ c ∈ axis.choices, ∃ field ∈ p.fields, hypothetical roles q c field = true ∧
      Levels.exec [] (fieldTrace field (project q (proof db))) [] = some [] ∧
      (q = .one → uses f 0 = 1) := by
  have valid := model_valid model
  obtain ⟨c,mem,field,hit,h⟩ := binding valid
  refine ⟨c,mem,field,hit,h,?_⟩
  cases q with
  | zero =>
    simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact (valid.1.1.1.2.2.1 rfl).elim
  | many => exact ⟨many_binding h db,by intro bad; contradiction⟩
  | one =>
    have ok := live rfl
    change Levels.exec (blocks .one []) _ (liveSet [] []) = some [] at ok
    rw [project_ok,residual _ (by simp)] at ok
    obtain ⟨_,used,_⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨mid,first,_⟩ := Option.bind_eq_some_iff.mp used
    have empty : mid = [] := List.eq_nil_of_length_eq_zero (Levels.length_run first)
    subst mid
    have before := preserve_residual e₁ d₁ (.lam db) (s:=[]) (r:=[])
      (by rw [d₁.actions_eq]; exact first)
    rw [Of.actions_eq] at before
    have checked : Levels.exec (blocks .one []) (fieldTrace field (project .one (proof db)))
        (liveSet [] []) = some [] := by
      rw [lambda_trace h,project_ok,residual _ (by simp),before]
      rfl
    exact ⟨checked,fun _ => linear_binding h db (s:=[]) (by simp) checked⟩

#print axioms recorded_usage
#print axioms actual_request
#print axioms interpret_calls
#print axioms third_typing
#print axioms follows_normal
end No.Stlc.Hoas

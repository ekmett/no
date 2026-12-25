import HoasTyping

/- Normalize the two computed columns of the third presApp request.
   The first two answers and the argument value must be the actual
   quotations of canonical STLC derivations. A projected constructor
   match alone does not provide those witnesses. -/
namespace No.Stlc.Hoas
open No.Core No.Coverage
open No.Coverage.Schedule (Canonical CanonicalAt part Plan Call learn observed request Agree Rewrite Transport)

variable {gs : Grades} {roles : List String} {table : List Raw} {Γ : Context} {f v : Term} {a b : Tp}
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

-- Substitution is independent of the call layout. The two interpreted
-- spine heads may be at arbitrary distinct positions in an open request.
theorem normalize_at (ok : validNames roles = true) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    {xs : Row} {i j : Nat} (different : i ≠ j)
    (termAt : xs[i]? = some (termCall roles table f v))
    (proofAt : xs[j]? = some (proofCall roles table db dv)) :
    let read := interpret (symbols roles table)
    Rewrite read [i,j] xs
      ((xs.set i (quoteTm roles table (subst v f))).set j (quoteOf roles table (db.apply dv))) ∧
    read (part xs (.var i)) = encode object (subst v f) ∧
    read (part xs (.var j)) = proof (db.apply dv) := by
  obtain ⟨term,typing,source,result⟩ := interpret_calls ok db dv available
  have left := Rewrite.set termAt (term.trans source.symm)
  have right := Rewrite.set
    ((List.getElem?_set_ne (a:=quoteTm roles table (subst v f)) different).trans proofAt)
    (typing.trans result.symm)
  refine ⟨left.trans right,?_,?_⟩
  · simpa only [part,act,assignment,termAt,Option.getD_some] using term
  · simpa only [part,act,assignment,proofAt,Option.getD_some] using typing

def normalizeTyping (roles : List String) (table : List Raw)
    (db : Of (a::Γ) f b) (dv : Of Γ v a) (xs : Row) :=
  (xs.set 0 (quoteTm roles table (subst v f))).set 4 (quoteOf roles table (db.apply dv))

theorem interpret_app (symbols : Nat → Raw) :
    Coverage.Schedule.Compositional (interpret symbols) := by
  intro f g x y fn arg
  rw [interpret,interpret,fn,arg]

-- Normalize by quotation of typed witnesses. Only the two computed
-- columns change. Constructor membership belongs to the normalized
-- proof, not to an application headed by a table reference.
structure NormalAt (p : Plan) (axis : Axis) (roles : List String) (table : List Raw)
    (q : Kernel.Grade) (gs : Grades) (db : Of (a::Γ) f b) (dv : Of Γ v a) (xs : Row)
    (bits : Usage.Env) (rest : Levels.Levels) (given : P → P → Prop := fun _ _ => False) : Prop where
  term : interpret (symbols roles table) (part xs (.var 0)) = encode object (subst v f)
  typing : interpret (symbols roles table) (part xs axis.input) = proof (db.apply dv)
  columns : Rewrite (interpret (symbols roles table)) [0,4] xs
    (normalizeTyping roles table db dv xs)
  output : p.output = ofType roles (.var 1) (.var 2)
  indexed : CanonicalAt p axis given (part (normalizeTyping roles table db dv xs) axis.input)
    (part (normalizeTyping roles table db dv xs) axis.domain)
  allowed : q ≠ .zero
  live : LiveAt q gs (db.apply dv) bits rest

namespace NormalAt

variable {p : Plan} {axis : Axis} {q : Kernel.Grade} {xs : Row}
  {db : Of (a::Γ) f b} {dv : Of Γ v a} {bits : Usage.Env} {rest : Levels.Levels}
  {given : P → P → Prop} (h : NormalAt p axis roles table q gs db dv xs bits rest given)

include h

theorem term_eq :
    interpret (symbols roles table) (part xs (.var 0)) =
    interpret (symbols roles table) (part (normalizeTyping roles table db dv xs) (.var 0)) :=
  h.columns.part_eq (interpret_app _) _

theorem typing_eq :
    interpret (symbols roles table) (part xs axis.input) =
    interpret (symbols roles table) (part (normalizeTyping roles table db dv xs) axis.input) :=
  h.columns.part_eq (interpret_app _) _

-- A field may observe an application built from several columns.
-- Preserve the whole residual function at every argument grade.
theorem field_usage (field : Coverage.Schedule.Field) (e : P)
    (grade : Kernel.Grade) (gs : List Kernel.Grade) :
    let read := interpret (symbols roles table)
    Levels.exec gs (field.trace (project grade (read (part xs e)))) =
    Levels.exec gs (field.trace (project grade
      (read (part (normalizeTyping roles table db dv xs) e)))) :=
  h.columns.exec (interpret_app _) e (field.trace ∘ project grade) gs

theorem retained {i : Nat} (inside : gs[i]? = some .one) :
    (layout gs).length - 1 - 2*i ∈ rest ↔
      bits[index gs i]? = some true ∧ uses (subst v f) i = 0 := by
  exact LiveAt.retained h.allowed h.live inside

theorem resources :
    Levels.exec (layout gs) (project q (interpret (symbols roles table) (part xs axis.input)))
      (initial gs bits) = some rest := by
  rw [h.typing]
  exact LiveAt.exec h.allowed h.live

theorem resources_after :
    Levels.exec (layout gs) (project q (interpret (symbols roles table)
      (part (normalizeTyping roles table db dv xs) axis.input)))
      (initial gs bits) = some rest := by
  rw [← h.columns.exec (interpret_app _) axis.input (project q),h.resources]

theorem transport (order : p.order = 3) :
    Transport p (interpret (symbols roles table)) xs (normalizeTyping roles table db dv xs) :=
  ⟨_,h.columns,by simp [order,h.output,ofType,rigid,Coverage.Schedule.vars]⟩

end NormalAt

-- Retain the empty-world interface for the earlier local theorem.
abbrev Normal (p : Plan) (axis : Axis) (roles : List String) (table : List Raw)
    (q : Kernel.Grade) (db : Of [a] f b) (dv : Of [] v a) (xs : Row) :=
  NormalAt p axis roles table q [] db dv xs [] []

namespace Normal
export NormalAt (term_eq typing_eq field_usage)

theorem transport {p axis q xs} {db : Of [a] f b} {dv : Of [] v a}
    (h : Normal p axis roles table q db dv xs) (order : p.order = 3) :
    Transport p (interpret (symbols roles table)) xs (normalizeTyping roles table db dv xs) :=
  NormalAt.transport h order

theorem resources_after {p axis q xs} {db : Of [a] f b} {dv : Of [] v a}
    (h : Normal p axis roles table q db dv xs) :
    Levels.exec [] (project q (interpret (symbols roles table)
      (part (normalizeTyping roles table db dv xs) axis.input))) [] = some [] := by
  exact NormalAt.resources_after h

end Normal

theorem live_children {q : Kernel.Grade} {m n a b}
    (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a)
    (live : q = .one → Levels.exec [] (project .one (proof (.app d₁ d₂))) [] = some []) :
    (q = .one → Levels.exec [] (project .one (proof d₁)) [] = some []) ∧
    (q = .one → Levels.exec [] (project .one (proof d₂)) [] = some []) := by
  have start : LiveAt q [] (.app d₁ d₂) [] [] := LiveAt.closed live
  obtain ⟨mid,left,right⟩ := live_children_at d₁ d₂ start
  have empty : mid = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero right.bound)
  subst mid
  exact ⟨left.linear,right.linear⟩

theorem third_from {p axis extra q bits rest dest} {given : P → P → Prop}
    (fixed : Stable gs dest)
    (model : typingModel p axis extra = some (roles,q))
    (shape : link roles first second third = some d)
    (known : ∀ i ∈ learn second.inputs, i ∈ observed ks first.result)
    (stable : Agree s t (observed ks first.result))
    {m n} (e₁ : EvalAt dest m (.lam f)) (e₂ : EvalAt dest n v)
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (live : LiveAt q gs (.app d₁ d₂) bits rest)
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    (fn : act s first.result = quoteOf roles table (.lam db))
    (value : (request s second.inputs)[1]? = some (quoteTm roles table v))
    (arg : act t second.result = quoteOf roles table dv)
    (canonical : CanonicalAt p axis given (quoteOf roles table (db.apply dv))
      (ofType roles (quoteTm roles table (subst v f)) (quoteTp roles b))) :
    NormalAt p axis roles table q gs db dv (request t third.inputs) bits rest given := by
  have valid := model_valid model
  have facts := valid
  simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at facts
  obtain ⟨names,_,allowed,input,domain,_⟩ := facts.1.1.1
  rw [actual_request shape known stable db dv fn value arg]
  let row := [termCall roles table f v,act t d.target,quoteTp roles b,
    act t d.evaluation,proofCall roles table db dv]
  obtain ⟨columns,term,typing⟩ := normalize_at names db dv available
    (xs:=row) (i:=0) (j:=4) (by decide) rfl rfl
  constructor
  · exact term
  · rw [input]; exact typing
  · exact columns
  · exact output_schema valid
  · rw [input,domain]
    exact canonical
  · exact allowed
  · exact live_third_at fixed e₁ e₂ d₁ d₂ db dv live

theorem third_typing_at {p axis extra q bits rest}
    (model : typingModel p axis extra = some (roles,q))
    (shape : link roles first second third = some d)
    (known : ∀ i ∈ learn second.inputs, i ∈ observed ks first.result)
    (stable : Agree s t (observed ks first.result))
    {m n w} (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (scope : e₃.Licensed (fun _ => False))
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (live : LiveAt q gs (.app d₁ d₂) bits rest)
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    (fn : act s first.result = quoteOf roles table (.lam db))
    (value : (request s second.inputs)[1]? = some (quoteTm roles table v))
    (arg : act t second.result = quoteOf roles table dv) :
    NormalAt p axis roles table q gs db dv (request t third.inputs) bits rest := by
  exact third_from (Stable.id _) model shape known stable e₁ e₂ d₁ d₂ db dv live available fn value arg
    (canonical_at_eval (model_valid model) table e₃ (db.apply dv) scope)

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
  have start : LiveAt q [] (.app d₁ d₂) [] [] := LiveAt.closed live
  exact third_from (Stable.id _) model shape known stable e₁ e₂ d₁ d₂ db dv start available fn value arg
    (canonical_of (model_valid model) table (db.apply dv))

open No.Coverage.Schedule (Follows Result target)

def Reached (p : Plan) {root} (tree : Totality.Body (Result p) root) (t : Coverage.Sub)
    (first second third : Call) (s : Coverage.Sub) (fn arg : P) :=
  ∃ k₁, tree = .call (request s first.inputs) k₁ ∧
    ∃ y₁ : Result p (request s first.inputs), ∃ u k₂,
      y₁.val = fn ∧ act u first.result = fn ∧ k₁ y₁ = .call (request u second.inputs) k₂ ∧
      ∃ y₂ : Result p (request u second.inputs), ∃ k₃,
        y₂.val = arg ∧ act t second.result = arg ∧ k₂ y₂ = .call (request t third.inputs) k₃

private def result {p axis q xs} (valid : typingAxis p axis roles q = true)
    {m w a} (e : Eval m w) (scope : e.Licensed (fun _ => False)) (d : Of Γ m a)
    (ty : target p xs = ofType roles (quoteTm roles table m) (quoteTp roles a)) : Result p xs :=
  ⟨quoteOf roles table d,closed_of _ _ _,by rw [ty]; exact compatible valid (canonical_at_eval valid _ e _ scope)⟩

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
private theorem follows_from {p axis extra q r root tree bits rest}
    (model : typingModel p axis extra = some (roles,q))
    (shape : link roles first second third = some d)
    (trace : Follows p r root ks [first,second,third] s tree)
    (early : ∀ i ∈ learn second.inputs, i ∈ ks)
    {m n} (e₁ : Eval m (.lam f)) (e₂ : Eval n v)
    (scope : e₂.Licensed (fun _ => False))
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (live : LiveAt q gs (.app d₁ d₂) bits rest)
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    (fn : target p (request s first.inputs) =
      ofType roles (quoteTm roles table (.lam f)) (quoteTp roles (.arr a b)))
    (arg : target p (request s second.inputs) =
      ofType roles (quoteTm roles table v) (quoteTp roles a))
    (canonical : Canonical p axis (quoteOf roles table (db.apply dv))
      (ofType roles (quoteTm roles table (subst v f)) (quoteTp roles b))) :
    ∃ t, Agree s t ks ∧ NormalAt p axis roles table q gs db dv (request t third.inputs) bits rest ∧
      Reached p tree t first second third s (quoteOf roles table (.lam db)) (quoteOf roles table dv) := by
  have valid := model_valid model
  obtain ⟨k₁,rfl,_,next₁⟩ := next_call trace
  let y₁ := result valid (EvalAt.lam (dest:=id) (f:=f)) (by simp [EvalAt.Licensed]) (.lam db) fn
  obtain ⟨u,fixed,firstHit,trace₂⟩ := next₁ y₁
  obtain ⟨k₂,step₂,known,next₂⟩ := next_call trace₂
  have same : request u second.inputs = request s second.inputs :=
    Coverage.Schedule.request_eq (fun i hi => fixed i (early i hi))
  rw [← same] at arg
  obtain ⟨e,granted⟩ := value_self e₂ scope
  let y₂ := result valid e granted dv arg
  obtain ⟨t,stable,secondHit,trace₃⟩ := next₂ y₂
  obtain ⟨k₃,step₃,_⟩ := next_call trace₃
  exact ⟨t,fun i hi => (stable i (List.mem_append_left _ hi)).trans (fixed i hi),
    third_from (Stable.id _) model shape known stable e₁ e₂ d₁ d₂ db dv live available firstHit
      (second_value valid shape arg) secondHit canonical,
    k₁,rfl,y₁,u,k₂,rfl,firstHit,step₂,y₂,k₃,rfl,secondHit,step₃⟩

theorem follows_normal_at {p axis extra q r root tree bits rest}
    (model : typingModel p axis extra = some (roles,q))
    (shape : link roles first second third = some d)
    (trace : Follows p r root ks [first,second,third] s tree)
    (early : ∀ i ∈ learn second.inputs, i ∈ ks)
    {m n w} (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (argScope : e₂.Licensed (fun _ => False)) (bodyScope : e₃.Licensed (fun _ => False))
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (live : LiveAt q gs (.app d₁ d₂) bits rest)
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    (fn : target p (request s first.inputs) =
      ofType roles (quoteTm roles table (.lam f)) (quoteTp roles (.arr a b)))
    (arg : target p (request s second.inputs) =
      ofType roles (quoteTm roles table v) (quoteTp roles a)) :
    ∃ t, Agree s t ks ∧ NormalAt p axis roles table q gs db dv (request t third.inputs) bits rest ∧
      Reached p tree t first second third s (quoteOf roles table (.lam db)) (quoteOf roles table dv) := by
  exact follows_from model shape trace early e₁ e₂ argScope d₁ d₂ db dv live available fn arg
    (canonical_at_eval (model_valid model) table e₃ (db.apply dv) bodyScope)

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
  have start : LiveAt q [] (.app d₁ d₂) [] [] := LiveAt.closed live
  exact follows_from model shape trace early e₁ e₂ (e₂.closed d₂) d₁ d₂ db dv start available fn arg
    (canonical_of (model_valid model) table (db.apply dv))

-- Discharge the live field check using the parent's own usage, before
-- the proof is applied to its arguments. The linear and unrestricted
-- signatures differ even though they have the same application spine.
theorem recorded_usage_at {p axis extra q bits rest}
    (model : typingModel p axis extra = some (roles,q))
    {m n} (e₁ : Eval m (.lam f)) (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a)
    (db : Of (a::Γ) f b) (live : LiveAt q gs (.app d₁ d₂) bits rest) :
    ∃ mid : Usage.Env, LiveAt q gs d₂ mid rest ∧
      ∃ c ∈ axis.choices, ∃ field ∈ p.fields, hypothetical roles q c field = true ∧
        Levels.exec (layout gs) (fieldTrace field (project q (proof db))) (initial gs bits) =
          some (initial gs mid) ∧
        (q = .one → uses f 0 = 1) := by
  have valid := model_valid model
  obtain ⟨c,mem,field,hit,h⟩ := binding valid
  simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at valid
  have allowed := valid.1.1.1.2.2.1
  obtain ⟨mid,fn,arg⟩ := live_children_at d₁ d₂ live
  have checked := LiveAt.exec allowed (LiveAt.preserve e₁ (.lam db) fn)
  rw [← lambda_trace h] at checked
  refine ⟨mid,arg,c,mem,field,hit,h,checked,?_⟩
  intro one
  subst q
  exact ((LiveAt.preserve e₁ (.lam db) fn).isLinear).2

theorem recorded_usage {p axis extra q}
    (model : typingModel p axis extra = some (roles,q))
    {m n} (e₁ : Eval m (.lam f)) (d₁ : Of [] m (.arr a b)) (d₂ : Of [] n a)
    (db : Of [a] f b)
    (live : q = .one → Levels.exec [] (project .one (proof (.app d₁ d₂))) [] = some []) :
    ∃ c ∈ axis.choices, ∃ field ∈ p.fields, hypothetical roles q c field = true ∧
      Levels.exec [] (fieldTrace field (project q (proof db))) [] = some [] ∧
      (q = .one → uses f 0 = 1) := by
  have start : LiveAt q [] (.app d₁ d₂) [] [] := LiveAt.closed live
  obtain ⟨mid,_,c,mem,field,hit,h,checked,once⟩ := recorded_usage_at model e₁ d₁ d₂ db start
  exact ⟨c,mem,field,hit,h,by simpa [initial,layout,Levels.keys,Levels.live] using checked,once⟩

-- Erased argument indices are not recoverable from observation alone.
private def literalProof (n : Nat) := quoteOf ["ofLit"] [] (Of.lit (Γ:=[]) (n:=n))

example : literalProof 7 ≠ literalProof 8 ∧
    interpret (symbols ["ofLit"] []) (literalProof 7) =
    interpret (symbols ["ofLit"] []) (literalProof 8) := by decide

-- Even a genuine LF beta step can invalidate a syntactic obligation.
-- Here the value is lit 7 both times, but the measured spine shrinks
-- and a target that mentions the source changes.
private def identityBody := [Raw.abs (.var 0)]
private def before := termCall ["lit"] identityBody (.var 0) (.num 7)
private def after := quoteTm ["lit"] identityBody (.num 7)

example (p : Plan) :
    let read := interpret (symbols ["lit"] identityBody)
    let xs := [before, P.symbol 15]
    let ys := [after, P.symbol 15]
    Rewrite read [0] xs ys ∧
    (p.order = 0 → Coverage.Schedule.rank p xs ≠ Coverage.Schedule.rank p ys) ∧
    (p.output = .var 0 → target p xs ≠ target p ys) ∧
    (Transport p read xs ys ↔ p.order ≠ 0 ∧ 0 ∉ Coverage.Schedule.vars p.output) := by
  intro read xs ys
  have change : Rewrite read [0] xs ys :=
    Rewrite.set (xs:=xs) (i:=0) (y:=after) rfl rfl
  refine ⟨change,?_,?_,?_⟩
  · intro order
    rw [Coverage.Schedule.rank,Coverage.Schedule.rank,order]
    decide
  · intro out
    rw [target,target,out]
    decide
  · constructor
    · intro h
      have blocked : 0 ∉ p.order :: Coverage.Schedule.vars p.output := fun mem =>
        (by decide : xs[0]? ≠ ys[0]?) (h.protected_eq mem)
      simpa [eq_comm] using blocked
    · rintro ⟨order,out⟩
      exact ⟨_,change,by simp [order]; rintro i hit rfl; exact out hit⟩

#print axioms NormalAt.retained
#print axioms NormalAt.resources_after
#print axioms recorded_usage_at
#print axioms follows_normal_at
#print axioms third_typing_at
#print axioms normalize_at
#print axioms Normal.field_usage
#print axioms Normal.transport
#print axioms Normal.resources_after
#print axioms live_children
#print axioms recorded_usage
#print axioms actual_request
#print axioms interpret_calls
#print axioms third_typing
#print axioms follows_normal
end No.Stlc.Hoas

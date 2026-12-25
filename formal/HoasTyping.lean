import HoasQuote
import Transport

/- Interpret the typing axis of pres in the canonical STLC signatures.
   A role table assigns symbols their meanings. Match constructor heads,
   indices, recursive fields and the two local binders under a single
   renaming. Names in the supplied plan do not establish these facts. -/
namespace No.Stlc.Hoas
open No.Core No.Coverage
open No.Coverage.Schedule (Plan Choice Field direct request Canonical CanonicalAt)
open No.Kernel (Grade)

def ofType (roles : List String) (m a : P) := P.app (.app (rigid roles "of") m) a

private def arrow (roles : List String) (a b : P) :=
  P.app (.app (rigid roles "arr") a) b

-- Numbers below bind the formal arguments in each constructor schema.
-- They do not refer to slots in the projected signature.
private def literalRow (r : List String) : Row :=
  [.app (rigid r "ofLit") (.var 0),
   ofType r (.app (rigid r "lit") (.var 0)) (rigid r "base")]

private def lambdaRow (r : List String) : Row :=
  [.app (.app (.app (.app (rigid r "ofLam") (.var 0)) (.var 1)) (.var 2)) (.var 3),
   ofType r (.app (rigid r "lam") (.var 1)) (arrow r (.var 0) (.var 2)),
   .var 3, .var 4, rigid r "tm", .var 5, ofType r (.var 4) (.var 0),
   ofType r (.app (.var 1) (.var 4)) (.var 2)]

private def applicationRow (r : List String) : Row :=
  [.app (.app (.app (.app (.app (.app (rigid r "ofApp") (.var 0)) (.var 1))
    (.var 2)) (.var 3)) (.var 4)) (.var 5),
   ofType r (.app (.app (rigid r "app") (.var 0)) (.var 3)) (.var 2),
   .var 4, ofType r (.var 0) (arrow r (.var 1) (.var 2)),
   .var 5, ofType r (.var 3) (.var 1)]

private def children (p : Plan) (c : Choice) := p.fields.filter (direct p c)

private def litOK (p : Plan) (roles : List String) (c : Choice) :=
  (children p c).isEmpty && matchesRow (literalRow roles) [c.1,c.2]

def hypothetical (roles : List String) (q : Grade) (c : Choice) (f : Field) : Bool :=
  match f.args with
  | [x,h] =>
    decide (f.grade = q ∧ x.grade = .zero ∧ h.grade = q) &&
    matchesRow (lambdaRow roles) [c.1,c.2,.var f.level,.var x.level,x.domain,
      .var h.level,h.domain,f.domain]
  | _ => false

private def lamOK (p : Plan) (roles : List String) (q : Grade) (c : Choice) :=
  (children p c).isEmpty && p.fields.any (hypothetical roles q c)

private def pairOK (roles : List String) (q : Grade) (c : Choice) (f x : Field) :=
  decide (f.grade = q ∧ x.grade = q) &&
    matchesRow (applicationRow roles) [c.1,c.2,.var f.level,f.domain,.var x.level,x.domain]

private def appOK (p : Plan) (roles : List String) (q : Grade) (c : Choice) :=
  match children p c with
  | [x,y] => pairOK roles q c x y || pairOK roles q c y x
  | _ => false

-- Each input typing constructor must also instantiate an output choice.
-- The two sets of constructor fields have separate lexical namespaces.
private def results (p : Plan) (axis : Axis) :=
  axis.choices.all fun q =>
    validate ⟨[q.1,q.2],[],p.choices.map fun r => [r.1,r.2]⟩

private def axisFields (p : Plan) (a : Axis) :=
  let levels := a.choices.flatMap fun c => Coverage.Schedule.vars c.1
  p.fields.filter (fun f => levels.contains f.level)

def typingAxis (p : Plan) (a : Axis) (roles : List String) (q : Grade) :=
  validNames roles && decide (roles.length = p.names.length ∧ q ≠ .zero ∧
    a.input = .var 4 ∧ a.domain = ofType roles (.var 0) (.var 2) ∧
    a.choices.length = 3 ∧ (axisFields p a).length = 3 ∧
    p.output = ofType roles (.var 1) (.var 2) ∧ results p a = true) &&
    a.choices.any (litOK p roles) && a.choices.any (lamOK p roles q) &&
    a.choices.any (appOK p roles q)

-- Infer role labels from constructor and field positions. The validator
-- above rechecks the proposed assignment. Extra labels can describe the
-- evaluation axis, subject to its own check on the combined assignment.
private def arity : P → Nat
  | .app f _ => arity f + 1
  | _ => 0

private def propose (p : Plan) (a : Axis) (extra : List String) :
    Option (List String × Grade) := do
  let .app (.app (.symbol family) _) _ := a.domain | failure
  let lit ← a.choices.find? (fun c => arity c.1 == 1)
  let lam ← a.choices.find? (fun c => arity c.1 == 4)
  let app ← a.choices.find? (fun c => arity c.1 == 6)
  let .app (.app _ (.app (.symbol literal) _)) (.symbol base) := lit.2 | failure
  let .app (.app _ (.app (.symbol lambda) _)) (.app (.app (.symbol arr) _) _) := lam.2
    | failure
  let .app (.app _ (.app (.app (.symbol apply) _) _)) _ := app.2 | failure
  let .app _ (.var body) := lam.1 | failure
  let field ← p.fields.find? (·.level == body)
  let [obj,_] := field.args | failure
  let .symbol tm := obj.domain | failure
  let heads := [(family,"of"),(tm,"tm"),(base,"base"),(arr,"arr"),(literal,"lit"),
    (lambda,"lam"),(apply,"app"),(← Coverage.Schedule.head lit.1,"ofLit"),
    (← Coverage.Schedule.head lam.1,"ofLam"),(← Coverage.Schedule.head app.1,"ofApp")]
  -- Every alternative must supply the same implicit type sort.
  -- The assignment is independent of the order of the alternatives.
  let sort ← p.world.foldlM (fun (seen : Option Nat) b => do
    let [_,_,.symbol tp] := b.indices | failure
    guard (seen.all (· == tp))
    pure (some tp)) none
  let heads := match sort with
    | some tp => (tp,"tp") :: heads
    | none => heads
  let labels := (List.range p.names.length).map fun n =>
    (heads.lookup (2*n)).getD (extra[n]?.getD "")
  return (labels,field.grade)

def typingModel (p : Plan) (a : Axis) (extra : List String := []) :
    Option (List String × Grade) := do
  let (roles,q) ← propose p a extra
  guard (typingAxis p a roles q)
  return (roles,q)

theorem model_valid {p axis roles q extra}
    (found : typingModel p axis extra = some (roles,q)) : typingAxis p axis roles q = true := by
  simp [typingModel,Option.bind_eq_some_iff,guard] at found
  obtain ⟨_,_,_,valid,rfl,rfl⟩ := found
  exact valid

variable {p : Plan} {axis : Axis} {roles : List String} {q : Grade}

variable {given : P → P → Prop}

private theorem leaf {c : Choice} {s : Sub} (member : c ∈ axis.choices)
    (empty : (children p c).isEmpty = true) :
    CanonicalAt p axis given (act s c.1) (act s c.2) := by
  refine .node member ?_
  intro f hf direct
  have hit : f ∈ children p c := List.mem_filter.mpr ⟨hf,direct⟩
  rw [List.isEmpty_iff.mp empty] at hit
  contradiction

private theorem application {c : Choice} {left right : Field} {table : List Raw}
    {Γ m n a b} (f : Of Γ m (.arr a b)) (x : Of Γ n a)
    (member : c ∈ axis.choices)
    (typed : pairOK roles q c left right = true)
    (both : ∀ y ∈ children p c, y = left ∨ y = right)
    (ihf : CanonicalAt p axis given (quoteOf roles table f)
      (ofType roles (quoteTm roles table m) (quoteTp roles (.arr a b))))
    (ihx : CanonicalAt p axis given (quoteOf roles table x)
      (ofType roles (quoteTm roles table n) (quoteTp roles a))) :
    CanonicalAt p axis given (quoteOf roles table (.app f x))
      (ofType roles (quoteTm roles table (.app m n)) (quoteTp roles b)) := by
  let s := assignment [quoteTm roles table m,quoteTp roles a,quoteTp roles b,
    quoteTm roles table n,quoteOf roles table f,quoteOf roles table x]
  obtain ⟨u,h⟩ := instanceOf (Bool.and_eq_true_iff.mp typed).2 s
  simp only [applicationRow,List.map_cons,List.map_nil,List.cons.injEq,and_true,act] at h
  obtain ⟨term,domain,l,lt,r,rt⟩ := h
  have node : CanonicalAt p axis given (act u c.1) (act u c.2) := by
    refine .node member ?_
    intro y hy field
    rcases both y (List.mem_filter.mpr ⟨hy,field⟩) with rfl|rfl
    · rw [l,lt]; exact ihf
    · rw [r,rt]; exact ihx
  rw [term,domain] at node
  exact node

-- An evaluated variable must come from the *same* admitted slot as
-- its local typing. This premise is never needed under an abstraction.
theorem canonical_typing (ok : typingAxis p axis roles q = true)
    (table : List Raw) {Γ m a} (d : Of Γ m a) {allow : Nat → Prop}
    (provided : ∀ i b, Γ[i]? = some b → allow i →
      given (box roles table (.var (2*i))) (ofType roles (quoteTm roles table (.var i)) (quoteTp roles b)))
    (tested : Γ = [] ∨ ∃ dest v, ∃ e : EvalAt dest m v, e.Licensed allow) :
    CanonicalAt p axis given (quoteOf roles table d)
      (ofType roles (quoteTm roles table m) (quoteTp roles a)) := by
  simp only [typingAxis,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨_,lit⟩,lam⟩,app⟩ := ok
  induction d with
  | @hyp Γ i a hit =>
    rcases tested with rfl | ⟨_,v,e,scope⟩
    · simp at hit
    · cases e
      apply CanonicalAt.hyp
      simpa [quoteOf,Nat.mul_comm] using provided _ _ hit scope
  | @lit _ n =>
    obtain ⟨c,mem,condition⟩ := lit
    obtain ⟨empty,matched⟩ := Bool.and_eq_true_iff.mp condition
    obtain ⟨u,eq⟩ := instanceOf matched (assignment [.symbol (2*n+1)])
    simp only [literalRow,List.map_cons,List.map_nil,List.cons.injEq,and_true] at eq
    have node := leaf (given:=given) (s:=u) mem empty
    rw [eq.1,eq.2] at node
    exact node
  | @lam a Γ t b h _ =>
    obtain ⟨c,mem,condition⟩ := lam
    obtain ⟨empty,matched⟩ := Bool.and_eq_true_iff.mp condition
    obtain ⟨field,_,checked⟩ := List.any_eq_true.mp matched
    unfold hypothetical at checked
    split at checked
    · let env := assignment [quoteTp roles a,box roles table (.abs (encode (liftIndex object) t)),
        quoteTp roles b,box roles table (.abs (.abs (proof h)))]
      obtain ⟨u,eq⟩ := instanceOf (Bool.and_eq_true_iff.mp checked).2 env
      simp only [lambdaRow,List.map_cons,List.cons.injEq] at eq
      have node := leaf (given:=given) (s:=u) mem empty
      rw [eq.1,eq.2.1] at node
      exact node
    · contradiction
  | @app Γ m a b n f x l r =>
    have pair : (Γ = [] ∨ ∃ dest v, ∃ e : EvalAt dest m v, e.Licensed allow) ∧
                (Γ = [] ∨ ∃ dest v, ∃ e : EvalAt dest n v, e.Licensed allow) := by
      rcases tested with nil | ⟨_,v,e,h⟩
      · exact ⟨.inl nil,.inl nil⟩
      · cases e with
        | app first second _ => exact ⟨.inr ⟨_,_,first,h.1⟩,.inr ⟨_,_,second,h.2.1⟩⟩
    obtain ⟨c,mem,checked⟩ := app
    unfold appOK at checked
    split at checked
    · rename_i _ _ childrenEq
      rcases Bool.or_eq_true_iff.mp checked with xy|yx
      · exact application f x mem xy (by simp [childrenEq]) (l provided pair.1) (r provided pair.2)
      · exact application f x mem yx (by simp [childrenEq,or_comm]) (l provided pair.1) (r provided pair.2)
    · contradiction

theorem canonical_of (ok : typingAxis p axis roles q = true)
    (table : List Raw) {m a} (d : Of [] m a) :
    Canonical p axis (quoteOf roles table d)
      (ofType roles (quoteTm roles table m) (quoteTp roles a)) :=
  canonical_typing ok table d (allow:=fun _ => False) (by simp) (.inl rfl)

-- Without local evaluation leaves, joint inversion recovers the
-- original constructor-only claim even for a captured lambda.
theorem canonical_at_eval (ok : typingAxis p axis roles q = true)
    (table : List Raw) {Γ m v a} (e : Eval m v) (d : Of Γ m a)
    (scope : e.Licensed (fun _ => False)) :
    Canonical p axis (quoteOf roles table d)
      (ofType roles (quoteTm roles table m) (quoteTp roles a)) :=
  canonical_typing ok table d (allow:=fun _ => False) (by simp) (.inr ⟨_,_,e,scope⟩)

-- A target hypothesis needs no evaluation of its own. Its typing is
-- supplied by the same local block as the evaluation of the source.
theorem value_origin {dest m v allow} (e : EvalAt dest m v) (scope : e.Licensed allow) :
    (∃ s : Eval v v, s.Licensed (fun _ => False)) ∨ ∃ i, allow i ∧ v = .var (dest i) := by
  induction e with
  | hyp => exact .inr ⟨_,scope,rfl⟩
  | lit => exact .inl ⟨.lit,by simp [EvalAt.Licensed]⟩
  | lam => exact .inl ⟨.lam,by simp [EvalAt.Licensed]⟩
  | app _ _ _ _ _ ih => exact ih scope.2.2

theorem value_self {m v allow} (e : Eval m v) (scope : e.Licensed allow) :
    ∃ s : Eval v v, s.Licensed allow := by
  induction e with
  | hyp => exact ⟨.hyp,scope⟩
  | lit => exact ⟨.lit,scope⟩
  | lam => exact ⟨.lam,scope⟩
  | app _ _ _ _ _ ih => exact ih scope.2.2

theorem output_schema (ok : typingAxis p axis roles q = true) :
    p.output = ofType roles (.var 1) (.var 2) := by
  simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,_,schema,_⟩ := ok.1.1.1
  exact schema

theorem compatibleAt {x ty} (ok : typingAxis p axis roles q = true)
    (h : CanonicalAt p axis given x ty) : Coverage.Schedule.Compatible p ty x ∨ given x ty := by
  simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,allowed⟩ := ok.1.1.1
  cases h with
  | hyp localHit => exact .inr localHit
  | @node c s mem _ =>
    left
    obtain ⟨row,hit,u,eq⟩ := all_cases (s:=s) (List.all_eq_true.mp allowed c mem) .nil
      (by simp [Satisfies])
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
    exact ⟨r,hr,u,by simpa using eq⟩

theorem compatible {x ty} (ok : typingAxis p axis roles q = true)
    (h : Canonical p axis x ty) : Coverage.Schedule.Compatible p ty x :=
  (compatibleAt ok h).resolve_right id

-- Read the grades from the field in telescope order, including the
-- grade of the whole hypothetical premise in the constructor.
abbrev fieldTrace := Field.trace

theorem binding (ok : typingAxis p axis roles q = true) :
    ∃ c ∈ axis.choices, ∃ f ∈ p.fields, hypothetical roles q c f = true := by
  simp only [typingAxis,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨c,mem,matched⟩ := ok.1.2
  exact ⟨c,mem,List.any_eq_true.mp (Bool.and_eq_true_iff.mp matched).2⟩

theorem lambda_trace {c f} (ok : hypothetical roles q c f = true) {Γ a t b}
    (d : Of (a::Γ) t b) :
    fieldTrace f (project q (proof d)) = project q (proof (.lam d)) := by
  unfold hypothetical at ok
  split at ok
  · rename_i _ _ eq
    obtain ⟨field,x,h⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    rw [fieldTrace,Field.trace,eq,field,List.foldr_cons,List.foldr_cons,List.foldr_nil,x,h]
    rfl
  · contradiction

theorem linear_binding {c f} (ok : hypothetical roles .one c f = true) {Γ a t b s r}
    (db : Of (a::Γ) t b) (fit : List.length s ≤ Γ.length)
    (live : Levels.exec (blocks .one Γ) (fieldTrace f (project .one (proof db)))
      (liveSet Γ s) = some r) :
    uses t 0 = 1 := by
  rw [lambda_trace ok,project_ok,residual _ fit] at live
  obtain ⟨_,used,_⟩ := Option.map_eq_some_iff.mp live
  exact Usage.binder_once used db.path

theorem many_binding {c f} (ok : hypothetical roles .many c f = true) {Γ a t b}
    (db : Of (a::Γ) t b) :
    Levels.exec (blocks .many Γ) (fieldTrace f (project .many (proof db))) [] = some [] := by
  rw [lambda_trace ok]
  exact (represents (.lam db)).unlimited

-- Changing all spellings while preserving the symbol positions has
-- no effect on either role recovery or the checked field grades.
theorem spelling (p : Plan) (axis : Axis) (extra names : List String)
    (len : names.length = p.names.length) :
    typingModel {p with names} axis extra = typingModel p axis extra := by
  have pick : propose {p with names} axis extra = propose p axis extra := by
    simp only [propose,len]
  have fields (c : Choice) : children {p with names} c = children p c := by
    unfold children
    have eq : direct {p with names} c = direct p c := by
      funext f
      simp only [direct,len]
    rw [eq]
  have valid : typingAxis {p with names} axis = typingAxis p axis := by
    funext roles q
    have l : litOK {p with names} roles = litOK p roles := by
      funext c; simp only [litOK,fields]
    have h : lamOK {p with names} roles q = lamOK p roles q := by
      funext c; simp only [lamOK,fields]
    have a : appOK {p with names} roles q = appOK p roles q := by
      funext c; simp only [appOK,fields]
    simp only [typingAxis,len,axisFields,results,l,h,a]
  rw [typingModel,pick,valid]
  rfl

#print axioms spelling
#print axioms model_valid
#print axioms canonical_of
#print axioms value_origin
#print axioms canonical_typing
#print axioms canonical_at_eval
#print axioms compatible
#print axioms binding
#print axioms lambda_trace
#print axioms linear_binding
#print axioms many_binding
end No.Stlc.Hoas

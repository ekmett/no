import Inheritance
import HoasQuote

/- A conditional index step for the canonical evaluation model. Recover
   constructor roles from the projected signature and connect the actual
   field at an applied index to the evaluation under LF substitution.
   Never decompose a flexible index as a rigid constructor. -/
namespace No.Stlc.Hoas.EvalScope
open No.Core No.Coverage
open No.Coverage.Schedule (Plan Clause Call Choice Field part Canonical CanonicalAt direct)

-- These are the positions in an evaluation *constructor*. The levels in a
-- client clause may be in a completely different order.
structure Args (α : Type) where
  m : α
  fn : α
  n : α
  v : α
  w : α
  first : α
  second : α
  third : α

def Args.list (a : Args α) := [a.m,a.fn,a.n,a.v,a.w,a.first,a.second,a.third]
def Args.map (f : α → β) (a : Args α) : Args β :=
  ⟨f a.m,f a.fn,f a.n,f a.v,f a.w,f a.first,f a.second,f a.third⟩

def assign (k : Args Nat) (x : Args P) : Sub :=
  fun i => ((k.list.zip x.list).lookup i).getD (.var i)

private theorem restore (keys : List Nat) (vals : Row) (len : keys.length = vals.length)
    (unique : keys.Nodup) :
    keys.map (fun i => ((keys.zip vals).lookup i).getD (.var i)) = vals := by
  induction keys generalizing vals with
  | nil => cases vals <;> first | rfl | contradiction
  | cons k ks ih =>
    cases vals with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zip_cons_cons,List.map_cons,List.lookup_cons_self,Option.getD_some,
        List.cons.injEq,true_and]
      refine Eq.trans (List.map_congr_left ?_) (ih vs len tail)
      intro i hi
      have ne : i ≠ k := fun eq => fresh (eq ▸ hi)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]

private theorem recovers (k : Args Nat) (x : Args P) (unique : k.list.Nodup) :
    k.map (assign k x) = x := by
  have h := restore k.list x.list rfl unique
  change (k.map (assign k x)).list = x.list at h
  suffices ∀ a b : Args P, a.list = b.list → a = b from this _ _ h
  rintro ⟨⟩ ⟨⟩ eq
  simpa [Args.list,Args.mk.injEq] using eq

abbrev Names := List String

def judgment (names : Names) (m v : P) := P.app (.app (rigid names "eval") m) v
def abstraction (names : Names) (f : P) := P.app (rigid names "lam") f
def application (names : Names) (m n : P) := P.app (.app (rigid names "app") m) n

def branch (names : Names) (x : Args P) : Choice :=
  (x.list.foldl P.app (rigid names "evApp"),judgment names (application names x.m x.n) x.w)

def unary (names : Names) (intro obj : String) (k : Nat) : Choice :=
  let value := P.app (rigid names obj) (.var k)
  (.app (rigid names intro) (.var k),judgment names value value)

def premises (names : Names) (x : Args P) : List (P × P) :=
  [(x.first, judgment names x.m (abstraction names x.fn)),
   (x.second, judgment names x.n x.v),
   (x.third, judgment names (.app x.fn x.v) x.w)]

def binderFields (p : Plan) (q : Choice) : List (P × P) :=
  (p.fields.filter (direct p q)).map fun f => (.var f.level,f.domain)

def grammar (p : Plan) (a : Axis) (names : Names) (i j : Nat) (k : Args Nat) :=
  let lit := unary names "evLit" "lit" i
  let lam := unary names "evLam" "lam" j
  let vars := k.map P.var
  let app := branch names vars
  let args := p.fields.filter (fun f => k.list.contains f.level)
  termNames names && ["eval","evLit","evLam","evApp"].all names.contains &&
    decide (k.list.Nodup ∧ [lit,lam,app].length = a.choices.length ∧
      lit ∈ a.choices ∧ lam ∈ a.choices ∧ app ∈ a.choices) &&
    (args.all fun f => f.args.isEmpty && decide (f.grade = .many)) &&
    decide (args.map (fun f => (P.var f.level, f.domain)) = premises names vars) &&
    decide (binderFields p lit = [] ∧ binderFields p lam = [] ∧
      binderFields p app = (premises names vars).take 2)

def closure (f : Term) := Raw.abs (encode (liftIndex object) f)

def quoteEval (names : Names) (table : List Raw) {dest m v} : EvalAt dest m v → P
  | .hyp (i:=i) => box names table (.evaluation i)
  | .lit (n:=n) => .app (rigid names "evLit") (.symbol (2*n+1))
  | .lam (f:=f) => .app (rigid names "evLam") (box names table (closure f))
  | .app (m:=m) (f:=f) (n:=n) (v:=v) (w:=w) e₁ e₂ e₃ =>
    let tm := quoteTm names table
    (branch names ⟨tm m,box names table (closure f),tm n,tm v,tm w,
      quoteEval names table e₁,quoteEval names table e₂,quoteEval names table e₃⟩).1

def atomsEval {dest m v} : EvalAt dest m v → List Raw
  | .hyp (i:=i) => [.evaluation i,.var (object i),.var (object (dest i))]
  | .lit => []
  | .lam (f:=f) => [closure f]
  | .app (m:=m) (f:=f) (n:=n) (v:=v) (w:=w) e₁ e₂ e₃ =>
    closure f :: (atomsTm m ++ atomsTm n ++ atomsTm v ++ atomsTm w ++
      atomsEval e₁ ++ atomsEval e₂ ++ atomsEval e₃)

variable {p : Plan} {a : Axis} {names : Names} {i j : Nat} {k : Args Nat}

private theorem introduced {given} {q : Choice} (u : Sub) (mem : q ∈ a.choices)
    (fields : ∀ pair ∈ binderFields p q, CanonicalAt p a given (act u pair.1) (act u pair.2)) :
    CanonicalAt p a given (act u q.1) (act u q.2) :=
  .node mem (fun f hf ok =>
    fields (.var f.level,f.domain) (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,ok⟩,rfl⟩))

private theorem mapped_branch (u : Sub) (x : Args Nat) :
    let q := branch names (x.map P.var)
    (act u q.1,act u q.2) = branch names (x.map u) := by
  simp [branch,Args.list,Args.map,application,judgment,rigid,act]

theorem canonicalAt {dest} {given : P → P → Prop} {allow : Nat → Prop}
    (ok : grammar p a names i j k = true) (table : List Raw) {m v}
    (e : EvalAt dest m v) (scope : e.Licensed allow)
    (provided : ∀ i, allow i → given (box names table (.evaluation i))
      (judgment names (quoteTm names table (.var i)) (quoteTm names table (.var (dest i))))) :
    CanonicalAt p a given (quoteEval names table e)
      (judgment names (quoteTm names table m) (quoteTm names table v)) := by
  simp only [grammar,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,⟨unique,_,lit,lam,app⟩⟩,_⟩,_⟩,lf,af,pf⟩ := ok
  induction e with
  | @hyp h => exact .hyp (provided h scope)
  | @lit n =>
    have node := introduced (p:=p) (given:=given) (fun _ => .symbol (2*n+1)) lit (by rw [lf]; simp)
    simpa [quoteEval,unary,quoteTm,rigid,act,judgment] using node
  | @lam f =>
    have node := introduced (p:=p) (given:=given) (fun _ => box names table (closure f)) lam (by rw [af]; simp)
    simpa [quoteEval,unary,quoteTm,closure,rigid,act,judgment] using node
  | @app m f n v w e₁ e₂ e₃ ih₁ ih₂ _ =>
    let tm := quoteTm names table
    let x := Args.mk (tm m) (box names table (closure f)) (tm n) (tm v) (tm w)
      (quoteEval names table e₁) (quoteEval names table e₂) (quoteEval names table e₃)
    let u := assign k x
    have aligned : k.map u = x := recovers k x unique
    have args : ∀ pair ∈ binderFields p (branch names (k.map P.var)),
        CanonicalAt p a given (act u pair.1) (act u pair.2) := by
      rw [pf]
      simp only [premises,List.take_succ_cons,List.take_zero,List.forall_mem_cons]
      refine ⟨?_,?_,by simp⟩
      · change CanonicalAt p a given (k.map u).first
          (judgment names (k.map u).m (abstraction names (k.map u).fn))
        rw [aligned]
        exact ih₁ scope.1
      · change CanonicalAt p a given (k.map u).second (judgment names (k.map u).n (k.map u).v)
        rw [aligned]
        exact ih₂ scope.2.1
    have node := introduced u app args
    have eq := mapped_branch (names:=names) u k
    rw [aligned] at eq
    rw [(Prod.mk.inj eq).1, (Prod.mk.inj eq).2] at node
    exact node

theorem canonical (ok : grammar p a names i j k = true) (table : List Raw) {m v}
    (e : Eval m v) (scope : e.Licensed (fun _ => False)) :
    Canonical p a (quoteEval names table e)
      (judgment names (quoteTm names table m) (quoteTm names table v)) :=
  canonicalAt ok table e scope (fun _ h => h.elim)

-- The role names form an interpretation of symbol *positions*. They
-- come from the constructor structure, never from the user's spelling.
structure Model where
  labels : Names
  literal : Nat
  lambda : Nat
  ctor : Args Nat
  source : Nat
  target : Nat
  evidence : Nat

def Model.valid (d : Model) (p : Plan) (a : Axis) : Bool :=
  grammar p a d.labels d.literal d.lambda d.ctor &&
  decide (d.labels.length = p.names.length ∧ a.input = .var d.evidence ∧
    a.domain = judgment d.labels (.var d.source) (.var d.target) ∧
    d.evidence = p.order ∧ [d.source,d.target,d.evidence].Nodup)

def Model.view (d : Model) (xs : Row) : Option Choice := do
  let m ← xs[d.source]?
  let v ← xs[d.target]?
  let e ← xs[d.evidence]?
  return (e,judgment d.labels m v)

private def args : P → Option (Args Nat)
  | .app (.app (.app (.app (.app (.app (.app (.app _ (.var m))
      (.var f)) (.var n)) (.var v)) (.var w)) (.var i)) (.var j)) (.var k) =>
    some ⟨m,f,n,v,w,i,j,k⟩
  | _ => none

private def objectHead : P → Option Nat
  | .app (.app _ obj) _ => Coverage.Schedule.head obj
  | _ => none

private def unarySlot (q : Choice) : Option Nat := do
  let .app _ (.var slot) := q.1 | failure
  return slot

private def propose (p : Plan) (a : Axis) : Option Model := do
  guard (a.choices.length = 3)
  let .var ev := a.input | failure
  let .app (.app (.symbol base) (.var source)) (.var target) := a.domain | failure
  let appRule ← a.choices.find? fun q => (args q.1).isSome
  let k ← args appRule.1
  let field ← p.fields.find? (·.level == k.first)
  let .app _ lam := field.domain | failure
  let lamHead ← Coverage.Schedule.head lam
  let lamRule ← a.choices.find? fun q => objectHead q.2 == some lamHead
  let litRule ← a.choices.find? fun q => (unarySlot q).isSome && objectHead q.2 != some lamHead
  let heads := [(base,"eval"),(lamHead,"lam"),(← objectHead litRule.2,"lit"),
    (← objectHead appRule.2,"app"),(← Coverage.Schedule.head litRule.1,"evLit"),
    (← Coverage.Schedule.head lamRule.1,"evLam"),(← Coverage.Schedule.head appRule.1,"evApp")]
  let labels := (List.range p.names.length).map fun n => (heads.lookup (2*n)).getD ""
  let d := Model.mk labels (← unarySlot litRule) (← unarySlot lamRule) k source target ev
  return d

def model (p : Plan) (a : Axis) : Option Model := do
  let d ← propose p a
  guard (d.valid p a)
  return d

theorem Model.spelling (d : Model) (p : Plan) (a : Axis) (names : Names)
    (size : names.length = p.names.length) : d.valid {p with names} a = d.valid p a := by
  have same (c : Choice) : direct {p with names} c = direct p c := by
    funext f
    simp only [direct,size]
  simp only [Model.valid,grammar,binderFields,same,size]

theorem spelling (p : Plan) (a : Axis) (names : Names)
    (size : names.length = p.names.length) : model {p with names} a = model p a := by
  have same : propose {p with names} a = propose p a := by simp only [propose,size]
  simp only [model,same,Model.spelling _ p a names size]

-- Reconstruct the parent and all three premises with one joint mapping
-- from the constructor positions to the clause's own lexical levels.
def linked (d : Model) (r : Clause) (c : Call) (x : Args Nat) : Bool :=
  let t := x.map P.var
  let last := (premises d.labels t)[2]?
  decide (x.list.Nodup ∧ d.view r.inputs = some (branch d.labels t) ∧
    r.calls.map (fun k => d.view k.inputs) = (premises d.labels t).map some ∧
    d.view c.inputs = last ∧ x.list.all (· < c.position))

def locate (d : Model) (r : Clause) (c : Call) : Option (Args Nat) := do
  let (head,_) ← d.view r.inputs
  let x ← args head
  guard (linked d r c x)
  return x

private theorem view_map {d : Model} {xs : Row} {q : Choice}
    (h : d.view xs = some q) (s : Sub) :
    d.view (Coverage.Schedule.request s xs) = some (act s q.1, act s q.2) := by
  simp [Model.view,Option.bind_eq_some_iff] at h
  obtain ⟨m,hm,v,hv,e,he,rfl⟩ := h
  simp [Model.view,Coverage.Schedule.request,hm,hv,he,judgment,act,rigid]

theorem model_ok {d} (found : model p a = some d) : d.valid p a = true := by
  simp [model,Option.bind_eq_some_iff,guard] at found
  exact found.2

-- Read back literal, lambda and application syntax. An LF abstraction
-- remains one sealed field. Only its application to a ground argument
-- invokes substitution, so nested object binders retain their scope.
def reify (names : Names) (table : List Raw) : Raw → P
  | .num n => .symbol (2*n+1)
  | .lit => rigid names "lit"
  | .lam => rigid names "lam"
  | .app => rigid names "app"
  | .call f x => .app (reify names table f) (reify names table x)
  | x => box names table x

theorem reify_encode (names table) (t : Term) :
    reify names table (encode object t) = quoteTm names table t := by
  induction t <;> simp_all [encode,reify,literal,lambda,applyTm,quoteTm]

def rewrites (d : Model) (table : List Raw) (xs : Row) : Row :=
  match xs[d.source]? with
  | some source =>
    xs.set d.source (reify d.labels table (interpret (symbols d.labels table) source))
  | none => xs

def values (names : Names) (table : List Raw) {m n f v w}
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w) : Args P :=
  ⟨quoteTm names table m,box names table (closure f),quoteTm names table n,
   quoteTm names table v,quoteTm names table w,quoteEval names table e₁,
   quoteEval names table e₂,quoteEval names table e₃⟩

private theorem source_known {m v} (e : Eval m v) :
    ∀ x ∈ atomsTm m, x ∈ atomsEval e := by
  cases e with
  | hyp => simp [atomsTm,atomsEval]
  | lit => simp [atomsTm]
  | lam => simp [atomsTm,atomsEval,closure]
  | app =>
    intro x h
    simp [atomsTm] at h
    simp [atomsEval]; grind

variable {d : Model} {r : Clause} {c : Call}

theorem view_at {xs : Row} {x m v}
    (ok : d.view xs = some (x,judgment d.labels m v)) :
    xs[d.source]? = some m ∧ xs[d.target]? = some v ∧ xs[d.evidence]? = some x := by
  simp [Model.view,Option.bind_eq_some_iff,judgment] at ok
  obtain ⟨_,hs,_,ht,_,he,rfl,rfl,rfl⟩ := ok
  exact ⟨hs,ht,he⟩

-- Every canonical parent supplies the constructor fields without an
-- assumed interpretation. A continuation may extend the environment at
-- unrelated levels, but cannot change any of the evaluation fields.
theorem child {x : Args Nat} {s : Sub} {data : Args P}
    (ok : linked d r c x = true) (given : x.map s = data) :
    d.view (Coverage.Schedule.request s r.inputs) = some (branch d.labels data) ∧
    d.view (Coverage.Schedule.request s c.inputs) =
      some (data.third, judgment d.labels (.app data.fn data.v) data.w) := by
  simp only [linked,decide_eq_true_eq] at ok
  have last := ok.2.2.2.1
  simp only [premises,List.getElem?_cons_succ,List.getElem?_cons_zero] at last
  constructor
  · rw [view_map ok.2.1 s,mapped_branch s x,given]
  · rw [view_map last s]
    change some ((x.map s).third, judgment d.labels (.app (x.map s).fn (x.map s).v) (x.map s).w) = _
    rw [given]

theorem bound_values {x : Args Nat} {t : Sub} {data : Args P}
    (ok : linked d r c x = true)
    (atRoot : d.view (Coverage.Schedule.request t r.inputs) = some (branch d.labels data)) :
    x.map t = data := by
  simp only [linked,decide_eq_true_eq] at ok
  rw [view_map ok.2.1 t,mapped_branch t x] at atRoot
  have eq := congrArg Prod.fst (Option.some.inj atRoot)
  suffices ∀ a b, (branch d.labels a).1 = (branch d.labels b).1 → a = b from this _ _ eq
  rintro ⟨⟩ ⟨⟩ eq
  simpa [branch,Args.list,Args.mk.injEq,and_assoc] using eq

open Coverage.Schedule (request learn Agree)

theorem transport {x : Args Nat} (extra : List Raw) (modelOK : d.valid p a = true)
    (site : linked d r c x = true)
    {m n f v w} (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (scope : e₃.Licensed (fun _ => False)) :
    let e := EvalAt.app e₁ e₂ e₃
    let table := atomsEval e ++ extra
    let tm := quoteTm d.labels table
    let s := assign x (values d.labels table e₁ e₂ e₃)
    d.view (request s r.inputs) = some (quoteEval d.labels table e,
      judgment d.labels (tm (.app m n)) (tm w)) ∧
    ∀ t, Agree s t (learn r.inputs) →
      let row := request t c.inputs
      let norm := rewrites d table row
      let read := interpret (symbols d.labels table)
      ∃ source, row[d.source]? = some source ∧
        read source = encode object (subst v f) ∧ Run (read source) (read (tm w)) ∧
        norm = row.set d.source (tm (subst v f)) ∧
        read (tm (subst v f)) = read source ∧
        norm[d.evidence]? = some (quoteEval d.labels table e₃) ∧
        Canonical p a (part norm a.input) (part norm a.domain) := by
  intro e table tm s
  have shape := site
  simp only [linked,decide_eq_true_eq] at shape
  have unique := shape.1
  have installed : x.map s = values d.labels table e₁ e₂ e₃ := recovers _ _ unique
  refine ⟨(child site installed).1,?_⟩
  intro t stable row norm read
  have fields : x.map t = values d.labels table e₁ e₂ e₃ :=
    bound_values site (by rw [Coverage.Schedule.request_eq stable]; exact (child site installed).1)
  obtain ⟨src,dst,proof⟩ := view_at (child site fields).2
  simp only [Model.valid,Bool.and_eq_true,decide_eq_true_eq] at modelOK
  obtain ⟨valid,_,input,ty,_,disjoint⟩ := modelOK
  have tags := valid
  simp only [grammar,Bool.and_eq_true] at tags
  have labels := tags.1.1.1.1.1
  let source := P.app (box d.labels table (closure f)) (tm v)
  change row[d.source]? = some source at src
  change row[d.target]? = some (tm w) at dst
  change row[d.evidence]? = some (quoteEval d.labels table e₃) at proof
  have fIn : closure f ∈ table := by simp [table,e,atomsEval]
  have hasArg : ∀ x ∈ atomsTm v, x ∈ table := by
    intro atom hit
    simp [table,e,atomsEval,hit]
  have hasValue : ∀ x ∈ atomsTm w, x ∈ table := by
    intro atom hit
    simp [table,e,atomsEval,hit]
  have betaStep : read source = encode object (subst v f) := by
    unfold read source tm
    rw [interpret,interpret_box fIn,interpret_term labels v hasArg,beta_index]
    rfl
  have run : Run (read source) (read (tm w)) := by
    rw [betaStep,show read (tm w) = _ from interpret_term labels w hasValue]
    exact forward object e₃ scope
  have replaces : norm = row.set d.source (tm (subst v f)) := by
    unfold norm rewrites
    rw [src]
    change row.set _ (reify _ _ (read source)) = _
    rw [betaStep,reify_encode]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at disjoint
  have kept : norm[d.evidence]? = some (quoteEval d.labels table e₃) := by
    rw [replaces,List.getElem?_set_ne disjoint.1.2,proof]
  have replay : read (tm (subst v f)) = read source := by
    rw [betaStep]
    exact interpret_term labels _ (fun x hx => by
      have available := source_known e₃ x hx
      simp [table,e,atomsEval,available])
  refine ⟨source,src,betaStep,run,replaces,replay,kept,?_⟩
  have sourceAt : norm[d.source]? = some (tm (subst v f)) := by
    rw [replaces,List.getElem?_set_self (List.getElem?_eq_some_iff.mp src).1]
  have targetAt : norm[d.target]? = some (tm w) := by
    rw [replaces,List.getElem?_set_ne disjoint.1.1,dst]
  simpa only [part,input,ty,judgment,rigid,act,assignment,kept,sourceAt,targetAt,
    Option.getD_some] using canonical valid table e₃ scope


theorem closed_eval (names table) {dest m v} (e : EvalAt dest m v) :
    Coverage.Schedule.Closed (quoteEval names table e) := by
  have tm (m) : Coverage.Schedule.vars (quoteTm names table m) = [] := closed_tm _ _ _
  induction e <;> simp_all [Coverage.Schedule.Closed,quoteEval,branch,Args.list,
    Coverage.Schedule.vars,rigid,box]

theorem located {x} (site : locate d r c = some x) : linked d r c x = true := by
  simp [locate,Option.bind_eq_some_iff,guard] at site
  exact site.choose_spec.2.2

-- Substitution under a nested lambda must shift the free object variable.
example : beta (encode (liftIndex object) (.lam (.var 1))) (encode object (.var 0)) =
    lambda (.var 2) := by rfl

#print axioms canonicalAt
#print axioms canonical
#print axioms spelling
#print axioms transport

end No.Stlc.Hoas.EvalScope

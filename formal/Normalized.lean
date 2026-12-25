import ScopedPremise
import OpenBlocks

/- Answer fidelity for the canonical STLC interpretation.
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
  guard (OpenBlocks.valid p roles q)
  return (roles,q)

-- All template constructors and block patterns use roles recovered at
-- their symbol positions. Changing the labels leaves recognition intact.
theorem spelling (p : Plan) (names : List String) (size : names.length = p.names.length) :
    recognize {p with names} = recognize p := by
  have same (ev ty : Axis) : checkApp {p with names} ev ty = checkApp p ev ty := by
    funext r
    simp only [checkApp,inspect,EvalScope.spelling p ev names size,
      Hoas.spelling p ty _ names size,EvalScope.Model.spelling _ p ev names size]
  simp only [recognize,same,OpenBlocks.valid]

variable {p : Plan} {ty : Axis} {roles : List String} {q : Grade}

private structure Model (p : Plan) (ty : Axis) (roles : List String) (q : Grade) : Prop where
  valid : Coverage.Schedule.accepts p = true
  world : OpenBlocks.valid p roles q = true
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
    obtain ⟨⟨l,hl,lit,lam⟩,world,rfl,rfl⟩ := rest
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
      exact ⟨ty,ok,world,⟨ev,axes,input,domain,_,_,_,grammar⟩,
        model_valid typing,order.symm.trans evIndex,
        ⟨l,hl,lit⟩,lam,r,mem,first,second,third,_,_,calls,typing,linked,shape⟩
    · contradiction
  · contradiction

variable {gs : Grades} {table : List Raw} {m n f v w : Term} {a b : Tp} {Γ : Context}

open OpenBlocks (dest granted)
variable {targets : List (Option Nat)}

-- The HOAS evaluation sees object addresses. Both the permission
-- and the result address come from the same checked context.
def addressed (targets : List (Option Nat)) (j : Nat) :=
  ∃ i, object i = j ∧ granted targets i

def resultAddress (targets : List (Option Nat)) (j : Nat) :=
  object (dest targets (j/2))

theorem evaluation_iff {y : Raw} :
    RunTo (resultAddress targets) (addressed targets) (encode object m) y ↔
      ∃ v, ∃ e : EvalAt (dest targets) m v, e.Licensed (granted targets) ∧ encode object v = y := by
  have comm (i) : resultAddress targets (object i) = object (dest targets i) := by
    rw [resultAddress,show object i / 2 = i by unfold object; omega]
  rw [runTo_iff comm]
  have atObject : addressed targets ∘ object = granted targets := by
    funext i
    apply propext
    constructor
    · rintro ⟨j,eq,h⟩
      have : i = j := by unfold object at eq; omega
      exact this.symm ▸ h
    · exact fun h => ⟨i,rfl,h⟩
  rw [atObject]

-- A single selected block connects all three judgments. The last
-- field yields the target typing, which may differ from the input.
structure Installed (p : Plan) (roles : List String) (gs : Grades) (Γ : Context)
    (table : List Raw) (targets : List (Option Nat)) (i : Nat) (a : Tp) : Prop where
  source : Γ[i]? = some a
  target : Γ[dest targets i]? = some a
  read : interpret (symbols roles table) (box roles table (.evaluation i)) = .evaluation i
  fields : ∃ g, gs[i]? = some g ∧ gs[dest targets i]? = some g ∧
    OpenBlocks.Installed p roles table i (dest targets i) a g (box roles table (.evaluation i))

inductive Fact (p : Plan) (roles : List String) (gs : Grades) (Γ : Context) (table : List Raw)
    (targets : List (Option Nat)) : P → P → Prop where
  | eval {i : Nat} {a : Tp} : Installed p roles gs Γ table targets i a →
      Fact p roles gs Γ table targets (box roles table (.evaluation i))
        (EvalScope.judgment roles (quoteTm roles table (.var i)) (quoteTm roles table (.var (dest targets i))))
  | source {i : Nat} {a : Tp} : Installed p roles gs Γ table targets i a →
      Fact p roles gs Γ table targets (box roles table (.var (i*2)))
        (ofType roles (quoteTm roles table (.var i)) (quoteTp roles a))
  | target {i : Nat} {a : Tp} : Installed p roles gs Γ table targets i a →
      Fact p roles gs Γ table targets (box roles table (.var (dest targets i*2)))
        (ofType roles (quoteTm roles table (.var (dest targets i))) (quoteTp roles a))

inductive Assumption (p : Plan) (roles : List String) (gs : Grades) (Γ : Context) (table : List Raw)
    (targets : List (Option Nat)) : Row → P → Prop where
  | entry {i : Nat} {a : Tp} : Installed p roles gs Γ table targets i a →
      Assumption p roles gs Γ table targets
        [quoteTm roles table (.var i),quoteTm roles table (.var (dest targets i)),quoteTp roles a,
          box roles table (.evaluation i),box roles table (.var (i*2))]
        (box roles table (.var (dest targets i*2)))

abbrev Supplied (p : Plan) (roles : List String) (gs : Grades) (Γ : Context) (table : List Raw)
    (targets : List (Option Nat)) :=
  ∀ i, granted targets i → ∃ a, Installed p roles gs Γ table targets i a

private theorem provision (world : OpenBlocks.AdmittedAt p roles gs table Γ targets)
    (avail : ∀ i, i < Γ.length → Raw.evaluation i ∈ table) :
    Supplied p roles gs Γ table targets := by
  intro i ok
  obtain ⟨a,g,src,out,x,y,decl⟩ := world.local_fields ok (box roles table (.evaluation i))
  exact ⟨a,src,out,interpret_box (avail _ (OpenBlocks.granted_bound world.scope ok)),g,x,y,decl⟩

private theorem supplied_typing (supply : Supplied p roles gs Γ table targets)
    (i : Nat) (a : Tp) (hit : Γ[i]? = some a) (live : granted targets i) :
    Fact p roles gs Γ table targets (box roles table (.var (2*i)))
      (ofType roles (quoteTm roles table (.var i)) (quoteTp roles a)) := by
  obtain ⟨b,installed⟩ := supply i live
  obtain rfl := Option.some.inj (hit.symm.trans installed.source)
  rw [Nat.mul_comm]
  exact .source installed

-- There is one permitted kind of change, witnessed by an actual typed
-- substitution. Record both the protected columns and the usage check.
structure Step (p : Plan) (ty : Axis) (roles : List String) (table : List Raw)
    (q : Grade) (gs : Grades) (Γ : Context) (targets : List (Option Nat)) (xs ys : Row) : Prop where
  witness : ∃ (a b : Tp) (f v : Term) (db : Of (a::Γ) f b) (dv : Of Γ v a), ∃ bits rest,
    NormalAt p ty roles table q gs db dv xs bits rest (Fact p roles gs Γ table targets) ∧
    ys = normalizeTyping roles table db dv xs ∧
    Levels.exec (layout gs) (project q (interpret (symbols roles table)
      (Coverage.Schedule.part ys ty.input))) (initial gs bits) = some rest
  protectedCols : Transport p (interpret (symbols roles table)) xs ys

abbrev Derives (p : Plan) (ty : Axis) (roles : List String) (table : List Raw) (q : Grade)
    (gs : Grades) (Γ : Context) (targets : List (Option Nat)) :=
  DerivesVia p (Step p ty roles table q gs Γ targets) (Assumption p roles gs Γ table targets)

private theorem atomic {rule : Row} {m v a} {e : EvalAt (dest targets) m v} {d : Of Γ m a} {y : P}
    (model : Model p ty roles q)
    (ok : ∃ r ∈ p.clauses, leaf rule r = true)
    (s : Coverage.Sub) (inst : rule.map (act s) = row roles table e d ++ [y]) :
    Derives p ty roles table q gs Γ targets (row roles table e d) y := by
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
    (e₁ : EvalAt (dest targets) m (.lam f)) (e₂ : EvalAt (dest targets) n v) (e₃ : EvalAt (dest targets) (subst v f) w)
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (dw : Of Γ w b) :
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
  let ev {m v} (e : EvalAt (dest targets) m v) := EvalScope.quoteEval roles table e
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
    (e₁ : EvalAt (dest targets) m (.lam f)) (e₂ : EvalAt (dest targets) n v) (e₃ : EvalAt (dest targets) (subst v f) w)
    (fixed : Stable gs (dest targets))
    (supply : Supplied p roles gs Γ table targets) (scope : e₃.Licensed (granted targets))
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (dw : Of Γ w b) {bits rest} (live : LiveAt q gs (.app d₁ d₂) bits rest)
    (available : ∀ x ∈ premiseAtoms db dv, x ∈ table)
    (left : Derives p ty roles table q gs Γ targets (row roles table e₁ d₁) (quoteOf roles table (.lam db)))
    (right : Derives p ty roles table q gs Γ targets (row roles table e₂ d₂) (quoteOf roles table dv))
    (child : Derives p ty roles table q gs Γ targets (row roles table e₃ (db.apply dv)) (quoteOf roles table dw)) :
    Derives p ty roles table q gs Γ targets (row roles table (.app e₁ e₂ e₃) (.app d₁ d₂))
      (quoteOf roles table dw) := by
  obtain ⟨r,mem,first,second,third,_,_,calls,profile,shape,matched⟩ := model.app
  obtain ⟨s,root,fn,arg,last,fnOut,argOut,childOut,out⟩ :=
    instantiated matched table e₁ e₂ e₃ d₁ d₂ db dv dw
  have normal := third_from (ks:=Coverage.Schedule.learn second.inputs) (s:=s) (t:=s)
    fixed profile shape (fun i hi => List.mem_append_left _ hi) (fun _ _ => rfl)
    e₁ e₂ d₁ d₂ db dv live available fnOut (by rw [arg]; rfl) argOut
    (canonical_typing model.typing table (db.apply dv) (supplied_typing supply)
      (.inr ⟨_,_,e₃,scope⟩))
  have step : Step p ty roles table q gs Γ targets (request s third.inputs)
      (normalizeTyping roles table db dv (request s third.inputs)) :=
    ⟨⟨_,_,_,_,db,dv,_,_,normal,rfl,normal.resources_after⟩,normal.transport model.order⟩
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
-- Each application propagates the actual residual. The unrestricted
-- signature restricts its own premises to reusable inputs. A bare
-- variable at the root can still consume a linear slot directly.
private theorem simulate (model : Model p ty roles q)
    {e : EvalAt (dest targets) m v} {d : Of Γ m a} {out : Of Γ v a} (h : Pres e d out)
    (shape : Fits gs Γ) (fixed : Stable gs (dest targets)) (scope : e.Licensed (granted targets)) :
    ∃ required : List Raw, ∀ table : List Raw, (∀ x ∈ required, x ∈ table) →
      Supplied p roles gs Γ table targets →
      ∀ bits rest, bits.length ≤ (Levels.keys (layout gs)).length →
        Levels.exec (layout gs) (project q (proof d)) (initial gs bits) = some rest →
        Derives p ty roles table q gs Γ targets (row roles table e d) (quoteOf roles table out) := by
  induction h with
  | @hyp i a hit result =>
    refine ⟨[],fun table _ supplied _ _ _ _ => ?_⟩
    obtain ⟨b,installed⟩ := supplied i scope
    obtain rfl := Option.some.inj (hit.symm.trans installed.source)
    exact .hyp (.entry installed)
  | @lit n =>
    refine ⟨[],fun table _ _ _ _ _ _ => ?_⟩
    exact atomic model model.lit (assignment [.symbol (2*n+1)]) rfl
  | @lam a f b db =>
    refine ⟨atomsOf (.lam db),fun table _ _ _ _ _ _ => ?_⟩
    exact atomic model model.lam (assignment [box roles table (EvalScope.closure f),
      quoteTp roles a,quoteTp roles b,box roles table (.abs (.abs (proof db)))]) rfl
  | @app m f e₁ a b d₁ db n v e₂ d₂ dv w e₃ dw _ _ _ left right last =>
    obtain ⟨l,ih₁⟩ := left scope.1
    obtain ⟨r,ih₂⟩ := right scope.2.1
    obtain ⟨z,ih₃⟩ := last scope.2.2
    refine ⟨l ++ r ++ z ++ premiseAtoms db dv,?_⟩
    intro table available supplied bits rest bound input
    simp only [List.forall_mem_append] at available
    obtain ⟨⟨⟨hl,hr⟩,hz⟩,fields⟩ := available
    have live := LiveAt.ofHead (d:=Of.app d₁ d₂) (by simp) shape bound input
    obtain ⟨mid,one,two⟩ := live_children_at d₁ d₂ live
    have three := live_third_at fixed e₁ e₂ d₁ d₂ db dv live
    have allowed : q ≠ .zero := by
      have valid := model.typing
      simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at valid
      exact valid.1.1.1.2.2.1
    exact apply_clause model e₁ e₂ e₃ fixed supplied scope.2.2 d₁ d₂ db dv dw live fields
      (ih₁ table hl supplied _ _ one.bound (one.exec allowed))
      (ih₂ table hr supplied _ _ two.bound (two.exec allowed))
      (ih₃ table hz supplied _ _ three.bound (three.exec allowed))

private theorem member (model : Model p ty roles q) (table : List Raw)
    (supply : Supplied p roles gs Γ table targets)
    (e : EvalAt (dest targets) m v) (d : Of Γ m a) (licensed : e.Licensed (granted targets)) :
    Coverage.Schedule.InputAt p (Fact p roles gs Γ table targets) (row roles table e d) := by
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
    exact EvalScope.canonicalAt grammar table e licensed
      (fun j grant => (supply j grant).elim (fun _ hit => .eval hit))
  · have typing := model.typing
    simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at typing
    rw [typing.1.1.1.2.2.2.1,typing.1.1.1.2.2.2.2.1]
    exact canonical_typing model.typing table d (supplied_typing supply) (.inr ⟨_,_,e,licensed⟩)

-- A fresh binder may have any object type even if an ambient slot
-- used a narrower alternative, such as a homogeneous function.
theorem underBinder {text} (ok : Coverage.Schedule.checkText text = some p)
    (recognized : recognize p = some (roles,q)) (openWorld : p.world ≠ [])
    (scope : OpenBlocks.allowsAt p roles gs Γ targets = true) (a : Tp) :
    OpenBlocks.allowsAt p roles (q::gs) (a::Γ) (OpenBlocks.liftTargets targets) = true := by
  simp [Coverage.Schedule.checkText,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,model⟩ := checked ok.2 recognized
  exact OpenBlocks.extendAt model.world openWorld scope a

-- An empty-world projection still requires an empty context. Otherwise
-- a local evaluation needs the entire selected block at its index.
theorem certified {text} {bits : Usage.Env} {rest : Levels.Levels} (ok : Coverage.Schedule.checkText text = some p)
    (recognized : recognize p = some (roles,q))
    (scope : OpenBlocks.allowsAt p roles gs Γ targets = true) (bound : bits.length ≤ (Levels.keys (layout gs)).length)
    (e : EvalAt (dest targets) m v) (d : Of Γ m a) (licensed : e.Licensed (granted targets))
    (input : Levels.exec (layout gs) (project q (proof d)) (initial gs bits) = some rest) :
    ∃ ty ∈ p.axes, typingAxis p ty roles q = true ∧ ∃ table, ∃ out : Of Γ v a,
      OpenBlocks.AdmittedAt p roles gs table Γ targets ∧
      Totality.run No.Stlc.Schedule.rules
        (No.Stlc.Schedule.rank (No.Stlc.Schedule.goalAt e d (OpenBlocks.typed scope)) + 1) (No.Stlc.Schedule.goalAt e d (OpenBlocks.typed scope)) =
        some out ∧
      Pres e d out ∧
      Coverage.Schedule.InputAt p (Fact p roles gs Γ table targets) (row roles table e d) ∧
      (Closed (quoteOf roles table out) ∧
        (Coverage.Schedule.Compatible p (Coverage.Schedule.target p (row roles table e d))
          (quoteOf roles table out) ∨ Fact p roles gs Γ table targets (quoteOf roles table out)
            (Coverage.Schedule.target p (row roles table e d)))) ∧
      interpret (symbols roles table) (quoteOf roles table d) = proof d ∧
      Derives p ty roles table q gs Γ targets (row roles table e d) (quoteOf roles table out) ∧
      interpret (symbols roles table) (quoteOf roles table out) = proof out ∧
      Levels.exec (layout gs) (project q (proof out))
        (initial gs bits) = some rest ∧
      (∀ i : Nat, gs[i]? = some .one →
        ((layout gs).length - 1 - 2*i ∈ rest ↔
          bits[index gs i]? = some true ∧ uses m i = 0)) := by
  simp [Coverage.Schedule.checkText,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨ty,model⟩ := checked ok.2 recognized
  obtain ⟨out,ran,post⟩ := No.Stlc.Schedule.complete (No.Stlc.Schedule.goalAt e d (OpenBlocks.typed scope))
  change Of Γ v a at out
  have h : Pres e d out := post
  have shape := OpenBlocks.shapeAt scope
  have fixed := OpenBlocks.stable scope
  obtain ⟨support,ih⟩ := simulate model h shape fixed licensed
  let evaluations := (List.range Γ.length).map Raw.evaluation
  let table := support ++ OpenBlocks.locals Γ ++ evaluations ++ EvalScope.atomsEval e ++ atomsOf d ++ atomsOf out
  have typing := model.typing
  simp only [typingAxis,Bool.and_eq_true,decide_eq_true_eq] at typing
  obtain ⟨names,_,allowed,_⟩ := typing.1.1.1
  obtain ⟨ev,axes,_⟩ := model.evaluation
  have world := OpenBlocks.admittedAt (table:=table) scope
    (fun i hi => by simp [table,hi])
  have supply : Supplied p roles gs Γ table targets :=
    provision world (fun i hit => by simp [table,evaluations,hit])
  have answer : Coverage.Schedule.Compatible p (Coverage.Schedule.target p (row roles table e d))
      (quoteOf roles table out) ∨ Fact p roles gs Γ table targets (quoteOf roles table out)
        (Coverage.Schedule.target p (row roles table e d)) := by
    rw [Coverage.Schedule.target,output_schema model.typing]
    rcases value_origin e licensed with ⟨self,covered⟩ | ⟨i,grant,eq⟩
    · exact .inl (compatible model.typing (canonical_at_eval model.typing table self out covered))
    · subst v
      obtain ⟨b,installed⟩ := supply i grant
      cases out with
      | hyp hit =>
        obtain rfl := Option.some.inj (hit.symm.trans installed.target)
        exact .inr (.target installed)
  refine ⟨ty,by simp [axes],model.typing,table,out,world,ran,h,member model table supply e d licensed,
    ⟨closed_of _ _ _,answer⟩,interpret_of names _ (fun i hi => by simp [table,hi]),
    ih table (fun x hx => by simp [table,hx]) supply _ _ bound input,
    interpret_of names _ (fun i hi => by simp [table,hi]),?_⟩
  rcases LiveAt.ofEval (d:=d) e shape bound input with live | ⟨i,rfl,rfl⟩
  · exact ⟨LiveAt.exec allowed (live.preserveAt e out fixed),
      fun i inside => LiveAt.retained (i:=i) allowed live inside⟩
  · exact ⟨readAt d out shape fixed bound input,fun _ inside => retained_hyp shape bound input inside⟩

-- (λz. z) (λx. f x) under f : base → base, y : base. The proof
-- captures f (level 3) and leaves y (level 1) for the caller.
namespace Capture
private def A := Tp.arr .base .base
private def ambient := [A,Tp.base]
private def close := Term.lam (.app (.var 1) (.var 0))
private def before := Term.app (.lam (.var 0)) close
private def typed : Of ambient before A :=
  .app (.lam (.hyp rfl)) (.lam (.app (.hyp rfl) (.hyp rfl)))
private def evaluated : EvalAt (dest [none,none]) before close := .app .lam .lam .lam
example {text p roles} (ok : Coverage.Schedule.checkText text = some p)
    (model : recognize p = some (roles,.one))
    (scope : OpenBlocks.allowsAt p roles [.one,.one] ambient [none,none] = true) :
    ∃ out : Of ambient close A, Pres evaluated typed out ∧
      Levels.exec (layout [.one,.one]) (project .one (proof out)) [3,1] = some [1] := by
  obtain ⟨_,_,_,_,out,_,_,post,_,_,_,_,_,used,_⟩ :=
    certified (bits:=[true,true]) (rest:=[1]) ok model scope (by decide)
      evaluated typed (by simp [evaluated,EvalAt.Licensed]) (by decide)
  exact ⟨out,post,used⟩

-- Capturing f twice is possible in the very same term if and only if
-- f can be reused. Its lexical position still counts for locating y.
private def twice := Term.lam (.app (.var 1) (.app (.var 1) (.var 0)))
private def input := Term.app (.lam (.var 0)) twice
private def twiceTyped : Of ambient input A :=
  .app (.lam (.hyp rfl)) (.lam (.app (.hyp rfl) (.app (.hyp rfl) (.hyp rfl))))
private def twiceEvaluated : EvalAt (dest [none,none]) input twice := .app .lam .lam .lam

example {text p roles} (ok : Coverage.Schedule.checkText text = some p)
    (model : recognize p = some (roles,.one))
    (scope : OpenBlocks.allowsAt p roles [.many,.one] ambient [none,none] = true) :
    ∃ out : Of ambient twice A, Pres twiceEvaluated twiceTyped out ∧
      Levels.exec (layout [.many,.one]) (project .one (proof out)) [1] = some [1] := by
  obtain ⟨_,_,_,_,out,_,_,post,_,_,_,_,_,used,_⟩ :=
    certified (bits:=[true]) (rest:=[1]) ok model scope (by decide)
      twiceEvaluated twiceTyped (by simp [twiceEvaluated,EvalAt.Licensed]) (by decide)
  exact ⟨out,post,used⟩

example : Levels.exec (layout [.one,.many]) (project .one (proof twiceTyped)) [3] = none := by decide
example : Levels.exec (layout [.one,.one]) (project .one (proof typed)) [1] = none := by decide
example : Levels.exec (layout [.one,.many]) (project .many (proof typed)) [3] = none := by decide
example : Levels.exec (layout [.many,.one]) (project .many (proof twiceTyped)) [1] = some [1] := by decide

-- Applying identity to an ambient variable reads the same evaluation
-- twice. The second and third requests share its preservation hypothesis,
-- and the resulting typing consumes just its own slot.
private def arg := Term.app (.lam (.var 0)) (.var 1)
private def runId : EvalAt (dest [none,some 1]) arg (.var 1) := .app .lam .hyp .hyp
private def typeId : Of [.base,.base] arg .base :=
  .app (a:=.base) (.lam (.hyp rfl)) (.hyp rfl)

example {text p roles} (ok : Coverage.Schedule.checkText text = some p)
    (model : recognize p = some (roles,.one))
    (scope : OpenBlocks.allowsAt p roles [.one,.one] [.base,.base] [none,some 1] = true) :
    ∃ out : Of [.base,.base] (.var 1) .base, Pres runId typeId out ∧
      Levels.exec (layout [.one,.one]) (project .one (proof out)) [3,1] = some [3] := by
  obtain ⟨_,_,_,_,out,_,_,post,_,_,_,_,_,used,_⟩ :=
    certified (bits:=[true,true]) (rest:=[3]) ok model scope (by decide)
      runId typeId (by simp [runId,EvalAt.Licensed,granted,dest]) (by decide)
  exact ⟨out,post,used⟩

-- A variable reached only by the substituted third premise must still
-- have its own local evaluation and preservation fields.
private def after : Eval (.app (.lam (.var 1)) (.num 0)) (.var 0) := .app .lam .lit .hyp
example (policy : Nat → Prop) : after.Licensed policy ↔ policy 0 := by
  simp [after,EvalAt.Licensed]
example : Levels.exec (layout [.many,.one]) (project .many (proof typeId)) [1] = none := by decide
example : Levels.exec (layout [.many,.one]) (project .many (.var 2)) [1] = some [] := by decide

-- (λz. λb. f (z b)) x reduces to λb. f (y b). The input and output
-- each spend the linear f, leave the fourth slot and use different
-- reusable hypotheses. No premise evaluates y.
private def slots : List (Option Nat) := [none,some 0,none,none]
private def grades : Grades := [.many,.many,.one,.one]
private def ctx := [A,A,A,Tp.base]
private def call := Term.app
  (.lam (.lam (.app (.var 4) (.app (.var 1) (.var 0))))) (.var 1)
private def answer := Term.lam (.app (.var 3) (.app (.var 1) (.var 0)))
private def execute : EvalAt (dest slots) call answer := .app .lam .hyp .lam
private def derivation : Of ctx call A :=
  .app (a:=A) (.lam (.lam (.app (a:=.base) (.hyp rfl)
    (.app (a:=.base) (.hyp rfl) (.hyp rfl))))) (.hyp rfl)

example {text p roles} (ok : Coverage.Schedule.checkText text = some p)
    (model : recognize p = some (roles,.one))
    (scope : OpenBlocks.allowsAt p roles grades ctx slots = true) :
    ∃ out : Of ctx answer A, Pres execute derivation out ∧
      Levels.exec (layout grades) (project .one (proof out)) [3,1] = some [1] := by
  obtain ⟨_,_,_,_,out,_,_,post,_,_,_,_,_,used,_⟩ :=
    certified (bits:=[true,true]) (rest:=[1]) ok model scope (by decide)
      execute derivation (by simp [execute,EvalAt.Licensed,granted,slots]) (by decide)
  exact ⟨out,post,used⟩

-- Substitution into λz.z exposes y as an evaluated head. An x→y
-- grant alone cannot supply the extra y→y evaluation.
private def needsY : EvalAt (dest slots) arg (.var 0) := .app .lam .hyp .hyp
example : ¬needsY.Licensed (granted slots) := by
  simp [needsY,EvalAt.Licensed,granted,slots,dest]

-- Even with both bits live, two different linear reads have different
-- residuals. The general obstruction is read_iff.
example : Levels.exec (layout [.one,.one]) (project .one (.var 2)) [3,1] = some [3] := by decide
example : Levels.exec (layout [.one,.one]) (project .one (.var 0)) [3,1] = some [1] := by decide
end Capture

#print axioms spelling
#print axioms evaluation_iff
#print axioms underBinder
#print axioms certified
end No.Stlc.Hoas.Normalized

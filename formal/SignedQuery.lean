import QueryRows

/- A scalar application exposes the LF goal arguments first, then the
   supplied preimage variables in first-occurrence order. The two
   coordinate sets can overlap. Only direct variables impose aliasing. -/
namespace No.SignedText

namespace Calc

-- Initial indices are query-local. A source underscore always allocates
-- a new variable, including when the enclosing arithmetic repeats.
private structure Names where
  count : Nat := 0
  seen : Std.HashMap String Nat := {}

private abbrev Read := StateT Names Option

private def variableAt (s : String) : Read Calc := do
  guard (LFSyntax.variableName s)
  let ns ← get
  if s ≠ "_" then
    if let some i := ns.seen[s]? then return .var i
  set (⟨ns.count+1,if s = "_" then ns.seen else ns.seen.insert s ns.count⟩ : Names)
  return .var ns.count

private def precedence : String → Nat
  | "*" => 2
  | "+" | "-" => 1
  | _ => 0

-- Prefix add and mul resolve by the known operand sorts. The infix
-- search operators keep their own names in the public ANF rows.
private def knownInt : Calc → Bool
  | .var _ => false
  | .lit _ n => !n
  | .widen _ => true
  | .bin _ force x y => force || x.knownInt || y.knownInt

mutual
  private def term : Nat → List String → Read (Calc × List String)
    | 0, _ | _, [] => failure
    | fuel+1, "(" :: rest => do
      match rest with
      | "-" :: digits :: ")" :: tail =>
        let z ← integer digits
        guard (z ≥ 0)
        return (.lit (-z) false,tail)
      | "of_nat" :: args =>
        let (x, ")" :: tail) ← term fuel args | failure
        return (.widen x,tail)
      | name :: args =>
        if name ∈ ["add","int_add","mul","int_mul","sub"] then
          let (x,more) ← term fuel args
          let (y,")"::tail) ← term fuel more | failure
          let op := if name == "sub" then Op.sub else if name == "add" || name == "int_add"
            then Op.add else Op.mul
          let signed := (name != "add" && name != "mul") || x.knownInt || y.knownInt
          return (.bin op signed x y,tail)
        let (x,more) ← term fuel rest
        let (result,")"::tail) ← infixes fuel 1 x more | failure
        return (result,tail)
      | [] => failure
    | _+1, s :: tail => do
      if let some z := integer s then return (.lit z true,tail)
      return (← variableAt s,tail)
  private def infixes : Nat → Nat → Calc → List String → Read (Calc × List String)
    | 0,_,_,_ => failure
    | _+1,_,x,[] => return (x,[])
    | fuel+1,low,x,s::tail => do
      let level := precedence s
      if level < low then return (x,s::tail)
      let op := if s == "*" then Op.mul else if s == "+" then Op.add else Op.sub
      let (r,more) ← term fuel tail
      let (y,rest) ← infixes fuel (level+1) r more
      infixes fuel low (.bin op false x y) rest
end

def fields (d : Declaration) : Option (Array Calc × Nat) := do
  let mut names : Names := {}
  let mut xs := d.fields
  let mut result := #[]
  for _ in d.sorts do
    let ((x,tail),next) ← term 256 xs names
    names := next
    xs := tail
    result := result.push x
  guard (xs = ["."])
  return (result,names.count)

def variables : Calc → List Nat
  | .var i => [i]
  | .lit .. => []
  | .widen t => t.variables
  | .bin _ _ x y => x.variables ++ y.variables

-- An explicit cast can surround a direct variable, literal or calculation.
def inner : Calc → Calc
  | .widen t => t
  | x => x

def cast : Calc → Bool
  | .widen _ => true
  | _ => false

def remap (slots : Array Nat) : Calc → Option Calc
  | .var i => return .var (← slots[i]?)
  | .lit z n => some (.lit z n)
  | .widen x => return .widen (← remap slots x)
  | .bin op s x y => return .bin op s (← remap slots x) (← remap slots y)

end Calc

structure Equation where
  output : Nat
  natural : Bool
  expr : Calc

-- The graph uses the family telescope. The generated arithmetic query
-- also includes the erased inputs. A variable used in both places is
-- pinned to its first direct occurrence.
structure Application where
  family : Declaration
  args : Array Arg
  equations : List Equation
  casts : Array Bool
  rows : List String

namespace Application

def arity (d : Application) := d.family.sorts.size
def shown (d : Application) (a : Array Int) := a.extract 0 d.arity
def hidden (d : Application) (a : Array Int) := a.extract d.arity a.size

def base (args : Array Arg) (i : Nat) := (args[i]?.map Arg.natural).getD false

-- A directly bound integer keeps its sort, even when its value is
-- positive. A purely hidden operand has a sort determined by its sign.
def native (d : Application) (a : Array Int) (i : Nat) :=
  match d.args[i]? with
  | some x => if x.origin < d.arity then x.natural else decide (0 ≤ a[i]?.getD 0)
  | none => false

-- An equality between signed integers. A cast is computationally
-- inert but its immediate argument must be nonnegative.
def rules (args : Array Arg) (e : Equation) : List Atom :=
  let f := base args
  ⟨.arg e.output e.natural,e.expr.operand f,false,false,true⟩ ::
    e.expr.casts.map fun x => ⟨x.operand f,.lit 0 true,false,true,true⟩

def query (d : Application) : Query :=
  ⟨d.family.name,d.args,d.family.atoms ++ (d.equations.flatMap (rules d.args)).toArray⟩

private def exprFits (n : Nat) : Expr → Bool
  | .arg i => decide (i < n)
  | .lit _ => true
  | .bin _ x y => exprFits n x && exprFits n y

-- Validate the projected references once, before any plan is built.
private def typed (args : Array Arg) (e : Equation) : Bool :=
  (e.expr.require e.natural).any fun ids => ids.all (base args)

def ready (d : Application) : Bool :=
  (d.equations.all (fun e => decide (e.output < d.arity))) &&
  decide (d.arity ≤ d.args.size) &&
  (d.args.all fun a => d.args[a.origin]?.any fun b => b.origin == a.origin && b.value == a.value) &&
  (d.equations.all (typed d.args)) &&
  (d.query.atoms.all fun t => exprFits d.args.size t.left && exprFits d.args.size t.right)

private def layout (d : Declaration) (fields : Array Calc) (count : Nat) :
    Option Application := do
  let mut args : Array Arg := #[]
  let mut direct : Std.HashMap Nat (Nat × Bool) := {}
  let mut required : Std.HashSet Nat := ∅
  let mut used : Std.HashSet Nat := ∅
  let mut calculations := #[]
  for (t,n) in fields.zip d.sorts do
    let j := args.size
    let needed ← t.require n
    for i in needed do required := required.insert i
    match t.inner with
    | .lit z _ => args := args.push ⟨n,some z,j⟩
    | .var i =>
      let domain := t.cast || n
      let (index,prior) := direct.getD i (j,domain)
      guard (domain = prior)
      args := args.push ⟨domain,none,index⟩
      direct := direct.insert i (index,domain)
    | .bin .. =>
      for i in t.variables do used := used.insert i
      calculations := calculations.push (j,n,t)
      args := args.push ⟨n,none,j⟩
    | .widen _ => failure
  let mut slots := #[]
  for i in [:count] do
    if used.contains i then
      slots := slots.push args.size
      let (origin,domain) := direct.getD i (args.size,required.contains i)
      args := args.push ⟨domain,none,origin⟩
    else
      let (j,_) ← direct[i]?
      slots := slots.push j
  let eqs ← calculations.toList.mapM fun (i,n,t) => do
    return Equation.mk i n (← t.remap slots)
  let result := Application.mk d args eqs (fields.map Calc.cast) (queryRows d.name count fields)
  guard result.ready
  return result

def parse (source : String) (allowAll : Bool := false) : Option Application := do
  let d ← declaration source allowAll
  let (fields,n) ← Calc.fields d
  layout d fields n

private theorem expr_ok {n t} (h : exprFits n t = true) : Expr.Scoped n t := by
  induction t <;> simp_all [exprFits,Expr.Scoped]

theorem wellScoped {d : Application} (ok : d.ready = true) : d.query.Scoped := by
  simp only [ready,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem] at ok
  refine ⟨?_,fun t h => ⟨expr_ok (ok.2 t h).1,expr_ok (ok.2 t h).2⟩⟩
  intro x hx
  have hit := ok.1.1.2 x hx
  simpa [Option.any_eq_true,beq_iff_eq] using hit

-- The graph comparison uses the original fields, before preimage
-- variables are relocated into the suffix of the record.
theorem parsed {source allowAll d} (ok : parse source allowAll = some d) :
    declaration source allowAll = some d.family ∧ d.ready = true ∧
    ∃ xs count, Calc.fields d.family = some (xs,count) ∧
      d.rows = queryRows d.family.name count xs ∧ d.casts = xs.map Calc.cast := by
  simp [parse,Option.bind_eq_some_iff] at ok
  obtain ⟨family,read,fields,count,initial,built⟩ := ok
  unfold layout at built
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨read,by simpa [guard] using guarded,fields,count,initial,rfl,rfl⟩

-- Successful field elaboration retains a visible prefix in the
-- original declaration order. An explicit widening may strengthen a
-- signed variable's local domain, but never weakens a natural one.
private theorem fields_size {f xs n} (ok : Calc.fields f = some (xs,n)) :
    xs.size = f.sorts.size := by
  unfold Calc.fields at ok
  obtain ⟨⟨names,out,tail⟩,start,rest⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨_,rfl,rfl⟩ := rest
  rw [← Array.forIn_toList] at start
  have done := forIn_ok start (fun k state => state.2.1.size + k = f.sorts.size)
  simp only [Nat.add_zero] at done
  apply done
  · simp
  rintro a ⟨_,_,_⟩ k t prev hit
  obtain ⟨⟨_,_⟩,_,last⟩ := Option.bind_eq_some_iff.mp hit
  simp at last
  subst t
  simp at prev ⊢
  omega

private theorem loop_map {α β γ : Type} {xs : List α} {init out : β}
    {f : α → β → Option (ForInStep β)} (ok : forIn xs init f = some out)
    (project : β → List γ) (field : α → γ)
    (valid : β → Prop) (initial : valid init)
    (step : ∀ x s t, valid s → f x s = some t →
      ∃ u, t = .yield u ∧ valid u ∧ project u = project s ++ [field x]) :
    valid out ∧ project out = project init ++ xs.map field := by
  induction xs generalizing init with
  | nil => simp at ok; simp [← ok,initial]
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨t,h,finish⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,rfl,next,eq⟩ := step x init t initial h
    obtain ⟨done,h⟩ := ih finish next
    exact ⟨done,by simp [h,eq]⟩

private def localDomain (p : Calc × Bool) :=
  match p.1.inner with
  | .var _ => p.1.cast || p.2
  | _ => p.2

-- Only a computed field has a defining equation. Its address remains
-- free and canonical when later fields and private inputs are appended.
private def Output (args : Array Arg) (i : Nat) :=
  ∃ arg, args[i]? = some arg ∧ arg.origin = i ∧ arg.value = none

private def Pending (args : Array Arg) (cs : Array (Nat × Bool × Calc)) :=
  ∀ p ∈ cs, Output args p.1

private theorem Pending.push {args cs} (old : Pending args cs) (a : Arg) :
    Pending (args.push a) cs := by
  intro p member
  obtain ⟨v,hit,good⟩ := old _ member
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  exact ⟨_,Array.getElem?_push_lt lt,good⟩

private theorem maps_output {args : Array Arg} {xs : List (Nat × Bool × Calc)}
    {es : List Equation} {f : Nat × Bool × Calc → Option Equation}
    (kept : ∀ p ∈ xs, Output args p.1)
    (step : ∀ p e, f p = some e → e.output = p.1)
    (mapped : xs.mapM f = some es) {e} (mem : e ∈ es) : Output args e.output := by
  induction xs generalizing es with
  | nil => simp at mapped; subst es; contradiction
  | cons h t ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at mapped
    obtain ⟨x,hx,more,rest,rfl⟩ := mapped
    obtain ⟨old,tail⟩ := List.forall_mem_cons.mp kept
    rcases List.mem_cons.mp mem with found | pos
    · rw [found,step _ _ hx]; exact old
    · exact ih tail rest pos

private theorem positions {source allowAll d} (ok : parse source allowAll = some d) :
    (∀ i, d.family.sorts[i]? = some true → base d.args i = true) ∧
    ∀ e ∈ d.equations, Output d.args e.output := by
  simp [parse,Option.bind_eq_some_iff] at ok
  obtain ⟨decl,_,xs,n,fields,built⟩ := ok
  unfold layout at built
  obtain ⟨⟨args,cs,direct,req,used⟩,start,rest⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at rest
  obtain ⟨⟨all,slots⟩,final,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  obtain ⟨eqs,map,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have first : Pending args cs ∧
      args.toList.map Arg.natural = (xs.zip decl.sorts).toList.map localDomain := by
    rw [← Array.forIn_toList] at start
    apply loop_map start (fun s => s.1.toList.map Arg.natural) localDomain
      (fun s => Pending s.1 s.2.1)
    · simp [Pending]
    rintro ⟨t,n⟩ ⟨a,c,u,r,v⟩ out prior hit
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
    dsimp only at next prior
    split at next
    · next h =>
      simp at next; subst out
      exact ⟨_,rfl,prior.push _,by simp [localDomain,h]⟩
    · next h =>
      simp [Option.bind_eq_some_iff] at next
      obtain ⟨_,rfl⟩ := next
      exact ⟨_,rfl,prior.push _,by simp [localDomain,h]⟩
    · next h =>
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp next
      simp at done; subst out
      refine ⟨_,rfl,?_,by simp [localDomain,h]⟩
      intro p mem
      rcases Array.mem_push.mp mem with old | rfl
      · exact prior.push _ _ old
      · exact ⟨⟨n,none,a.size⟩,by simp,rfl,rfl⟩
    · contradiction
  let natural := fun a => ∀ i, decl.sorts[i]? = some true → base a i = true
  have saved : Pending all cs ∧ natural all := by
    rw [Std.Range.forIn_eq_forIn_range'] at final
    apply forIn_ok final (fun _ s => Pending s.1 cs ∧ natural s.1)
    · refine ⟨first.1,?_⟩
      intro i yes
      have lt := (Array.getElem?_eq_some_iff.mp yes).choose
      have x : i < xs.size := by rw [fields_size fields]; exact lt
      have atI := congrArg (fun ls => ls[i]?) first.2
      have both : i < (xs.zip decl.sorts).size := by simp [Nat.lt_min,x,lt]
      have n := (Array.getElem?_eq_some_iff.mp yes).choose_spec
      simp only [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem both,
        Array.getElem_zip,n,Option.map_some] at atI
      simp [base,atI,localDomain]
      split <;> rfl
    rintro j ⟨a,s⟩ _ out prior hit
    dsimp only at hit prior
    split at hit
    · simp at hit; subst out
      refine ⟨prior.1.push _,?_⟩
      intro i yes
      have old := prior.2 i yes
      have lt : i < a.size := by
        apply Nat.lt_of_not_ge
        intro out
        simp [base,Array.getElem?_eq_none out] at old
      change base (a.push _) i = true
      simpa only [base,Array.getElem?_push_lt lt,Array.getElem?_eq_getElem lt] using old
    · obtain ⟨⟨j,z⟩,_,done⟩ := Option.bind_eq_some_iff.mp hit
      simp at done; subst out; exact prior
  refine ⟨saved.2,?_⟩
  intro e member
  have kept : ∀ p ∈ cs.toList, Output all p.1 := by simpa [Pending] using saved.1
  change e ∈ eqs at member
  refine maps_output kept ?_ map member
  rintro ⟨i,n,t⟩ e hit
  simp [Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,rfl⟩ := hit
  rfl

theorem declared_natural {source allowAll d} (ok : parse source allowAll = some d)
    {i : Nat} (natural : d.family.sorts[i]? = some true) : base d.args i = true :=
  (positions ok).1 i natural

theorem parsed_output {source allowAll d} (ok : parse source allowAll = some d)
    {e} (member : e ∈ d.equations) :
    ∃ arg, d.args[e.output]? = some arg ∧ arg.origin = e.output ∧ arg.value = none :=
  (positions ok).2 e member

#print axioms declared_natural
#print axioms parsed_output

theorem legal {source allowAll d} (ok : parse source allowAll = some d) :
    declaration source allowAll = some d.family ∧ d.ready = true :=
  ⟨(parsed ok).1,(parsed ok).2.1⟩

private theorem nonnegative {d : Application} {a : Array Int} (ok : Statement d.query a)
    {i} (yes : base d.args i = true) : native d a i = true := by
  unfold base at yes
  cases hit : d.args[i]? with
  | none => simp [hit] at yes
  | some arg =>
    simp [hit] at yes
    have bound : i < d.query.args.size := (Array.getElem?_eq_some_iff.mp hit).choose
    have lt : i < a.size := ok.1 ▸ bound
    have mem : (arg,a[i]) ∈ d.query.args.zip a := by
      have inside : i < (d.query.args.zip a).size := by simp; omega
      have pair := Array.getElem_mem inside
      rw [Array.getElem_zip] at pair
      rw [← (Array.getElem?_eq_some_iff.mp hit).choose_spec]
      exact pair
    have pos := (ok.2.1 _ mem).1 yes
    simp [native,hit,yes,lt,pos]

-- All hidden coordinates of an accepted record are interpreted at
-- their runtime sorts. An expression used twice must pass both demands.
theorem computed {d : Application} {a : Array Int}
    (ready : d.ready = true) (stmt : Statement d.query a)
    (e : Equation) (mem : e ∈ d.equations) :
    ∃ value n, (shown d a)[e.output]? = some value ∧
      e.expr.run (d.native a) a = some (value,n) ∧ (e.natural = true → n = true) := by
  simp only [Application.ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ready
  have within := ready.1.1.1.1 e mem
  have count : d.args.size = a.size := stmt.1
  have length := ready.1.1.1.2
  have req := ready.1.2 e mem
  simp only [typed,Option.any_eq_true,List.all_eq_true] at req
  obtain ⟨ids,pass,natural⟩ := req
  have valid (t) (hit : t ∈ rules d.args e) : Atom.holds a t :=
    stmt.2.2 t (Array.mem_append.mpr (.inr (by simp; exact ⟨e,mem,hit⟩)))
  have eq : a[e.output]?.getD 0 = (e.expr.operand (d.native a)).erase.eval a := by
    rw [Calc.erase e.expr (d.native a) (base d.args)]
    simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval] using
      valid _ (List.mem_cons_self ..)
  have casts (x) (hit : x ∈ e.expr.casts) : 0 ≤ (x.operand (d.native a)).erase.eval a := by
    rw [Calc.erase x (d.native a) (base d.args)]
    simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval] using
      valid _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hit,rfl⟩))
  obtain ⟨n,value,accept⟩ := (Calc.correct pass (d.native a) a).mpr
    ⟨fun i h => nonnegative stmt (natural i h),casts⟩
  refine ⟨_,n,?_,value,accept⟩
  rw [← eq]
  have inAnswer : e.output < a.size := by omega
  simp [shown,Array.getElem?_extract,inAnswer]; omega

-- The source declaration remains scoped over the visible arguments.
-- Appending hidden inputs cannot affect an occurrence in the body.
private theorem prefix_eval (a : Array Int) {n e} (ok : Expr.Scoped n e) :
    Expr.eval (a.extract 0 n) e = Expr.eval a e := by
  induction e with
  | arg i =>
    change i < n at ok
    simp [Expr.eval,Array.getElem?_extract]
    split
    · rfl
    · rw [Array.getElem?_eq_none (by omega)]
  | lit => rfl
  | bin _ _ _ l r => rw [Expr.eval,Expr.eval,l ok.1,r ok.2]

theorem visible {source allowAll d a} (read : parse source allowAll = some d) (stmt : Statement d.query a) :
    d.arity = (d.shown a).size ∧ ∀ t ∈ d.family.atoms, Atom.holds (d.shown a) t := by
  obtain ⟨decl,ready⟩ := legal read
  simp only [Application.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
  have len : d.args.size = a.size := stmt.1
  have enough := ready.1.1.1.2
  refine ⟨by simp [shown]; omega,?_⟩
  intro t mem
  obtain ⟨left,right⟩ := declaration_scoped decl t mem
  have valid := stmt.2.2 t (Array.mem_append.mpr (.inl mem))
  unfold Atom.holds shown arity
  rw [prefix_eval a left,prefix_eval a right]
  exact valid

-- This relation uses only the original family, explicit argument
-- bindings and the operational interpretation of query expressions.
def Realizes (d : Application) (a : Array Int) :=
  d.args.size = a.size ∧ Bindings d.args a ∧
  (d.arity = (d.shown a).size ∧ ∀ t ∈ d.family.atoms, t.holds (d.shown a)) ∧
  ∀ e ∈ d.equations, ∃ value n, (d.shown a)[e.output]? = some value ∧
    e.expr.run (d.native a) a = some (value,n) ∧ (e.natural = true → n = true)

theorem realizes_iff {source allowAll d a} (read : parse source allowAll = some d) :
    Statement d.query a ↔ d.Realizes a := by
  obtain ⟨decl,ready⟩ := legal read
  constructor
  · intro stmt
    exact ⟨stmt.1,stmt.2.1,visible read stmt,computed ready stmt⟩
  rintro ⟨size,bindings,⟨_,holds⟩,runs⟩
  refine ⟨size,bindings,?_⟩
  intro t mem
  rcases Array.mem_append.mp mem with prior | generated
  · obtain ⟨l,r⟩ := declaration_scoped decl t prior
    have yes := holds t prior
    unfold Atom.holds shown arity at yes
    rw [prefix_eval a l,prefix_eval a r] at yes
    exact yes
  simp only [List.mem_toArray,List.mem_flatMap] at generated
  obtain ⟨e,eqn,rule⟩ := generated
  obtain ⟨z,n,val,hit,sort⟩ := runs e eqn
  have eq := (Calc.run_value hit).1
  rcases List.mem_cons.mp rule with rfl | cast
  · simp [shown,Array.getElem?_extract] at val
    rw [Calc.erase e.expr (d.native a) (base d.args)] at eq
    simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval,val.2] using eq
  · obtain ⟨c,inside,rfl⟩ := List.mem_map.mp cast
    simp only [Application.ready,Bool.and_eq_true,List.all_eq_true] at ready
    have req := ready.1.2 e eqn
    simp only [typed,Option.any_eq_true] at req
    obtain ⟨_,pass,_⟩ := req
    rw [eq] at hit
    have pos := ((Calc.correct pass (d.native a) a).mp ⟨n,hit,sort⟩).2 c inside
    rw [Calc.erase c (d.native a) (base d.args)] at pos
    simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval] using pos

theorem rejoin (d : Application) (a : Array Int) : d.shown a ++ d.hidden a = a := by
  simp [shown,hidden,Array.extract_append_extract,Nat.le_max_right]

#print axioms realizes_iff
#print axioms rejoin
#print axioms wellScoped
#print axioms parsed
#print axioms computed
#print axioms visible
end Application

-- Consumers of the unprojected integer statement use the same argument
-- reader as the signed plan and the bounded census.
def parse (source : String) (allowAll : Bool := false) : Option Query :=
  (Application.parse source allowAll).map Application.query

theorem parse_scoped {source allowAll q} (ok : parse source allowAll = some q) : q.Scoped := by
  obtain ⟨d,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Application.wellScoped (Application.legal read).2

#print axioms parse_scoped
end No.SignedText

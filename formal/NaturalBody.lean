import LocalNatural
import LocalLayout
import FindText

/- Arithmetic bodies of transparent natural families. All names are
   resolved in lexical scope before any query substitution or wire
   allocation. Marking a value preserves the family arity. -/
namespace No.NaturalBody
open Index LocalNatural LocalLayout

private inductive Entry where
  | slot (i : Nat)
  | pending
  | ready (f : Template)

private structure Scope where
  width : Nat := 0
  table : Std.HashMap String Entry := ∅

private def bind (scope : Scope) (params : List String) : Scope := Id.run do
  let mut env := scope
  for x in params do
    env := ⟨env.width + 1,env.table.insert x (.slot env.width)⟩
  return env

-- Failed forward lookups also spend work. The state is outside the
-- optional result, so postponing a binding cannot rewind the budget.
private abbrev Read := OptionT (StateM Nat)

private def debit (cost : Nat) : Read Unit := do
  let n ← get
  set (n-cost)
  guard (cost ≤ n)

private def fromOption (value : Option α) : Read α :=
  match value with
  | some a => pure a
  | none => failure

-- Predeclare the whole group, shadowing earlier slots and primitives.
-- A definition becomes callable only after checking its entire body.
-- Thus a cycle, even an unused one, leaves unresolved entries.
private def resolve (scope : Scope) (group : List Binding)
    (read : Scope → List String → Read (Ix × List String)) : Read Scope := do
  let mut table := scope.table
  let mut seen : Std.HashSet String := ∅
  for decl in group do
    debit 1
    guard (!seen.contains decl.name)
    seen := seen.insert decl.name
    table := table.insert decl.name .pending
  guard (!table.contains "nat" || !(group.any (·.typed)))
  let mut pending := group
  for _ in group do
    let mut later := #[]
    let mut progress := false
    for decl in pending do
      debit 1
      let env := bind {scope with table} decl.args
      let trial ← (some <$> read env decl.body) <|> pure none
      match trial with
      | some (x,[]) =>
        let f ← fromOption (define scope.width decl.args.length x)
        table := table.insert decl.name (.ready f)
        progress := true
      | some _ => failure
      | none => later := later.push decl
    if later.isEmpty then return {scope with table}
    guard progress
    pending := later.toList
  guard pending.isEmpty
  return scope

-- At the head of a local body or parenthesized application consume the
-- declared arity. A term in argument position must be an atom or group.
private def term : Nat → Scope → Bool → List String → Read (Ix × List String)
  | 0,_,_,_ | _,_,_,[] => failure
  | n+1,env,_, "("::rest => do
    debit 1
    let (x,")"::tail) ← term n env true rest | failure
    return (x,tail)
  | n+1,env,head,"let"::rest => do
    debit 1
    guard head
    let (defs,"in"::after) ← fromOption (group rest) | failure
    let ctx ← resolve env defs (fun s => term n s true)
    term n ctx true after
  | n+1,env,head,name::rest => do
    debit 1
    match env.table[name]? with
    | some .pending => failure
    | some (.slot i) => return (.var i,rest)
    | some (.ready f) =>
      guard (head || f.arity == 0)
      let mut args := #[]
      let mut tail := rest
      for _ in [:f.arity] do
        let (arg,after) ← term n env false tail
        args := args.push arg
        tail := after
      let body ← fromOption (LocalNatural.apply f env.width args.toList)
      debit (nodes body)
      return (body,tail)
    | none =>
      if name == "add" || name == "mul" then
        guard head
        let (x,more) ← term n env false rest
        let (y,tail) ← term n env false more
        return (if name == "add" then .add x y else .mul x y,tail)
      return (.lit (← fromOption name.toNat?),rest)

private def operand (scope : Scope) (fuel : Nat) (xs : List String) : Read (Ix × List String) := do
  let (value,tail) ← term fuel scope false xs
  guard (charge 256 32768 value).isSome
  return (value,tail)

private def proposition : Nat → Scope → List String → Read Ty
  | 0,_,_ => failure
  | n+1,scope,"let"::rest => do
    debit 1
    let (defs,"in"::after) ← fromOption (group rest) | failure
    let ctx ← resolve scope defs (fun s => term n s true)
    proposition n ctx after
  | n+1,scope,body => do
    let (ty,[]) ← FindText.formulaWith scope.table.contains
      (fun fuel => operand scope (min n fuel)) (body.length*3+4) body | failure
    return ty

-- A trailing where encloses the right-hand lambda. Only equation-head
-- parameters are already visible when its local declarations are read.
private def outer (params : List String) (lhs : Bool) (b : Body) :=
  let scope := if lhs then bind {} params else {}
  (resolve scope b.bindings (fun s => term 256 s true)).run.run 32768

abbrev Names := List (String × Ix)

-- Recover the checked value at the declaration, never by walking
-- occurrences in the possibly shadowing main expression.
private def expose (params : List String) (ctx : Scope) (decl : Binding) :
    Option (String × Ix) := do
  guard (decl.args.isEmpty && !params.contains decl.name)
  let some (.ready f) := ctx.table[decl.name]? | failure
  let value ← LocalNatural.apply f params.length []
  return (decl.name,value)

def readNamed (params : List String) (lhs : Bool) (b : Body) : Option (Ty × Names) := do
  let (some ctx,fuel) := outer params lhs b | failure
  let scope := if lhs then ctx else bind ctx params
  let ty ← (proposition 256 scope b.main).run.run fuel |>.1.filter (Ty.fits params.length)
  let names ← (b.bindings.filter (·.published)).mapM (expose params ctx)
  return (ty,names)

def read (params : List String) (lhs : Bool) (b : Body) : Option Ty :=
  (readNamed params lhs b).map Prod.fst

-- This relation ties a template to the final table of checked
-- outer declarations, before local uses or any query substitution.
def Defines (params : List String) (lhs : Bool) (b : Body) (name : String) (f : Template) :=
  (∃ decl ∈ b.bindings, decl.published = true ∧ decl.args = [] ∧ decl.name = name) ∧
    name ∉ params ∧ ∃ ctx, (outer params lhs b).1 = some ctx ∧ ctx.table[name]? = some (.ready f)

variable {params : List String} {lhs : Bool} {b : Body} {ty : Ty} {names : Names}

private theorem result (ok : readNamed params lhs b = some (ty,names)) :
    ty.fits params.length ∧ ∃ ctx, (outer params lhs b).1 = some ctx ∧
      (b.bindings.filter (·.published)).mapM (expose params ctx) = some names := by
  unfold readNamed at ok
  split at ok
  · rename_i ctx fuel h
    obtain ⟨_,fit,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,listed,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    exact ⟨(Option.filter_eq_some_iff.mp fit).2,ctx,by rw [h],listed⟩
  · contradiction

theorem fits (ok : read params lhs b = some ty) :
    ty.fits params.length := by
  obtain ⟨⟨_,_⟩,all,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact (result all).1

private theorem exposed {ctx decl value} (hit : expose params ctx decl = some value) :
    value.1 = decl.name ∧ decl.args = [] ∧ decl.name ∉ params ∧
      ∃ f, ctx.table[decl.name]? = some (.ready f) ∧
        LocalNatural.apply f params.length [] = some value.2 := by
  obtain ⟨_,check,rest⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard] at check
  split at rest <;> try contradiction
  rename_i f same
  obtain ⟨x,applied,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact ⟨rfl,check.1,check.2,f,same,applied⟩

private theorem selected {ctx : Scope} {ds : List Binding}
    (hit : ds.mapM (expose params ctx) = some names) :
    names.map Prod.fst = ds.map Binding.name ∧
      ∀ v ∈ names, ∃ d ∈ ds, expose params ctx d = some v := by
  induction ds generalizing names with
  | nil => cases hit; simp
  | cons d ds ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨v,head,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tail,h,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    refine ⟨by rw [List.map_cons,List.map_cons,(exposed head).1,(ih h).1],?_⟩
    intro w mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨d,List.mem_cons_self,head⟩
    obtain ⟨a,ha,eq⟩ := (ih h).2 _ later
    exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩

theorem order (ok : readNamed params lhs b = some (ty,names)) :
    names.map Prod.fst = (b.bindings.filter (·.published)).map Binding.name := by
  obtain ⟨_,_,hit⟩ := (result ok).2
  exact (selected hit).1

theorem binding {name x} (ok : readNamed params lhs b = some (ty,names))
    (mem : (name,x) ∈ names) :
    x.fits params.length ∧ ∃ f, Defines params lhs b name f ∧ f.arity = 0 ∧
      LocalNatural.apply f params.length [] = some x := by
  obtain ⟨ctx,outerHit,hit⟩ := (result ok).2
  obtain ⟨d,hd,found⟩ := (selected hit).2 _ mem
  obtain ⟨inside,marked⟩ := List.mem_filter.mp hd
  obtain ⟨eq,scalar,free,f,ready,app⟩ := exposed found
  change name = d.name at eq
  subst name
  have h := LocalNatural.applied app
  exact ⟨h.2.2.1,f,⟨⟨d,inside,marked,scalar,rfl⟩,free,ctx,outerHit,ready⟩,h.2.1.symm,app⟩

theorem Defines.unique {name f g}
    (left : Defines params lhs b name f) (right : Defines params lhs b name g) : f = g := by
  obtain ⟨_,_,ctx,read,owner⟩ := left
  obtain ⟨_,_,ctx',other,alias⟩ := right
  cases Option.some.inj (read.symm.trans other)
  exact Entry.ready.inj (Option.some.inj (owner.symm.trans alias))

-- Scalar templates capture only their lexical prefix. Every successful
-- instantiation therefore yields the same expression in any wider scope.
theorem scalar {f : Template} {width x} (app : LocalNatural.apply f width [] = some x) :
    x = f.body := by
  have arg : f.arity = 0 := (LocalNatural.applied app).2.1.symm
  have fixed (e : Ix) (valid : e.fits f.captured) :
      replace (LocalNatural.subst f []) e = e := by
    induction e with
    | lit => rfl
    | var i =>
      exact if_pos (of_decide_eq_true valid)
    | add a b l r | mul a b l r =>
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp valid
      simp only [replace,l u,r v]
  simp [LocalNatural.apply,guard,Option.bind_eq_some_iff] at app
  obtain ⟨_,_,rfl⟩ := app
  exact fixed f.body (by simpa [arg] using f.inside)

#print axioms order
#print axioms binding
#print axioms Defines.unique
#print axioms scalar
#print axioms fits
end No.NaturalBody

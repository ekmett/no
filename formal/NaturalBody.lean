import LocalNatural
import LocalLayout
import FindText

/- Arithmetic bodies of transparent natural families. All names are
   resolved in lexical scope before any query substitution or wire
   allocation. No local introduces a public argument. -/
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
def read (params : List String) (lhs : Bool) (b : Body) : Option Ty :=
  let build : Read Ty := do
    let outer := if lhs then bind {} params else {}
    let ctx ← resolve outer b.bindings (fun s => term 256 s true)
    let scope := if lhs then ctx else bind ctx params
    proposition 256 scope b.main
  (build.run.run 32768).1.filter (Ty.fits params.length)

theorem fits {params lhs b ty} (ok : read params lhs b = some ty) :
    ty.fits params.length := (Option.filter_eq_some_iff.mp ok).2

#print axioms fits
end No.NaturalBody

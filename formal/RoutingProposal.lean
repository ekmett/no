import Routing

/- Search only the application and lambda rules of an existing Core
   plan. Reads of the same linear type have the same set of addresses.
   Postpone the choice of an address until the root has a closed recipe.
   The producer checks the resulting caller against the actual plan. -/
namespace No.Routing.Proposal
set_option autoImplicit false
open Core

private abbrev Work := StateT Nat Option

private def spend (n : Nat) : Work Unit := do
  let left ← get
  guard (n ≤ left)
  set (left-n)

-- One coordinate per distinct live type. A lambda either increases
-- an existing supply or appends a coordinate local to its own body.
private abbrev Supply := Array (Ty × Nat)
private abbrev Demand := Array Nat
private inductive Pick where
  | unrestricted (index : Nat)
  | linear (key : Nat)
  | lam (key : Option Nat) (body : Pick)
  | app (q : Bool) (domain : Ty) (fn arg : Pick)

private abbrev Table := Array (Demand × Pick)

-- Keep the first representative in rule order. Child recipes are
-- shared. The set is for membership only and never chooses an order.
private structure Acc where
  seen : Std.HashSet Demand := ∅
  table : Table := #[]

private def Acc.add (acc : Acc) (d : Demand) (p : Pick) : Acc :=
  let (old,seen) := acc.seen.containsThenInsert d
  ⟨seen,if old then acc.table else acc.table.push (d,p)⟩

private def put (s : Supply) (a : Ty) : Nat × Supply :=
  match s.findIdx? (·.1 == a) with
  | some i => (i,s.modify i fun b => (a,b.2+1))
  | none => (s.size,s.push (a,1))

private def plus (s : Supply) (x y : Demand) : Option Demand := do
  let mut out := #[]
  for (_,limit) in s, a in x, b in y do
    guard (a+b ≤ limit)
    out := out.push (a+b)
  return out

private def gather (s : Supply) : {Γ : Scope} → {a : Ty} → Rule Γ a → Work Table
  | Γ,a,.read lin => do
    spend (s.size+1)
    let empty := Array.replicate s.size 0
    if lin then
      let some i := s.findIdx? (·.1 == a) | return #[]
      return #[(empty.setIfInBounds i 1,.linear i)]
    spend Γ.length
    let some j := Γ.findIdx? (· == (a,false)) | return #[]
    return #[(empty,.unrestricted j)]
  | _,_,.lam (a:=a) q body => do
    spend (s.size+1)
    let (key,inner) := if q then put s a else (0,s)
    let bs ← gather inner body
    spend ((inner.size+1)*bs.size)
    let mut out := #[]
    for (d,b) in bs do
      if q then
        if d[key]?.getD 0 == 0 then continue
        let rest := if key == s.size then d.pop else d.modify key (·-1)
        out := out.push (rest,.lam (some key) b)
      else out := out.push (d,.lam none b)
    return out
  | _,_,.choice l r => do
    spend 1
    let xs ← gather s l
    let ys ← gather s r
    spend ((s.size+1)*(xs.size+ys.size))
    let mut acc : Acc := {}
    for (d,p) in xs do acc := acc.add d p
    for (d,p) in ys do acc := acc.add d p
    return acc.table
  | _,_,.app (a:=a) q f x => do
    spend 1
    let fs ← gather s f
    if fs.isEmpty then return #[]
    let xs ← gather s x
    if xs.isEmpty then return #[]
    if !q then
      -- The reusable argument cannot consume any incoming token.
      spend (fs.size + (s.size+1)*xs.size)
      let some (_,arg) := xs.find? (fun x => x.1.all (· == 0)) | return #[]
      return fs.map fun (d,p) => (d,.app false a p arg)
    -- Charge before entering the product. No list of pairs is built.
    spend ((s.size+1)*fs.size*xs.size)
    let mut acc : Acc := {}
    for (l,p) in fs do
      for (r,t) in xs do
        if let some d := plus s l r then acc := acc.add d (.app true a p t)
    return acc.table
  | _,_,_ => do spend 1; return #[]

-- A read consumes the nearest remaining binder of its type. A new
-- linear binder must disappear before the enclosing term resumes.
private abbrev Tokens := List (Nat × Nat)

private def fill (depth : Nat) (env : Tokens) : Pick → Work (Evidence × Tokens)
  | .unrestricted i => do spend 1; return (.var i,env)
  | .linear key => do
    spend (depth+1)
    let some x := env.find? (·.1 == key) | failure
    return (.var (depth-1-x.2),env.erase x)
  | .lam k body => do
    let next := match k with | some i => (i,depth)::env | none => env
    let (b,rest) ← fill (depth+1) next body
    spend (depth+1)
    guard (!rest.any (·.2 == depth))
    return (.lam b,rest)
  | .app q a f x => do
    spend 1
    let (l,rest) ← fill depth env f
    let (r,rest) ← fill depth rest x
    return (.app (grade q) a l r,rest)

def propose {globals : Ctx} {a : Ty} (r : Rule (outer globals) a) (fuel : Nat) : Option Evidence :=
  (do
    let table ← gather #[] r
    let some (#[],p) := table[0]? | failure
    let (e,[]) ← fill 0 [] p | failure
    return e : Work Evidence).run' fuel

#print axioms propose
end No.Routing.Proposal

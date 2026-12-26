import Routing

/- Search the arrow and additive product rules of an existing Core
   plan. Reads of the same linear type have the same set of addresses.
   Postpone the choice of an address until the root has a closed recipe.
   The producer checks the resulting caller against the actual plan. -/
namespace No.Routing.Proposal
set_option autoImplicit false
open Core

abbrev Work := StateT Nat Option

def spend (n : Nat) : Work Unit := do
  let left ← get
  guard (n ≤ left)
  set (left-n)

-- One coordinate per distinct live type. A lambda either increases
-- an existing supply or appends a coordinate local to its own body.
abbrev Supply := Array (Ty × Nat)
abbrev Demand := Array Nat
inductive Pick where
  | unrestricted (index : Nat)
  | linear (key : Nat)
  | lam (key : Option Nat) (body : Pick)
  | app (q : Bool) (domain : Ty) (fn arg : Pick)
  | pair (left right : Pick)
  | fst (other : Ty) (p : Pick)
  | snd (other : Ty) (p : Pick)

abbrev Table := Array (Demand × Pick)

-- Keep the first representative in rule order. Child recipes are
-- shared. The set is for membership only and never chooses an order.
structure Acc where
  seen : Std.HashSet Demand := ∅
  table : Table := #[]

def Acc.add (acc : Acc) (d : Demand) (p : Pick) : Acc :=
  let (old,seen) := acc.seen.containsThenInsert d
  ⟨seen,if old then acc.table else acc.table.push (d,p)⟩

def put (s : Supply) (a : Ty) : Nat × Supply :=
  match s.findIdx? (·.1 == a) with
  | some i => (i,s.modify i fun b => (a,b.2+1))
  | none => (s.size,s.push (a,1))

def plus (s : Supply) (x y : Demand) : Option Demand := do
  let mut out := #[]
  for (_,limit) in s, a in x, b in y do
    guard (a+b ≤ limit)
    out := out.push (a+b)
  return out

-- An additive pair consumes one shared footprint. Keep the first
-- right recipe for each vector and visit matches in left rule order.
def agree (ls rs : Table) : Table :=
  let right := rs.foldl (fun m row => m.insertIfNew row.1 row.2)
    (∅ : Std.HashMap Demand Pick)
  ls.filterMap fun (d,p) => right[d]?.map fun t => (d,.pair p t)

private theorem first_match (d : Demand) (rs : List (Demand × Pick))
    (m : Std.HashMap Demand Pick) :
    (rs.foldl (fun m row => m.insertIfNew row.1 row.2) m)[d]? =
      (m[d]? <|> (rs.find? (·.1 == d)).map Prod.snd) := by
  induction rs generalizing m with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨e,p⟩ := r
    rw [List.foldl_cons, ih, Std.HashMap.getElem?_insertIfNew]
    by_cases eq : e = d
    · subst e
      cases h : m[d]? <;> simp [Std.HashMap.mem_iff_isSome_getElem?,h]
    · simp [eq]

theorem agree_ordered (ls rs : Table) :
    agree ls rs =
      ls.filterMap fun (d,p) =>
        (rs.toList.find? (·.1 == d)).map fun row => (d,.pair p row.2) := by
  simp [agree,← Array.foldl_toList,first_match,Option.map_map,Function.comp_def]

theorem agree_mem {ls rs : Table} {row : Demand × Pick} (mem : row ∈ agree ls rs) :
    ∃ l r, row.2 = .pair l r ∧ (row.1,l) ∈ ls ∧ (row.1,r) ∈ rs := by
  rw [agree_ordered,Array.mem_filterMap] at mem
  obtain ⟨⟨d,l⟩,h,hit⟩ := mem
  obtain ⟨⟨e,r⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have same : e = d := by simpa using List.find?_some found
  subst e
  exact ⟨l,r,rfl,h,Array.mem_toList_iff.mp (List.mem_of_find?_eq_some found)⟩

def gather (s : Supply) : {Γ : Scope} → {a : Ty} → Rule Γ a → Work Table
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
  | _,_,.pair l r => do
    spend 1
    let ls ← gather s l
    if ls.isEmpty then return #[]
    let rs ← gather s r
    spend ((s.size+1)*(ls.size+rs.size))
    return agree ls rs
  | _,_,.fst (b:=b) p => do
    spend 1
    let ts ← gather s p
    spend ts.size
    return ts.map fun (d,t) => (d,.fst b t)
  | _,_,.snd (a:=a) p => do
    spend 1
    let ts ← gather s p
    spend ts.size
    return ts.map fun (d,t) => (d,.snd a t)
  | _,_,_ => do spend 1; return #[]

-- A read consumes the nearest remaining binder of its type. A new
-- linear binder must disappear before the enclosing term resumes.
abbrev Tokens := List (Nat × Nat)

def fill (depth : Nat) (env : Tokens) : Pick → Work (Evidence × Tokens)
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
  | .pair l r => do
    spend 1
    let (x,left) ← fill depth env l
    let (y,right) ← fill depth env r
    spend (depth+1)
    guard (left = right)
    return (.pair x y,left)
  | .fst b p => do
    spend 1
    let (x,rest) ← fill depth env p
    return (.fst b x,rest)
  | .snd a p => do
    spend 1
    let (x,rest) ← fill depth env p
    return (.snd a x,rest)

def propose {globals : Ctx} {a : Ty} (r : Rule (outer globals) a) (fuel : Nat) : Option Evidence :=
  (do
    let table ← gather #[] r
    let some (#[],p) := table[0]? | failure
    let (e,[]) ← fill 0 [] p | failure
    return e : Work Evidence).run' fuel

#print axioms agree_ordered
#print axioms agree_mem
#print axioms propose
end No.Routing.Proposal

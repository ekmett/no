import EventText

namespace No.EventText
open Explicit (Raw)

-- An unreferenced definition has no declaration edge in the caller.
-- Index its source expression separately for the same bounded term
-- reader. Resolve objects by their existing slots, sharing references.
-- Positions in TermRow syntax are zero-based, graph roots one-based.
private structure Rows where
  terms : Array TermRow := #[]
  shared : Std.HashMap (Option Nat × List String) Nat := ∅

private abbrev Build := StateT Rows Option

private def emit (row : TermRow) : Build Nat := do
  let key ← match row with
    | .object k => pure (some k,[])
    | .syntaxRow tokens => pure (none,tokens)
    | .omitted => failure
  if let some n := (← get).shared[key]? then return n
  let n := (← get).terms.size
  guard (n < 16384)
  modify fun st => ⟨st.terms.push row,st.shared.insert key n⟩
  return n

private def typeAtom (name : String) : Build Nat := do
  let kind ← emit (.syntaxRow ["type"])
  emit (.syntaxRow ["const",name,toString kind])

private def primitive (name : String) : Build Nat := do
  let n := toString (← typeAtom "nat")
  let step ← emit (.syntaxRow ["arrow","1",n,n])
  let ty ← emit (.syntaxRow ["arrow","1",n,toString step])
  emit (.syntaxRow ["const",name,toString ty])

private def indexBody (h : Header) : Nat → Raw → Build Nat
  | 0,_ => failure
  | _+1,.atom key => do
    let k := key / 3
    if key = objectKey k then return ← emit (.object k)
    guard (key = k * 3)
    let some name := h.atoms[k]? | failure
    typeAtom name
  | _+1,.var j => emit (.syntaxRow ["var",toString j])
  | _+1,.num n => emit (.syntaxRow ["num",toString n])
  | _+1,.add => primitive "add"
  | _+1,.mul => primitive "mul"
  | n+1,.proj left x => do
    let i ← indexBody h n x
    emit (.syntaxRow [if left then "fst" else "snd",toString i])
  | n+1,.lam x => do
    let i ← indexBody h n x
    emit (.syntaxRow ["lam",toString i])
  | n+1,.app f x => do
    let i ← indexBody h n f
    let j ← indexBody h n x
    emit (.syntaxRow ["app",toString i,toString j])
  | n+1,.pair x y => do
    let i ← indexBody h n x
    let j ← indexBody h n y
    emit (.syntaxRow ["pair",toString i,toString j])
  | _,_ => failure

def sourceGraph (h : Header) (raw : Raw) : Option Graph := do
  let (root,table) ← (indexBody h 256 raw).run {}
  termGraph h table.terms [] (root+1)

#print axioms sourceGraph
end No.EventText

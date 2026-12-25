import EliminatorGraph

/- Test adapter for installed eliminators in a NO-LF-1 dependency graph. Rust
   checks the canonical graph and its proof against the original source.
   Here the declaration rows supply the inputs to the shape comparison.
   Identify atoms by graph position and check primitive declarations
   before interpreting their application trees as arithmetic. -/
open No.Explicit No.Eliminators

-- A bare lambda in function position needs the map ascription recovered
-- by the proof. Rust can present the result of contracting it separately.
private def beta : Raw → Option Raw
  | .app (.lam b) x => some (instantiate [x] 0 b)
  | _ => none

example {d s σ goal lhs mid rhs}
    (ok : No.Quotient.checkedLift d s σ goal lhs = some mid)
    (after : No.EventText.underLams beta mid = some rhs) :
    Forward σ.env lhs mid ∧ Forward σ.env mid rhs ∧
    (∃ product v, Signature.under (Signature.ascribed product) σ goal mid = some (mid,v) ∧
      No.Usage.run v [] = some []) ∧
    ∃ n t, mid = No.EventText.closeLams n t ∧ ∀ env : Signature, env.infer t = none := by
  obtain ⟨step,typed⟩ := No.Quotient.checkedLift_sound ok
  obtain ⟨n,t,u,rfl,rfl,hit⟩ := No.EventText.underLams_some after
  cases t <;> try contradiction
  rename_i f x
  cases f <;> try contradiction
  cases hit
  refine ⟨step,?_,typed,n,_,rfl,fun env => env.lambda_app ..⟩
  clear step typed ok after
  induction n with
  | zero => exact .beta
  | succ _ ih => exact .lam ih

private def check (title : String) (lines : List String) : Option Bool := do
  let family :: modes := title.splitOn " " | failure
  if title == "quot step" then return (No.Quotient.binding lines).isSome
  let g ← Graph.read lines
  if title == "quot lift" || title == "quot beta" then
    -- The observer keeps the separate soundness declaration in
    -- the dependency closure. All addresses come from the graph.
    let .pair (.atom i) (.pair (.atom j) observer) := g.proof | failure
    let outer := g.signature g.decls.size
    let .app (.app _ ty) (.atom sound) := expose outer.env outer.fuel observer | failure
    let lhs ← g.atSlot i
    let rhs ← g.atSlot j
    guard (lhs.ty = rhs.ty ∧ g.goal = .both lhs.ty (.both rhs.ty .nat))
    let (ids,raw) ← No.Quotient.liftAt g i
    guard (ty = No.Quotient.soundType ids ∧ No.Quotient.annotation g sound ids)
    let result ← if title == "quot beta" then No.EventText.underLams beta raw else some raw
    return decide (result = (← rhs.body))
  let ctors := g.ctors
  let body := fun name => do
    let (i,_,_) ← g.named name
    (← g.atSlot i).body
  let (f,kind,[]) ← g.named family | failure
  let rows ← (List.range ctors.size).mapM fun i => do
    let (c,count) ← ctors[i]?
    guard (count = ctors.size)
    return c
  let s : Family := ⟨f,kind,rows⟩
  let elim := fun suffix => do
    let (op,a,["eliminator",arity]) ← g.named (family ++ suffix) | failure
    guard ((← arity.toNat?) = s.indices.length+1)
    return (op,a)
  let simple ← elim "_case"
  let dep ← elim "_caseDep"
  let ind ← elim "_ind"
  let declarations := fun | Rule.simple => simple | .dependent => dep | .induction => ind
  let types := fun m => (declarations m).2
  if let [mode] := modes then
    -- These graphs include declarations after the data block such as a
    -- dependent motive and an algebra. Rust verifies the source signature.
    let m ← match mode with
      | "case" => some Rule.simple
      | "caseDep" => some Rule.dependent
      | "ind" => some Rule.induction
      | _ => none
    return No.EventText.matchesCase s types m (declarations m).1 (← body "lhs") (← body "rhs")
  return modes.isEmpty && validate s types && g.unrelated.all (clean f 0)

def main : IO Unit := do
  let stdin ← IO.getStdin
  let batches := (← stdin.readToEnd).trim.splitOn "\n\n"
  for batch in batches do
    let family :: rows := batch.splitOn "\n" | throw (IO.userError "missing family")
    IO.println (if (check family rows).getD false then "accept" else "reject")

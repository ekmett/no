import CoreText
import EliminatorStep

/- Test adapter for one family in a NO-LF-1 dependency graph. Rust
   checks the canonical graph and its proof against the original source.
   Here the declaration rows supply the inputs to the shape comparison.
   A constant's graph position, never its type, identifies its atom. -/
open No.Explicit No.Eliminators

-- Opening the same number of top-level binders on both sides gives the
-- open arguments to the step. No reductions inside the arms are needed.
private def matchesStep (s : Family) (m : Rule) (op : Nat) : Raw → Raw → Bool
  | .lam l, .lam r => matchesStep s m op l r
  | l, r => decide (step s m op l = some r)

private def check (title : String) (lines : List String) : Option Bool := do
  let family :: modes := title.splitOn " " | failure
  let "NO-LF-1" :: body := lines | failure
  let footer :: rest := body.reverse | failure
  let ["bind",_,_,_] := footer.splitOn " " | failure
  let mut nodes : Array Entry := #[]
  let mut names : Std.HashMap String (Nat × Raw × List String) := ∅
  let mut ctors : Std.HashMap Nat ((Nat × Raw) × Nat) := ∅
  let mut unrelated := []
  for line in rest.reverse do
    let fields := line.splitOn " "
    let get := fun (s : String) => do return (← nodes[← s.toNat?]?).raw
    let e ← match fields with
      | tag :: name :: ty :: info => do
        if tag == "const" || tag == "def" then
          let a ← get ty
          guard (!names.contains name)
          names := names.insert name (nodes.size,a,info)
          if tag == "def" then
            let [b] := info | failure
            unrelated := a :: (← get b) :: unrelated
          else
            match info with
            | ["constructor",position,count] =>
              let i ← position.toNat?
              guard (!ctors.contains i)
              ctors := ctors.insert i ((nodes.size,a),← count.toNat?)
            | ["eliminator",_] => pure ()
            | [] => unrelated := a :: unrelated
            | _ => failure
          pure ⟨.atom nodes.size,1,1⟩
        else
          let row := if tag == "implicit" || tag == "arrow" then "pi" :: fields.tail else fields
          node nodes [] (fun _ _ => none) row
      | _ => node nodes [] (fun _ _ => none) fields
    guard (nodes.size < 16384 && e.size ≤ 32768 && e.depth ≤ 256)
    nodes := nodes.push e
  let (f,kind,[]) ← names[family]? | failure
  let rows ← (List.range ctors.size).mapM fun i => do
    let (c,count) ← ctors[i]?
    guard (count = ctors.size)
    return c
  let s : Family := ⟨f,kind,rows⟩
  let elim := fun suffix => do
    let (op,a,["eliminator",arity]) ← names[family ++ suffix]? | failure
    guard ((← arity.toNat?) = s.indices.length+1)
    return (op,a)
  let simple ← elim "_case"
  let dep ← elim "_caseDep"
  let ind ← elim "_ind"
  let declarations := fun | Rule.simple => simple | .dependent => dep | .induction => ind
  guard (validate s (fun m => (declarations m).2))
  if let [mode] := modes then
    -- These graphs include declarations after the data block such as a
    -- dependent motive and an algebra. Rust verifies the source signature.
    let m ← match mode with
      | "case" => some Rule.simple
      | "caseDep" => some Rule.dependent
      | "ind" => some Rule.induction
      | _ => none
    let body := fun name => do
      let (_,_,[i]) ← names[name]? | failure
      return (← nodes[← i.toNat?]?).raw
    return matchesStep s m (declarations m).1 (← body "lhs") (← body "rhs")
  return modes.isEmpty && unrelated.all (clean f 0)

def main : IO Unit := do
  let stdin ← IO.getStdin
  let batches := (← stdin.readToEnd).trim.splitOn "\n\n"
  for batch in batches do
    let family :: rows := batch.splitOn "\n" | throw (IO.userError "missing family")
    IO.println (if (check family rows).getD false then "accept" else "reject")

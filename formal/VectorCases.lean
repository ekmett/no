import VectorLaw

open No

private def result (valid : Bool) (dag source : String) : String :=
  if !valid then "invalid"
  else match VectorLaw.read dag source with
    | none => "outside"
    | some e => if VectorLaw.normalize e = VectorLaw.columns then "accept" else "other"

def main : List String → IO Unit
  | [] => pure ()
  | "--opened" :: graph :: goal :: tape :: record :: rest => do
    let dag ← IO.FS.readFile graph
    let source ← IO.FS.readFile goal
    let plan ← IO.FS.readFile tape
    let opening ← IO.FS.readFile record
    IO.println (result (EventProof.linkText dag source plan opening) dag source)
    main rest
  | rows :: graph :: goal :: rest => do
    let trace ← IO.FS.readFile rows
    let dag ← IO.FS.readFile graph
    let source ← IO.FS.readFile goal
    IO.println (result (IndexEvents.validate trace dag source) dag source)
    main rest
  | _ => throw (IO.userError "Expected a trace or an opening with graph and source paths")

import VectorLaw

open No

def main : List String → IO Unit
  | [] => pure ()
  | rows :: graph :: goal :: rest => do
    let trace ← IO.FS.readFile rows
    let dag ← IO.FS.readFile graph
    let source ← IO.FS.readFile goal
    if !IndexEvents.validate trace dag source then
      IO.println "invalid"
    else
      match VectorLaw.read dag source with
      | none => IO.println "outside"
      | some e => IO.println (if VectorLaw.normalize e = VectorLaw.columns then "accept" else "other")
    main rest
  | _ => throw (IO.userError "Expected triples of event, graph and source paths")

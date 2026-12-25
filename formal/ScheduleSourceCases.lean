import ScheduleDescent

/- The differential checks run first against the whole frozen source.
   Rust compiles the requested certificates against the actual queries.
   The second pass compares those independently numbered DAGs. -/
open No.Coverage.Schedule
open No.Coverage.Schedule.Source.Descent

private def columns : List String → Option (List (Nat × Nat))
  | [] => some []
  | a::b::rest => do return (← a.toNat?, ← b.toNat?) :: (← columns rest)
  | _ => none

private def edge (line : String) : Option (Site × Witness) := do
  let "edge" :: name :: q :: p :: i :: pos :: depth :: level :: path :: pairs :=
    line.splitOn " " | failure
  let (x,y) :: rest := (← columns pairs).reverse | failure
  guard (path.toList.all fun c => c == '0' || c == '1')
  return (⟨name,q,p,← i.toNat?,← pos.toNat?,← depth.toNat?⟩,
    ⟨rest.reverse,x,y,← level.toNat?,path.toList.map (· == '1')⟩)

-- Each mutation keeps the actual schedule and both declaration graphs.
-- Only the observation changes. The order of unrelated observations
-- is deliberately immaterial.
private def controls (d : Data.Checked) (ns : Notes) : Bool := Id.run do
  unless check d ns.reverse do return false
  let some (s,w) := ns.find? fun x => !x.2.equal.isEmpty | return false
  let rest := ns.filter fun e => decide (e.1 ≠ s)
  let bad := fun site w => check d ((site,w)::rest)
  return !(bad s {w with equal := []} ||
    bad s {w with left := w.right, right := w.left} ||
    bad s {w with path := false :: w.path} ||
    bad s {w with level := w.level+1} ||
    bad {s with position := s.position+1} w ||
    bad {s with ordinal := s.ordinal+1} w)

private def words (d : Data.Checked) :=
  if d.group.root == "probe" then ["(node tip tip)"] else
  if d.group.root == "rel" then ["(s z)","(s z)"] else
  ["(s (s z))","(step {(s z)} (step {z} stop))","(cover {(s z)} (cover {z} red))"]

def main (args : List String) : IO Unit := do
  let data ← (← IO.getStdin).readToEnd
  let entries := data.trim.splitOn "\n\n"
  let replay := args == ["replay"]
  let n := if replay then 5 else 3
  unless entries.length % n == 0 do throw (IO.userError "incomplete schedule case")
  for i in [:entries.length / n] do
    let expect :: header := entries[n*i]!.splitOn "\n" | throw (IO.userError "missing source")
    let graph := entries[n*i+1]! ++ "\n"
    let plan := entries[n*i+2]!
    -- This source has the same strict calls as its complete variant.
    if expect == "partial" then
      unless (Group.checkTermination plan).isSome && (Data.check plan).isNone do
        throw (IO.userError "descent did not separate from coverage")
      continue
    -- Even a negative comparison must be independently well typed.
    let some d := Data.check plan | throw (IO.userError s!"invalid schedule at {i}")
    let (metadata,rows) := header.span fun line => !line.startsWith "edge "
    let some ns := rows.mapM edge | throw (IO.userError "invalid observed comparison")
    let words := words d
    if expect != "no" then
      unless check d ns do throw (IO.userError s!"wrong descent witness at {i}: {rows}")
      if d.group.root == "rel" && !controls d ns then
        throw (IO.userError "invalid descent controls")
      if d.group.root == "probe" then
        let [(s,w)] := ns | throw (IO.userError "missing repeated target")
        for path in [[false,true],[true]] do
          unless check d [(s,{w with path})] do
            throw (IO.userError "lost one occurrence of a repeated target")
    if replay then
      let query := entries[n*i+3]!
      let dag := entries[n*i+4]! ++ "\n"
      let linked := Source.Replay.checkGraph metadata graph plan words query dag
      unless (if linked.isSome then "yes" else "no") == expect do
        throw (IO.userError s!"replay graph mismatch at {i}")
    else if expect == "issue" then
      let some text := Source.certificate metadata graph plan words
        | throw (IO.userError s!"missing certificate at {i}")
      IO.println text
    else
      let some rows := No.EventText.tableBody "NO-LF-1" graph 1048576
        | throw (IO.userError s!"missing declaration graph at {i}")
      unless (if Source.link metadata rows d then "yes" else "no") == expect do
        throw (IO.userError s!"schedule source mismatch at {i}")

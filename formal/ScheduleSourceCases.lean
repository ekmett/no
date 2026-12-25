import ScheduleReplay

/- The differential checks run first against the whole frozen source.
   Rust compiles the requested certificates against the actual queries.
   The second pass compares those independently numbered DAGs. -/
open No.Coverage.Schedule

private def words :=
  ["(s (s z))","(step {(s z)} (step {z} stop))","(cover {(s z)} (cover {z} red))"]

def main (args : List String) : IO Unit := do
  let data ← (← IO.getStdin).readToEnd
  let entries := data.trim.splitOn "\n\n"
  let replay := args == ["replay"]
  let n := if replay then 5 else 3
  unless entries.length % n == 0 do throw (IO.userError "incomplete schedule case")
  for i in [:entries.length / n] do
    let expect :: metadata := entries[n*i]!.splitOn "\n" | throw (IO.userError "missing source")
    let graph := entries[n*i+1]! ++ "\n"
    let plan := entries[n*i+2]!
    -- Even a negative comparison must be independently well typed.
    let some d := Data.check plan | throw (IO.userError s!"invalid schedule at {i}")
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

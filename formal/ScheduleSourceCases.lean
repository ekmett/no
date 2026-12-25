import ScheduleSource

/- Actual checked declarations and independently typed schedules. The
   first source is lamp-echo. Return the linked certificate for Rust to
   check against that exact statement, in both text and DAG form. -/
open No.Coverage.Schedule

private def validate (header graph plan : String) : Bool := Id.run do
  let expect :: metadata := header.splitOn "\n" | return false
  let some d := Data.check plan | return false
  let some rows := No.EventText.tableBody "NO-LF-1" (graph ++ "\n") 1048576 | return false
  return (if Source.link metadata rows d then "yes" else "no") == expect

def main : IO Unit := do
  let data ← (← IO.getStdin).readToEnd
  let entries := data.trim.splitOn "\n\n"
  unless entries.length % 3 == 0 do throw (IO.userError "incomplete schedule case")
  for i in [:entries.length / 3] do
    unless validate entries[3*i]! entries[3*i+1]! entries[3*i+2]! do
      throw (IO.userError s!"schedule source mismatch at {i}")
  let head :: graph :: plan :: _ := entries | throw (IO.userError "missing indexed source")
  let words := ["(s (s z))","(step {(s z)} (step {z} stop))","(cover {(s z)} (cover {z} red))"]
  let some text := Source.certificate (head.splitOn "\n").tail (graph ++ "\n") plan words
    | throw (IO.userError "checked source did not issue its certificate")
  IO.print text

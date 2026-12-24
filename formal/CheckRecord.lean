import PlanText

private def run : List String → IO UInt32
  | [] => return 0
  | plan :: record :: rest => do
    let result := No.TextRecord.validate (← IO.FS.readFile plan) (← IO.FS.readFile record)
    match result with
    | none => IO.println "reject"
    | some b => IO.println s!"accept B={b}"
    let status ← run rest
    return if result.isSome then status else 1
  | _ => return 2

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.length % 2 != 0 then
    IO.eprintln "usage: no-check PLAN RECORD [PLAN RECORD ...]"
    return 2
  run args

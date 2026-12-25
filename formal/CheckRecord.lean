import EventProof
import Applications
import LinkedText
import ArithmeticText
import BoardText
import Normalized
import ScheduleGroup
import RuleReplay
import CoreText
import ChuReader
import CompareText
import ComputedSupport
import SignedGraph
import Candidates

private def run : List String → IO UInt32
  | [] => return 0
  | plan :: record :: rest => do
    let src ← IO.FS.readFile plan
    let input ← IO.FS.readFile record
    let result := if src.startsWith "NO-TERM-1\n" then
        if No.TermText.validate src input then some "accept term" else none
      else if src.startsWith "NO-NAT-1 " then
        (No.TextRecord.validate src input).map (fun b => s!"accept B={b}")
      else if No.FindText.validate src input then some "accept counterexample"
      else none
    IO.println (result.getD "reject")
    let status ← run rest
    return if result.isSome then status else 1
  | _ => return 2

def main (args : List String) : IO UInt32 := do
  if let ["--spine-plan", source] := args then
    if let some text := No.Applications.planText (← IO.FS.readFile source) then
      IO.print text
      return 0
    IO.eprintln "invalid linear application source or plan"
    return 1
  if let ["--spine-values", dag, source] := args then
    if let some text := No.Applications.valuesText (← IO.FS.readFile dag) (← IO.FS.readFile source) then
      IO.print text
      return 0
    IO.eprintln "rejected linear application assignment"
    return 1
  if let ["--link-spine", source, tape, record] := args then
    if No.Applications.linkText (← IO.FS.readFile source)
        (← IO.FS.readFile tape) (← IO.FS.readFile record) then
      IO.println "accept spine link"
      return 0
    IO.eprintln "rejected linear application link"
    return 1
  if let ["--event-plan", dag, source] := args then
    if let some text := No.EventProof.planText (← IO.FS.readFile dag) (← IO.FS.readFile source) then
      IO.print text
      return 0
    IO.eprintln "invalid LF graph, source or event plan"
    return 1
  if let ["--event-values", rows, dag, source] := args then
    if let some text := No.EventProof.valuesText (← IO.FS.readFile rows)
        (← IO.FS.readFile dag) (← IO.FS.readFile source) then
      IO.print text
      return 0
    IO.eprintln "rejected LF event assignment"
    return 1
  if let ["--link-events", dag, source, tape, record] := args then
    if No.EventProof.linkText (← IO.FS.readFile dag) (← IO.FS.readFile source)
        (← IO.FS.readFile tape) (← IO.FS.readFile record) then
      IO.println "accept event link"
      return 0
    IO.eprintln "rejected LF event link"
    return 1
  if let ["--verify-events", rows, dag, source] := args then
    if No.IndexEvents.validate (← IO.FS.readFile rows) (← IO.FS.readFile dag)
        (← IO.FS.readFile source) then
      IO.println "accept events"
      return 0
    IO.eprintln "rejected LF events"
    return 1
  if let ["--answer-support", source] := args then
    match No.AnswerSupport.lines (← IO.FS.readFile source) with
    | some [] => IO.println "no_answer"
    | some keys => for key in keys do IO.println key
    | none =>
      IO.eprintln "invalid scalar source, missing bound or enumeration too large"
      return 1
    return 0
  if let ["--signed-plan", width, source] := args then
    if let some text := No.SignedText.planText width (← IO.FS.readFile source) then
      IO.print text
      return 0
    IO.eprintln "invalid signed width, relation or plan"
    return 1
  if let ["--signed-values", width, source, answer] := args then
    if let some text := No.SignedText.valuesText width (← IO.FS.readFile source)
        (← IO.FS.readFile answer) then
      IO.print text
      return 0
    IO.eprintln "rejected signed assignment"
    return 1
  if let "--link-signed" :: width :: source :: ring :: record :: rest := args then
    let file ← IO.FS.readFile source
    let plan ← IO.FS.readFile ring
    let values ← IO.FS.readFile record
    let result ← match rest with
      | [] => pure (No.SignedText.validate width file plan values)
      | [graph] => do pure (No.SignedGraph.validate width file plan values (← IO.FS.readFile graph))
      | _ => pure none
    if let some text := result then
      IO.println text
      return 0
    IO.eprintln "rejected signed link"
    return 1
  if let ["--candidates", file] := args then
    let s ← IO.FS.readFile file
    if let some c := (No.Candidates.parse s).bind No.Candidates.select then
      IO.println s!"attempts={c.attempts} q={c.q} root={c.w}"
      return 0
    IO.eprintln "invalid candidate stream or no accepted prime"
    return 1
  if let ["--link-ring", graph, source, original, expanded, inputs] := args then
    if No.Compare.linkText (← IO.FS.readFile graph) (← IO.FS.readFile source)
        (← IO.FS.readFile original) (← IO.FS.readFile expanded) (← IO.FS.readFile inputs) then
      IO.println "accept ring link"
      return 0
    IO.eprintln "rejected ring link"
    return 1
  if let ["--ring-plan", file] := args then
    if let some s := No.Compare.planText (← IO.FS.readFile file) then
      IO.print s
      return 0
    IO.eprintln "invalid plan or expanded plan exceeds capacity"
    return 1
  if let ["--ring-values", file, input] := args then
    if let some s := No.Compare.recordText (← IO.FS.readFile file) (← IO.FS.readFile input) then
      IO.print s
      return 0
    IO.eprintln "invalid plan, capacity or assignment"
    return 1
  if let ["--link-relation", graph, source, plan, inputs] := args then
    if No.ArithmeticLink.validateText (← IO.FS.readFile graph) (← IO.FS.readFile source)
        (← IO.FS.readFile plan) (← IO.FS.readFile inputs) then
      IO.println "accept linked relation"
      return 0
    IO.eprintln "rejected relation link"
    return 1
  if let ["--link-term", graph, plan, witness] := args then
    if No.TermLink.validate (← IO.FS.readFile graph) (← IO.FS.readFile plan)
        (← IO.FS.readFile witness) then
      IO.println "accept linked term"
      return 0
    IO.eprintln "rejected term link"
    return 1
  if let ["--chu", file] := args then
    let some o := No.Chu.Reader.read (← IO.FS.readFile file)
      | IO.eprintln "unsupported or ill-typed linear arithmetic reader offer"; return 1
    if let some (x,y) := o.difference then
      IO.eprintln s!"incoherent tensor challenge at ({x}, {y}), left {o.first x y}, right {o.second x y}"
      return 1
    IO.println "accept coherent tensor challenge on all naturals"
    return 0
  if let ["--core", file] := args then
    if No.Explicit.acceptText (← IO.FS.readFile file) then
      IO.println "accept core"
      return 0
    IO.eprintln "rejected explicit core"
    return 1
  if let ["--rule-tree", file, input] := args then
    if let some text := No.RuleTree.Replay.certificate (← IO.FS.readFile file) input then
      IO.println text
      return 0
    IO.eprintln "invalid rule tree, noncanonical input or fold budget exhausted"
    return 1
  if let ["--rule-tree", file] := args then
    if No.RuleTree.accept (← IO.FS.readFile file) then
      IO.println "accept rule tree"
      return 0
    IO.eprintln "rejected rule tree"
    return 1
  if let "--schedule" :: rest := args then
    let (file,mode) ← match rest with
      | [file] => pure (file,"local")
      | [file,"--termination"] => pure (file,"termination")
      | [file,"--recursive"] => pure (file,"recursive")
      | [file,"--normalized"] => pure (file,"normalized")
      | _ => IO.eprintln "usage: no-lean --schedule PLAN [--termination|--recursive|--normalized]"; return 2
    let text ← IO.FS.readFile file
    if mode == "termination" then
      if let some p := No.Coverage.Schedule.checkTermination text then
        IO.println s!"accept termination {p.family} on {p.positions}, coverage unchecked"
        return 0
      if let some g := No.Coverage.Schedule.Group.checkTermination text then
        IO.println s!"accept termination group {g.root} {g.members.length} members, coverage unchecked"
        return 0
      IO.eprintln "rejected structural descent"
      return 1
    let report (p : No.Coverage.Schedule.Plan) :=
      let calls := (p.clauses.map fun r => r.calls.length).sum
      IO.println s!"accept {mode} schedule {p.family} {(No.Coverage.branches p.axes).length} cases {calls} calls"
    if mode == "recursive" then
      if let some g := No.Coverage.Schedule.Group.checkRecursive text then
        IO.println s!"accept recursive group {g.root} {g.members.length} members"
        return 0
      let some p := No.Coverage.Schedule.checkOrderedCoverage text
        | IO.eprintln "rejected coverage or structural descent"; return 1
      if !No.Coverage.Schedule.recursiveInputs p.toPlan then
        IO.eprintln "recursive inputs not established"
        for item in No.Coverage.Schedule.pending p.toPlan do IO.eprintln item
        return 1
      report p.toPlan
      return 0
    if let some p := No.Coverage.Schedule.checkText text then
      if mode == "normalized" then
        if let some (_,q) := No.Stlc.Hoas.Normalized.recognize p then
          let scope := if !p.world.isEmpty then "open" else "closed"
          let grade := if q == .one then "linear" else "ordinary"
          IO.println s!"accept normalized schedule {p.family} for canonical {scope} {grade} STLC inputs"
          return 0
        IO.eprintln "no matching normalized interpretation"
        return 1
      if !p.world.isEmpty then
        IO.eprintln "a nonempty schedule world requires --normalized"
        return 1
      report p
      let calls := (p.clauses.map fun r => r.calls.length).sum
      let missing := No.Coverage.Schedule.pending p (No.Stlc.Hoas.ScopedPremise.explain p)
      let total := calls * p.axes.length
      IO.println s!"{total - missing.length} of {total} recursive inputs inherited"
      for item in missing do IO.println item
      return 0
    IO.eprintln "rejected indexed schedule"
    return 1
  if let ["--output-coverage", file] := args then
    if let some ms := No.Coverage.decodeOutputs (← IO.FS.readFile file) then
      if ms.all No.Coverage.validate then
        IO.println s!"accept output coverage {ms.length} calls"
        return 0
    IO.eprintln "rejected output coverage"
    return 1
  if let ["--coverage", file] := args then
    match No.Coverage.decode (← IO.FS.readFile file) with
    | some m =>
      if No.Coverage.validate m then
        IO.println s!"accept coverage {(No.Coverage.branches m.axes).length} cases"
        return 0
    | none => pure ()
    IO.eprintln "rejected coverage matrix"
    return 1
  if let ["--board", clues, answer] := args then
    match No.Board.emit (← IO.FS.readFile clues) (← IO.FS.readFile answer) with
    | some text => IO.println text; return 0
    | none => IO.eprintln "rejected grid"; return 1
  if let ["--sudoku", clues, answer] := args then
    if No.Sudoku.validate (← IO.FS.readFile clues) (← IO.FS.readFile answer) then
      IO.println "accept grid"
      return 0
    IO.eprintln "rejected grid"
    return 1
  if let ["--relation-values", source, plan, answer] := args then
    if let some values := No.SourceText.relationValues (← IO.FS.readFile source)
        (← IO.FS.readFile plan) (← IO.FS.readFile answer) then
      IO.println (No.Compare.words values)
      return 0
    IO.eprintln "rejected relation answer"
    return 1
  if let ["--relation", source, plan, record] := args then
    let answer := No.SourceText.validate (← IO.FS.readFile source)
      (← IO.FS.readFile plan) (← IO.FS.readFile record)
    match answer with
    | none => IO.eprintln "rejected relation"; return 1
    | some text => IO.println text; return 0
  if args.isEmpty || args.length % 2 != 0 then
    IO.eprintln "spine: no-lean --spine-plan SOURCE | no-lean --spine-values DAG SOURCE | no-lean --link-spine SOURCE PLAN RECORD"
    IO.eprintln "NO-EVENTS-2: no-lean --event-plan DAG SOURCE | no-lean --event-values ROWS DAG SOURCE | no-lean --link-events DAG SOURCE PLAN RECORD"
    IO.eprintln "signed: no-lean --answer-support SOURCE | no-lean --signed-plan BITS SOURCE | no-lean --signed-values BITS SOURCE ANSWER | no-lean --link-signed BITS SOURCE RING RECORD [GRAPH]"
    IO.eprintln "usage: no-lean --verify-events ROWS DAG SOURCE | no-lean PLAN RECORD [PLAN RECORD ...] | no-lean --candidates DIGESTS | no-lean --ring-plan PLAN | no-lean --link-ring GRAPH SOURCE ORIGINAL EXPANDED RECORD | no-lean --ring-values PLAN RECORD | no-lean --core GRAPH | no-lean --chu GRAPH | no-lean --link-term GRAPH PLAN CODE | no-lean --link-relation GRAPH SOURCE PLAN RECORD | no-lean --relation SOURCE PLAN RECORD | no-lean --relation-values SOURCE PLAN ANSWER | no-lean (--sudoku|--board) CLUES GRID | no-lean (--coverage|--output-coverage) MATRIX | no-lean --rule-tree PLAN [INPUT] | no-lean --schedule PLAN [--termination|--recursive|--normalized]"
    return 2
  run args

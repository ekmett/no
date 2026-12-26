import EventProof
import ClassCheck
import ModuleClosed
import ModuleClassClosed
import SubjectTagSource
import Applications
import Literate
import LinkedText
import ArithmeticText
import BoardText
import Normalized
import MixedReplay
import OrderedContinuation
import CoreText
import ChuReader
import CompareText
import AnswerOutput
import CheckedNaturalLink
import Candidates
import SignedAir

-- Exercise the actual source readers at layout boundaries. These tokens
-- are independent of the line-oriented graph and plan formats below.
#guard
  let body := "p : nat -> type = n =>\n  not (ne (add n 1)\n2)"
  let reads := fun src => (No.SourceText.parse src).isSome && (No.SignedText.Application.parse src).isSome
  reads (body ++ "\n# blank boundary\n%query p _") &&
    [" %query p _", ".\n%query p _", "\n  %query p _", "\n%query p _."].all
      (fun tail => (No.SourceText.parse (body ++ tail)).isNone &&
        (No.SignedText.Application.parse (body ++ tail)).isNone)

#guard
  let data := "\t%data of : type where\r\n\t  leaf : of"
  let goal := "\n\t%synth ask : of"
  (No.EventText.header (data ++ goal)).isSome &&
    [".", "\n\t%end", "\n\t<dedent>", "\n\t other : of"].all
      (fun extra => (No.EventText.header (data ++ extra ++ goal)).isNone)

#guard ["let","in","where"].all fun name =>
  let source := "p : nat -> type\np " ++ name ++ " = lt " ++ name ++ " 2\n%query p _"
  (No.SourceText.parse source).isNone && (No.SignedText.Application.parse source).isNone &&
    (No.EventText.header (name ++ " : nat\n%synth ask : nat")).isNone &&
    (No.FindText.query ("%find answer through 3 : not ((" ++ name ++
      " : nat) -> lt " ++ name ++ " 2)")).isNone

#guard
  let src := "%find answer through 3 : not ((n : nat) -> lt n 2)"
  let witness := "answer = counter 2 decide"
  No.FindText.validate src witness && !No.FindText.validate (src ++ ".") witness &&
    !No.FindText.validate src (witness ++ ".") &&
    (No.FindText.query "%find answer through 3 : not ((n : nat) lt n 2)").isNone

-- A later group reads the preceding index. Ungraded names return to
-- unrestricted usage after a linear field. Both readers agree on
-- the dependent domains and the four binder slots.
#guard Id.run do
  let read := fun ty => No.EventText.subjectHeader ("p : nat -> nat -> type\n%synth goal : " ++ ty)
  let ty := "(0 n : nat, 1 a : p n n, w x : nat) -> p n x"
  let some h := read ty | return false
  let some c := read "(0 n : nat) -> (1 a : p n n) -> (w x : nat) -> p n x" | return false
  let some table := No.EventText.Subject.dictionary h [] | return false
  let some (row,[]) := No.EventText.Subject.declaration h table []
    (No.LFSyntax.tokens ("goal : " ++ ty)) | return false
  return decide (h.target = c.target ∧ row.ty = h.target.dataRaw ∧
    row.binders = List.replicate 4 "pi" ∧
    h.target = .arr true .zero (.atom 0) (.arr true .one
      (.natArg (.natArg (.head 0) (.var 0)) (.var 0))
      (.arr true .many (.atom 0) (.arr true .many (.atom 0)
        (.natArg (.natArg (.head 0) (.var 3)) (.var 0))))))

-- Type parameters and nested function domains use the same commas.
#guard Id.run do
  let read := fun ty => No.EventText.header ("%synth goal : " ++ ty)
  let some h := read "(0 a : type, x y : a, f : (u : a, 1 v : a) -> a) -> a" | return false
  let some c := read "(0 a : type) -> (x y : a) -> (f : (u : a) -> (1 v : a) -> a) -> a"
    | return false
  return decide (h.target = c.target) &&
    ["(x : nat,) -> nat","(x : nat,, y : nat) -> nat","(x : nat, y) -> nat",
     "(x : nat, nat -> nat) -> nat","{0 x : nat, y : nat} -> nat"].all
      (fun ty => (read ty).isNone)

-- A comma inside braces keeps each domain implicit. A comma outside
-- returns to the open telescope. Both readers retain the binder tags.
#guard Id.run do
  let read := fun ty => No.EventText.subjectHeader ("p : nat -> nat -> type\n%synth goal : " ++ ty)
  let ty := "{0 n : nat, 0 m : nat}, 1 h : p n m. p n m"
  let some h := read ty | return false
  let some c := read "{0 n : nat} -> {0 m : nat} -> (1 h : p n m) -> p n m" | return false
  let some table := No.EventText.Subject.dictionary h [] | return false
  let some (row,[]) := No.EventText.Subject.declaration h table []
    (No.LFSyntax.tokens ("goal : " ++ ty)) | return false
  return decide (h.target = c.target ∧ row.ty = h.target.dataRaw ∧
    row.binders = ["implicit","implicit","pi"]) &&
    ["{0 n : nat,} -> nat","{0 n : nat,, 0 m : nat}. nat","{0 n : nat, 0 m} -> nat",
     "0 i : nat, {0 n : nat, 0 m : nat} -> nat"].all fun bad => (read bad).isNone

-- An order-only prefix belongs to a declaration. Typed braces and
-- anonymous arrows keep their distinct visibility and grade.
#guard Id.run do
  let read := fun ty => No.EventText.header ("pi : " ++ ty ++ "\n%synth goal : (nat -> nat) -o nat")
  let some h := read "{Y X} -> X -o Y" | return false
  let some b := read "{0 Y X : type} -> X -o Y" | return false
  let some c := read "X -o Y" | return false
  return decide (h.objects = b.objects ∧ h.objects ≠ c.objects ∧
    h.target = .arr false .one (.arr false .many (.atom 0) (.atom 0)) (.atom 0)) &&
    ["(w, x : nat) -> nat","(1 x : nat) -o nat","(x : nat) (y : nat) -> nat",
      "(x : nat). nat","pi (x : nat). nat","pi {Y X}. X -o Y"].all (fun bad => (read bad).isNone)

-- %find accepts one natural binder. A group of two is outside this fragment.
#guard
  let read := fun name => No.FindText.query
    ("%find answer through 3 : not ((" ++ name ++ " : nat) -> lt w 2)")
  (read "w").any (fun q => decide (q.grade = .many)) &&
    (read "0 w").any (fun q => decide (q.grade = .zero)) &&
    (read "1 w").any (fun q => decide (q.grade = .one)) && (read "w x").isNone

-- A written period belongs to a binder. A declaration break never
-- supplies one, and the annotation colon does not claim a nested dot.
#guard
  let paired := fun source => (No.LFSyntax.namedBinder (No.LFSyntax.tokens source)).isSome
  paired "f : A -> B. C f" && paired "x : p {n}. B" &&
    !paired "f : A -> B" && !paired "f : x : A. B x" &&
    !paired "f : A # .\ng : B. C g" && !paired "f : (x : A. B x)" &&
    !paired "f : {0 x : A}. B x"

#guard
  let read := fun ty => No.FindText.validate
    ("%find answer through 3 : not (" ++ ty ++ ")") "answer = counter 2 decide"
  read "x : nat. lt x 2" && read "(x : nat) -> lt x 2" && read "x : (nat). lt x 2" &&
    ["x : nat lt x 2", "x : nat, y : nat. lt x 2", "x : nat.. lt x 2",
      "x : nat # .\n  lt x 2", "x : nat. lt x 2."].all (fun bad => !read bad)

-- Both the constructor reader and the suffix reader must agree on
-- the implicit natural and on indices shared by later named groups.
#guard Id.run do
  let read := fun ty => No.EventText.subjectHeader ("p : nat -> nat -> type\n%synth goal : " ++ ty)
  let ty := "0 n : nat, {0 m : nat}, 1 a : p n m, w x : nat. p n x"
  let some h := read ty | return false
  let some c := read "(0 n : nat) -> {0 m : nat} -> (1 a : p n m, w x : nat) -> p n x"
    | return false
  let some table := No.EventText.Subject.dictionary h [] | return false
  let some (row,[]) := No.EventText.Subject.declaration h table []
    (No.LFSyntax.tokens ("goal : " ++ ty)) | return false
  return decide (h.target = c.target ∧ row.ty = h.target.dataRaw ∧
    row.binders = ["pi","implicit","pi","pi","pi"])

-- A grouped open product retains its own scope, including when the
-- outer domain is also a product. Explicit parentheses are optional
-- around the inner domain in the open spelling.
#guard Id.run do
  let read := fun ty => (No.EventText.header ("%synth goal : " ++ ty)).map (·.target)
  let same := fun a b => (read a).isSome && decide (read a = read b)
  return same "0 a : type, x y : a, f : a -> a. a" "(0 a : type, x y : a, f : (a -> a)) -> a" &&
    same "{0 a : type}, x y : a. a" "{0 a : type} -> (x y : a) -> a" &&
    same "{0 a : type}. a -> a" "{0 a : type} -> a -> a" &&
    same "f : x : nat, 1 y : nat. nat, z : nat. nat"
      "(f : (x : nat, 1 y : nat) -> nat, z : nat) -> nat" &&
    same "f : (x : nat. nat). nat" "(f : x : nat. nat) -> nat" &&
    same "(f : {0 a : type}. a -> a) -> nat" "f : ({0 a : type} -> a -> a). nat" &&
    same "(x : nat. nat) -> nat" "((x : nat) -> nat) -> nat" &&
    same "0 p : (nat -> type), n : nat. p n" "(0 p : nat -> type, n : nat) -> p n" &&
    ["x : nat, . nat","x : nat,, y : nat. nat","x : nat. nat.",
      "x : nat, {0 y : nat} -> nat", "(x : nat, {0 y : nat}) -> nat",
      "({0 y : nat}, x : nat) -> nat", "{0 x : nat}, (y : nat) -> nat",
      "x : nat -> nat", "(x : nat). nat", "x : nat\n. nat"].all (fun ty => (read ty).isNone)

private def isFlag (s : String) := s.startsWith "-"

private def read (file : String) : IO String := do
  if file.isEmpty then throw (IO.userError "empty file name")
  IO.FS.readFile file

-- Only SOURCE operands use this loader. Spine readers also need the
-- original source bytes, so those calls pass the raw text and path.
private def readSource (path : String) : IO String := do
  match No.Literate.source path (← read path) with
  | .ok text => return text
  | .error reason => throw (IO.userError s!"{path}: {reason}")

private def reject (reason : String) : IO UInt32 := do
  IO.eprintln reason
  return 1

private def output (text : Option String) (reason : String)
    (write : String → IO Unit := IO.println) : IO UInt32 := do
  let some value := text | reject reason
  write value
  return 0

private def verdict (ok : Bool) (success reason : String) :=
  output (if ok then some success else none) reason

namespace ClosedFiles
open No.EventText No.Revision.Overlay
open System (FilePath)

-- Permission and inspection errors must not turn an ambiguous request
-- into a unique one. As in the sibling loader, metadata follows symlinks.
private def inspect (path : FilePath) : IO (Option IO.FS.Metadata) := do
  match ← path.metadata.toBaseIO with
  | .ok info => return some info
  | .error (.noFileOrDirectory ..) => return none
  | .error err => throw err

-- Caller-supplied operands may be streams. A short read does not mark
-- EOF. At the exact limit, request one more byte to distinguish overflow.
private def bounded (path : FilePath) (limit : Nat) : IO String := do
  IO.FS.withFile path .read fun h => do
    let mut bytes := ByteArray.empty
    while bytes.size ≤ limit do
      let chunk ← h.read (min 65536 (limit + 1 - bytes.size)).toUSize
      if chunk.isEmpty then break
      bytes := bytes ++ chunk
    if bytes.size > limit then throw (IO.userError s!"{path} exceeds the remaining {limit} bytes")
    let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
    unless text.toUTF8 == bytes do throw (IO.userError s!"invalid UTF-8 in {path}")
    return text

private def sibling (entry : FilePath) (name : String) (left : Nat) :
    IO (ModuleSource.Unit × Nat) := do
  unless No.LFSyntax.identifier name do throw (IO.userError "invalid module name")
  let plain := entry.withFileName (name ++ ".no")
  let lit := entry.withFileName (name ++ ".lno")
  let a ← inspect plain
  let b ← inspect lit
  let (path, info) ← match choose (if a.isSome then .present else .missing)
      (if b.isSome then .present else .missing), a, b with
    | .ok .plain, some m, _ => pure (plain, m)
    | .ok .literate, _, some m => pure (lit, m)
    | .error .ambiguous, _, _ => throw (IO.userError s!"ambiguous module {name}: both {plain} and {lit} exist")
    | .error .missing, _, _ => throw (IO.userError s!"missing module {name}: expected {plain} or {lit}")
    | _, _, _ => throw (IO.userError s!"cannot inspect module {name}")
  unless info.type == .file do throw (IO.userError s!"{path} is not a regular file")
  let size := info.byteSize.toNat
  if size > left then throw (IO.userError s!"{path} exceeds the remaining {left} bytes")
  let text ← bounded path size
  unless text.utf8ByteSize == size do throw (IO.userError s!"size changed while reading {path}")
  match ModuleSource.read (some name) path.toString text with
  | .ok file => return (file, left - text.utf8ByteSize)
  | .error cause => throw (IO.userError s!"{path}: {cause}")

private inductive Task where
  | visit (name : String)
  | finish (name : String)

-- Left-to-right DFS with a shared completed set. Each import consumes
-- source bytes and each distinct sibling schedules one finish. The pure
-- resolver independently checks and orders the resulting snapshot.
private def load (path : FilePath) (code : String) : IO ModuleSource.Source := do
  let entry ← match ModuleSource.parse none code with
    | .ok file => pure file
    | .error cause => throw (IO.userError s!"{path}: {cause}")
  let root := path.fileStem.getD ""
  -- The root is active throughout, outside the count of sibling files.
  let mut seen := ({} : Std.HashMap String Bool).insert root false
  let mut tasks := entry.imports.map Task.visit
  let mut files := []
  let mut left := ModuleSource.maxBytes - code.utf8ByteSize
  for _ in [:ModuleSource.maxBytes + ModuleSource.maxFiles + 1] do
    let task :: tail := tasks | do
      let some src := ModuleSource.assemble root entry files.reverse
        | throw (IO.userError "invalid module graph")
      return src
    tasks := tail
    match task with
    | .finish name => seen := seen.insert name true
    | .visit name =>
      match seen[name]? with
      | some true => continue
      | some false => throw (IO.userError s!"import cycle through {name}")
      | none =>
        if seen.size > ModuleSource.maxFiles then throw (IO.userError "too many imported modules")
        let (file, rest) ← sibling path name left
        left := rest
        seen := seen.insert name false
        files := file :: files
        tasks := file.imports.map Task.visit ++ .finish name :: tasks
  throw (IO.userError "module work limit exceeded")

private def imported (code : String) : Bool := Id.run do
  for line in code.splitOn "\n" do
    let body := line.dropWhile No.LFSyntax.Layout.space
    if body.isEmpty || body.front == '#' then continue
    if !body.startsWith "%import" then return false
    return (No.LFSyntax.Lexer.scan body.data "" [] false).head? == some "%import"
  return false

-- These tokens already exclude comments and literate prose. A class
-- directive, even an orphan instance, commits the entire snapshot to
-- the class checker. A rejected graph cannot select another reader.
private def moduleChecker (src : ModuleSource.Source) : String → Bool :=
  let usesClasses (u : ModuleSource.Unit) :=
    u.tokens.any fun token => token == "%class" || token == "%instance"
  if usesClasses src.entry || src.files.any usesClasses then
    ModuleClassClosed.check src
  else ModuleClosed.check src

def check (file graph : System.FilePath) : IO Bool := do
  let raw ← bounded file ModuleSource.maxBytes
  let .ok code := No.Literate.source file.toString raw | return false
  -- Decide the source route before opening the evidence. The graph
  -- never contributes a path, module name, declaration or import.
  let verify ← if imported code then
      moduleChecker <$> load file code
    else pure (fun dag => (Closed.check code dag).isSome)
  return verify (← bounded graph 262144)

end ClosedFiles

-- A raw plan keeps its own grammar under any filename. In a literate
-- source either header might be prose, so check the plan itself before
-- choosing its record reader. The record never selects the grammar.
private def checkPair (path src input : String) : Option String :=
  let lit := path.endsWith ".lno"
  if src.startsWith "NO-TERM-1\n" && (!lit || (No.TermText.signature src).isSome) then
    if No.TermText.validate src input then some "accept term" else none
  else if src.startsWith "NO-NAT-1 " && (!lit || (No.TextRecord.decodePlan src).isSome) then
    (No.TextRecord.validate src input).map (fun b => s!"accept B={b}")
  else do
    let code ← (No.Literate.source path src).toOption
    guard (No.FindText.validate code input)
    return "accept counterexample"

private def shortfall (mode : String) (e : No.Coverage.Schedule.Fold.Shortfall) : IO UInt32 := do
  let resource := match e.resource with
    | .calls => "call depth"
    | .slots => "pending slots"
    | .height => "term height"
    | .expansion => "expansion budget"
  reject s!"{mode} schedule exhausted {resource} (need {e.cost}, have {e.left})"

private def schedule (rest : List String) : IO UInt32 := do
  if let [file,"--ordered",dag] := rest then
    if isFlag file || isFlag dag then return 2
    match No.Coverage.Schedule.Data.Live.Ambient.checkOrdered (← read file) (← read dag) with
    | .ok true =>
      IO.println "accept ordered evidence relative to the supplied schedule (source verification is separate)"
      return 0
    | .ok false => return ← reject "valid open execution differs from the first ordered proof or answer"
    | .error .invalid => return ← reject "unsupported open schedule or invalid continuation link"
    | .error (.exhausted e) => return ← shortfall "ordered" e
  if let file :: "--recursive" :: input :: args := rest then
    if (file :: input :: args).any isFlag then return 2
    let text ← read file
    let run := if No.Coverage.Schedule.Data.hasTable text then
        No.Coverage.Schedule.Data.attempt
      else No.Coverage.Schedule.Fold.attempt
    match run text (input :: args) with
    | .ok proof => IO.println proof; return 0
    | .error .invalid => return ← reject "expected a recursive schedule and canonical constructor inputs"
    | .error (.exhausted e) => return ← shortfall "recursive" e
  if let file :: "--rule-tree" :: tree :: args := rest then
    if args.length > 1 || (file :: tree :: args).any isFlag then return 2
    match No.Coverage.Schedule.Ground.check (← read file) (← read tree) with
    | .error reason => return ← reject reason
    | .ok checked =>
      if let [input] := args then
        return ← output (No.RuleTree.Replay.issue checked.plan input)
          "noncanonical rule-tree input or fold budget exhausted"
      IO.println s!"accept ground schedule {checked.group.root} {checked.group.members.length} members"
      return 0
  let (file,mode) ← match rest with
    | [file] => pure (file,"local")
    | [file,"--termination"] => pure (file,"termination")
    | [file,"--recursive"] => pure (file,"recursive")
    | [file,"--normalized"] => pure (file,"normalized")
    | _ => return 2
  if isFlag file then return 2
  let text ← read file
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
    let single := No.Coverage.Schedule.checkOrderedCoverage text
    if let some p := single then
      if No.Coverage.Schedule.recursiveInputs p.toPlan then
        report p.toPlan
        return 0
    -- A typed caller may pass an indexed answer to another premise
    -- even when that operand is not a field of the caller's input.
    if No.Coverage.Schedule.Data.hasTable text then
      if let some d := No.Coverage.Schedule.Data.check text then
        IO.println s!"accept typed recursive schedule {d.group.root} {d.group.members.length} members"
        return 0
    let some p := single
      | IO.eprintln "rejected coverage or structural descent"; return 1
    IO.eprintln "recursive inputs not established"
    for item in No.Coverage.Schedule.pending p.toPlan do IO.eprintln item
    return 1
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
      if No.Coverage.Schedule.Data.hasTable text then
        let some d := No.Coverage.Schedule.Data.Live.Ambient.checkPlan text
          | return ← reject "rejected open payload coverage or live balance"
        IO.println (s!"accept open payload schedule {d.group.root}, " ++
          "coverage and live balance for admitted blocks, source unchecked")
        return 0
      return ← reject "expected a typed payload signature or --normalized"
    report p
    let calls := (p.clauses.map fun r => r.calls.length).sum
    let missing := No.Coverage.Schedule.pending p (No.Stlc.Hoas.ScopedPremise.explain p)
    let total := calls * p.axes.length
    IO.println s!"{total - missing.length} of {total} recursive inputs inherited"
    for item in missing do IO.println item
    return 0
  IO.eprintln "rejected indexed schedule"
  return 1

private def optionalGraph : List String → Option (Option String)
  | [] => some none
  | [path] => some (some path)
  | _ => none

private def linkSpine (args : List String) : IO UInt32 := do
  let source :: tape :: record :: rest := args | return 2
  let some graph := optionalGraph rest | return 2
  let ok := No.Applications.linkFile source (← read source) (← read tape) (← read record)
    (← graph.mapM read)
  verdict ok "accept spine link" "rejected linear application link"

private def linkSigned (args : List String) : IO UInt32 := do
  let width :: source :: ring :: record :: rest := args | return 2
  let some graph := optionalGraph rest | return 2
  let file ← readSource source
  let plan ← read ring
  let values ← read record
  let claim ← match graph with
    | none => pure (No.SignedText.validate width file plan values)
    | some path => do pure (No.SignedGraph.validate width file plan values (← read path))
  output claim "rejected signed link"

private def ruleTree : List String → IO UInt32
  | [file] => do
    verdict (No.RuleTree.accept (← read file)) "accept rule tree" "rejected rule tree"
  | [file,input] => do
    output (No.RuleTree.Replay.certificate (← read file) input)
      "invalid rule tree, noncanonical input or fold budget exhausted"
  | _ => pure 2

-- Handlers match the entire argument list before reading any files.
-- Status 2 asks the dispatcher to show this command's synopsis.
private structure Command where
  flag : String
  operands : String
  run : List String → IO UInt32

private def Command.usage (c : Command) := s!"no-lean {c.flag} {c.operands}"

private def positional (flag operands : String) (run : List String → IO UInt32) : Command :=
  ⟨flag, operands, fun args => if args.any isFlag then pure 2 else run args⟩

private def singleFile (flag operand : String) (check : String → IO UInt32) : Command :=
  positional flag operand fun
    | [file] => do check (← read file)
    | _ => pure 2

-- Both exports start with the same width-checked assignment. The AIR
-- record stops before lowering comparisons into ring equations.
private def signedValues (project : No.SignedText.Problem → List Nat → List Nat)
    (args : List String) : IO UInt32 := do
  let [width,source,answer] := args | return 2
  let some d := No.SignedText.problem width (← readSource source)
    | reject "invalid signed width or relation"
  let row ← read answer
  let values := if row.startsWith "NO-LF-1\n" then do
      let (g,shown) ← No.SignedGraph.readGraph d.call row
      No.SignedText.build d (shown ++ g.inputs)
    else No.SignedText.answerValues d row
  output (values.map fun xs => No.Compare.words (project d xs) ++ "\n")
    "rejected signed assignment" IO.print

private def commands : List Command := [
  singleFile "--core" "GRAPH" fun graph => do
    verdict (No.Explicit.acceptText graph) "accept core" "rejected explicit core",
  positional "--verify-closed" "SOURCE DAG" fun args => do
    let [source,dag] := args | return 2
    let ok ← ClosedFiles.check source dag
    verdict ok "accept closed LF graph" "rejected closed LF graph or unsupported source",
  singleFile "--chu" "GRAPH" fun graph => do
    let some o := No.Chu.Reader.read graph
      | reject "unsupported or ill-typed linear arithmetic reader offer"
    if let some (x,y) := o.difference then
      return ← reject s!"incoherent tensor challenge at ({x}, {y}), left {o.first x y}, right {o.second x y}"
    IO.println "accept coherent tensor challenge on all naturals"
    return 0,
  positional "--spine-plan" "SOURCE" fun args => do
    let [source] := args | return 2
    output (No.Applications.planFile source (← read source))
      "invalid linear application source or plan" IO.print,
  positional "--spine-values" "DAG SOURCE" fun args => do
    let [dag,source] := args | return 2
    output (No.Applications.valuesFile (← read dag) source (← read source))
      "rejected linear application assignment" IO.print,
  positional "--link-spine" "SOURCE PLAN RECORD [DAG]" linkSpine,
  positional "--inspect-subject" "DAG SOURCE" fun args => do
    let [dag,source] := args | return 2
    let result := No.EventText.Subject.inspect (← readSource source) (← read dag)
    output (result.map No.EventText.Subject.Report.render) "no matching subject certificate",
  positional "--event-plan" "DAG SOURCE" fun args => do
    let [dag,source] := args | return 2
    output (No.EventProof.planText (← read dag) (← readSource source))
      "invalid LF graph, source or event plan" IO.print,
  positional "--event-values" "ROWS DAG SOURCE" fun args => do
    let [rows,dag,source] := args | return 2
    output (No.EventProof.valuesText (← read rows) (← read dag) (← readSource source))
      "rejected LF event assignment" IO.print,
  positional "--link-events" "DAG SOURCE PLAN RECORD" fun args => do
    let [dag,source,tape,record] := args | return 2
    verdict (No.EventProof.linkText (← read dag) (← readSource source) (← read tape) (← read record))
      "accept event link" "rejected LF event link",
  positional "--verify-events" "ROWS DAG SOURCE" fun args => do
    let [rows,dag,source] := args | return 2
    verdict (No.IndexEvents.validate (← read rows) (← read dag) (← readSource source))
      "accept events" "rejected LF events",
  positional "--answer-support" "SOURCE" fun args => do
    let [source] := args | return 2
    let some keys := No.AnswerSupport.lines (← readSource source)
      | reject "invalid scalar source, missing bound or enumeration too large"
    if keys.isEmpty then IO.println "no_answer"
    for key in keys do IO.println key
    return 0,
  positional "--signed-plan" "BITS SOURCE" fun args => do
    let [width,source] := args | return 2
    output (No.SignedText.planText width (← readSource source))
      "invalid signed width, relation or plan" IO.print,
  positional "--signed-values" "BITS SOURCE ANSWER" (signedValues fun _ => id),
  positional "--signed-air" "BITS SOURCE" fun args => do
    let [width,source] := args | return 2
    output (No.SignedAir.planText width (← readSource source))
      "invalid signed width, relation or plan" IO.print,
  positional "--signed-air-values" "BITS SOURCE ANSWER" (signedValues No.SignedRetained.middle),
  positional "--link-signed" "BITS SOURCE RING RECORD [GRAPH]" linkSigned,
  singleFile "--candidates" "DIGESTS" fun stream => do
    let some c := (No.Candidates.parse stream).bind No.Candidates.select
      | reject "invalid candidate stream or no accepted prime"
    IO.println s!"attempts={c.attempts} q={c.q} root={c.w}"
    return 0,
  singleFile "--ring-plan" "PLAN" fun plan => do
    output (No.Compare.planText plan) "invalid plan or expanded plan exceeds capacity" IO.print,
  positional "--ring-values" "PLAN RECORD" fun args => do
    let [file,input] := args | return 2
    output (No.Compare.recordText (← read file) (← read input))
      "invalid plan, capacity or assignment" IO.print,
  positional "--link-ring" "GRAPH SOURCE ORIGINAL EXPANDED RECORD" fun args => do
    let [graph,source,original,expanded,inputs] := args | return 2
    let g ← read graph
    let src ← readSource source
    let plan ← read original
    let ring ← read expanded
    let record ← read inputs
    if g.startsWith "NO-LF-1\n" then
      output (No.CheckedNaturalLink.link g src plan ring record) "rejected ring link"
    else
      verdict (No.Compare.linkText g src plan ring record) "accept ring link" "rejected ring link",
  positional "--relation-values" "SOURCE PLAN ANSWER" fun args => do
    let [source,plan,answer] := args | return 2
    let src ← readSource source
    let original ← read plan
    let row ← read answer
    let values := if row.startsWith "NO-LF-1\n" then No.CheckedNaturalLink.graphValues src original row
      else No.SourceText.relationValues src original row
    output (values.map No.Compare.words) "rejected relation answer",
  positional "--relation" "SOURCE PLAN RECORD" fun args => do
    let [source,plan,record] := args | return 2
    output (No.SourceText.validate (← readSource source) (← read plan) (← read record))
      "rejected relation",
  positional "--link-relation" "GRAPH SOURCE PLAN RECORD" fun args => do
    let [graph,source,plan,inputs] := args | return 2
    verdict (No.ArithmeticLink.validateText (← read graph) (← readSource source)
      (← read plan) (← read inputs)) "accept linked relation" "rejected relation link",
  positional "--link-term" "GRAPH PLAN CODE" fun args => do
    let [graph,plan,witness] := args | return 2
    verdict (No.TermLink.validate (← read graph) (← read plan) (← read witness))
      "accept linked term" "rejected term link",
  positional "--sudoku" "CLUES GRID" fun args => do
    let [clues,grid] := args | return 2
    verdict (No.Sudoku.validate (← read clues) (← read grid)) "accept grid" "rejected grid",
  positional "--board" "CLUES GRID" fun args => do
    let [clues,grid] := args | return 2
    output (No.Board.emit (← read clues) (← read grid)) "rejected grid",
  singleFile "--coverage" "MATRIX" fun matrix => do
    if let some m := No.Coverage.decode matrix then
      if No.Coverage.validate m then
        IO.println s!"accept coverage {(No.Coverage.branches m.axes).length} cases"
        return 0
    reject "rejected coverage matrix",
  singleFile "--output-coverage" "MATRIX" fun matrix => do
    if let some ms := No.Coverage.decodeOutputs matrix then
      if ms.all No.Coverage.validate then
        IO.println s!"accept output coverage {ms.length} calls"
        return 0
    reject "rejected output coverage",
  positional "--rule-tree" "PLAN [INPUT]" ruleTree,
  ⟨"--schedule", "PLAN [--termination|--recursive [INPUT ...]|--normalized|--ordered DAG|--rule-tree RULES [INPUT]]", schedule⟩
]

private def batchUsage := "no-lean [--] PLAN RECORD [PLAN RECORD ...]"

private def usage (message : String) : IO UInt32 := do
  IO.eprintln message
  IO.eprintln "Try no-lean --help for a list of commands."
  return 2

-- Hold only the short verdicts until all files have been read. A bad
-- record gets its own verdict, but an I/O error cannot yield a partial batch.
private def batch (files : List String) : IO UInt32 := do
  if files.isEmpty || files.length % 2 != 0 then return ← usage s!"usage: {batchUsage}"
  let results ← collect files #[]
  for result in results do IO.println (result.getD "reject")
  return if results.all Option.isSome then 0 else 1
where
  collect : List String → Array (Option String) → IO (Array (Option String))
    | plan :: record :: rest, results => do
      let result := checkPair plan (← read plan) (← read record)
      collect rest (results.push result)
    | _, results => pure results

private def dispatch (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] =>
    IO.println s!"usage: {batchUsage}"
    IO.println "       no-lean -h | --help"
    for c in commands do IO.println s!"       {c.usage}"
    IO.println "SOURCE paths and batch %find sources ending in .lno use literate No."
    IO.println "Use -- before a batch or ./ before a filename beginning with a dash."
    return 0
  | "--help" :: _ | "-h" :: _ => usage "usage: no-lean --help"
  | "--" :: files => batch files
  | flag :: rest =>
    if !isFlag flag then
      if args.any isFlag then return ← usage s!"usage: {batchUsage}"
      return ← batch args
    let some cmd := commands.find? (·.flag == flag) | usage s!"unknown option: {flag}"
    let status ← cmd.run rest
    if status == 2 then return ← usage s!"usage: {cmd.usage}"
    return status
  | [] => usage s!"usage: {batchUsage}"

def main (args : List String) : IO UInt32 := do
  try dispatch args
  catch e => reject s!"no-lean: {e}"

import ScheduleDescent
import OrderedContinuation
import AmbientBudget
import ContextConversion

/- The differential checks run first against the whole frozen source.
   Rust compiles the requested certificates against the actual queries.
   The second pass compares those independently numbered DAGs. -/
open No.Coverage (P assignment act)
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

open No.Coverage.Schedule.Data.Live (admits typed)
open No.Coverage.Schedule.Data.Live.Ambient

-- A leaf returns without a recursive call. Measure its exact bill,
-- then remove one unit from each resource. A deep live tree can run
-- out of expansion or height despite passing the input checks.
private def limits (d : Data.Checked) (p : OrderedPlan) : Bool := Id.run do
  let sym := Ground.symbol d.names
  let ctx : Data.Live.Context := [(.one,sym "coin")]
  let leaf := P.app (sym "leaf") (.var 0)
  let bill := P.app (sym "leaf") (sym "bill")
  let node := fun x y => P.app (.app (sym "node") x) y
  let closed := act (close d) leaf
  let run := fun depth slots => Fold.derive (program d ctx) depth slots p.family [closed]
  let short := fun (call : Fold.Attempt Fold.Witness) (r : Fold.Resource) =>
    match call with
    | .error (.exhausted e) => decide (e.resource = r ∧ e.left < e.cost)
    | _ => false
  unless admits d ctx p && typed d ctx p.family leaf leaf do return false
  let .ok w := run 1 1 4096 | return false
  let paid := 4096 - w.left
  let .ok exact := run 1 1 paid | return false
  unless exact.left == 0 && exact.value == closed &&
      short (run 0 1 paid) .calls && short (run 1 0 paid) .slots &&
      short (run 1 1 (paid-1)) .expansion do return false
  let blocked := fun depth resource =>
    let (x,y) := (List.range depth).foldl (fun (a,b) _ => (node a bill,node bill b)) (leaf,leaf)
    typed d ctx p.family x y && Data.Live.execute d ctx [true] x == some [] &&
      short (attempt d ctx x) resource
  return blocked 80 .expansion && blocked 140 .height

private def worldCases (tag : String) (d : Data.Checked) (p : OrderedPlan) : Bool := Id.run do
  unless d.group.ordered && Data.Live.balancedGroup d do return false
  let sym := Ground.symbol d.names
  if tag == "uncovered" then
    return !d.group.covered p && !covers d [] && !uniform d
  if tag == "local-tree" then
    let ctx : Data.Live.Context := [(.one,sym "tree")]
    return d.group.covered p && admits d ctx p && typed d ctx p.family (.var 0) (.var 0) &&
      covers d [] && !covers d ctx && !uniform d &&
      (Fold.select [.var 0] p.clauses).isNone
  if tag == "local-output" then
    let item := P.app (sym "wrap") (sym "coin")
    let ctx : Data.Live.Context := [(.one,P.app (sym "valid") item)]
    let ext := extend d ctx
    return admits d ctx p && typed d ctx p.family item (.var 0) &&
      Data.matchesInputs ext (d.family p.family).params p.toPlan &&
      !Data.matchesOutput ext p.toPlan && covers d [] && !covers d ctx && !uniform d
  let coin := sym "coin"
  let ctx : Data.Live.Context := [(.zero,coin),(.one,coin),(.many,coin),(.one,coin)]
  let first := P.app (sym "leaf") (.var 1)
  let other := P.app (.app (sym "tag") (.var 1)) (.var 1)
  let value := P.app (.app (sym "node") first) (.app (sym "leaf") (.var 3))
  let closed := act (close d) value
  -- Two equal sorts, distinct slots, and two answers to the same input.
  let outputs := p.clauses.filterMap fun r =>
    (No.Coverage.fit [first] r.inputs).map fun xs => act (assignment xs) r.result
  return uniform d && admits d ctx p && covers d ctx && limits d p &&
    decide (first ∈ outputs ∧ other ∈ outputs ∧ close d 1 ≠ close d 3 ∧ reopen d closed = value) &&
    Data.has (extend d ctx) (fun _ => none) closed (sym "tree") &&
    !Data.has d.sig (Data.Live.env ctx) closed (sym "tree")

private def resourceCase (tag : String) (metadata headers : List String)
    (graph plan : String) : Bool := Id.run do
  let some d := Data.declarationsAt plan | return false
  let [p] := d.group.members | return false
  unless (Data.check plan).isNone && Data.Live.eligible d do return false
  let checked := Data.Live.check metadata headers graph plan
  if tag == "stale" then return checked.isNone
  if tag == "imbalance" then return checked.isNone && !Data.Live.balancedGroup d
  unless checked.isSome do return false
  if ["uncovered","local-tree","local-output","overlap"].contains tag then
    return worldCases tag d p
  unless uniform d do return false
  let symbol := Ground.symbol d.names
  let coin := symbol "coin"
  let ctx : Data.Live.Context := [(.zero,coin),(.one,coin),(.many,coin),(.one,coin),(.one,coin)]
  let full := [true,true,true]
  let run := Data.Live.execute d ctx
  let live := run full
  let node := fun x y => P.app (.app (symbol "node") x) y
  let leaf := fun i => P.app (symbol "leaf") (.var i)
  let mark := fun i j => P.app (.app (symbol "tag") (.var i)) (.var j)
  let reuse := fun i => P.app (symbol "shared") (.var i)
  let a := node (mark 0 1) (leaf 3)
  let b := node (leaf 3) (mark 0 1)
  let some r := p.clauses.find? (·.name == "mirNode") | return false
  let s := assignment [mark 0 1,leaf 3,mark 0 1,leaf 3]
  unless decide (request s r.inputs = [a] ∧ act s r.result = b) do return false
  unless Data.Live.admits d ctx p && Data.Live.typed d ctx p.family a b &&
      !Data.Live.typed d ctx p.family (mark 5 1) b &&
      live a == live b && (run [false,true,true] a).isNone &&
      live (mark 1 1) == some [1,0] && (live (mark 1 0)).isNone &&
      (live (node (mark 0 1) (mark 0 1))).isNone &&
      live (node (reuse 2) (reuse 2)) == some [3,1,0] && (live (reuse 1)).isNone do
    return false
  match tag with
  | "linear" => return live a == some [0] && (run [true,false,true] a).isNone
  | "reuse" => return (live a).isNone
  | "erased" => return live a == some [1,0] && run [true,false,true] a == some [0]
  | _ => return false

private def bindingCase (tag : String) (metadata headers : List String)
    (graph plan : String) : Bool := Id.run do
  let some d := Data.declarationsAt plan | return false
  let [p] := d.group.members | return false
  let some bind := p.world.find? (·.name == "bind") | return false
  let checked := Data.Live.check metadata headers graph plan
  if tag == "stale-block" then return checked.isNone
  if tag == "unknown" then
    return checked.isNone && !Data.Live.supported d bind
  unless checked.isSome && uniform d && (Data.check plan).isNone do return false
  let symbol := Ground.symbol d.names
  let tp := symbol "tp"
  let tm := symbol "tm"
  let base := symbol "base"
  let arr := fun a b => P.app (.app (symbol "arr") a) b
  let fn := arr base base
  let typing := fun i a => P.app (.app (symbol "of") (.var i)) a
  let leaf := fun i a => P.app (.app (.app (symbol "leaf") (.var (i+1))) a) (.var i)
  let node := fun x y => P.app (.app (symbol "node") x) y
  let pair := node (leaf 0 base) (leaf 2 fn)
  let swapped := node (leaf 2 fn) (leaf 0 base)
  let ctx : Data.Live.Context := [(.one,typing 1 base),(.zero,tm),
    (.one,typing 3 fn),(.zero,tm),(.one,typing 5 base),(.zero,tm)]
  let admits := fun xs => Data.Live.admits d xs p
  if tag == "bind-reusable" then return !admits ctx
  unless admits ctx && Data.Live.typed d ctx "mirror" pair swapped &&
      Data.Live.specialize d ctx 2 bind == some [fn] &&
      Data.Live.specialize d ctx 4 bind == some [base] &&
      !Data.Live.typed d ctx "mirror" (leaf 2 base) swapped do return false
  -- A repeated parameter must match throughout the type pattern.
  unless admits [(.many,typing 1 fn),(.zero,tm)] &&
      !admits [(.many,typing 1 (arr base fn)),(.zero,tm)] do return false
  -- The same well-typed parameter may refer to an older type but
  -- cannot use one introduced by a later block in the context.
  let before : Data.Live.Context := [(.one,typing 1 (.var 2)),(.zero,tm),(.zero,tp)]
  let after : Data.Live.Context := [(.zero,tp),(.one,typing 2 (.var 0)),(.zero,tm)]
  unless admits before && Data.Live.specialize d before 1 bind == some [.var 2] &&
      Data.has d.sig (Data.Live.env after) (.var 0) tp && !admits after &&
      (Data.Live.specialize d after 0 bind).isNone do return false
  let live := Data.Live.execute d ctx [true,true,true]
  return live pair == live swapped && live pair == (if tag == "bind" then some [1] else none)

-- These fresh names exist only to submit the returned rule tree to
-- the LF compiler. Graph replay compares the original lexical slots.
private def localNames : No.RuleTree.Term → No.RuleTree.Term
  | .app name args =>
    let label := if name.startsWith "var " then "slot" ++ name.drop 4 else name
    .app label (args.map (fun a => (a.1,localNames a.2)))
decreasing_by
  rename_i h
  have smaller := List.sizeOf_lt_of_mem h
  cases a
  simp at smaller ⊢
  omega

private def issueOpen (d : Data.Checked) (graph name index : String) : Option String := do
  let rows ← No.EventText.tableBody "NO-LF-1" graph 1048576
  let (ctx,x,y) ← Data.Live.goalAt d rows (← No.EventText.number index)
  let [p] := d.group.members | failure
  guard (uniform d && admits d ctx p && typed d ctx p.family x y)
  let w ← choose d ctx x
  guard (reopen d w.value = y)
  let answer ← Data.Live.object d (reopen d w.value)
  let names := (List.range (ctx.length+1)).reverse.map fun i => s!"slot{i}"
  guard (names.all fun n => !((Source.required d).contains n))
  let term := localNames (.app "slot0" [(false,w.proof),(false,answer)])
  return name ++ " = " ++ String.intercalate " " names ++ " => " ++
    No.RuleTree.Replay.render term ++ "."

-- Control the actual slot projection as well as the yes/no result.
private def contextCase (tag text graph : String) : Bool := Id.run do
  let some p := checkText text | return false
  unless (No.Stlc.Hoas.Normalized.recognize p).isSome do return false
  let some x := No.Stlc.Hoas.Contextual.check text "under" graph | return tag == "outside"
  let linked := No.Stlc.Hoas.Contextual.replay text "under" graph
  let convert := fun n => (No.Stlc.Hoas.Contextual.convert n text "under" graph).isSome
  if tag == "convert" then return linked.isNone && !convert 0 && convert 32
  if tag == "different" || tag == "crossed" then
    let some focus := No.Stlc.Hoas.Contextual.locate text "under" graph | return false
    let agrees := (No.Stlc.Hoas.Contextual.domains focus).isSome
    return linked.isNone && !convert 32 && agrees == (tag == "different")
  unless linked.isSome && convert 0 do return false
  let targets := No.Stlc.Hoas.Contextual.targets x.path
  let address := No.Stlc.Hoas.Contextual.address x.path
  match tag, x.path with
  | "same", [.bind .many .base] => return targets == [none]
  | "value", [.value .one .base] => return targets == [some 0] && [address 0,address 1] == [2,3]
  | "siblings", [.value .many .base,.value .one .base] =>
    return targets == [some 0,some 1] && (List.range 4).map address == [2,3,6,7]
  | "step", [.step (.arr .base .base),.bind .one (.arr .base .base)] =>
    return targets == [none,some 0,none] && (List.range 6).map address == [2,3,4,5,6,7]
  | _,_ => return false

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
    if let ["context",tag] := expect.splitOn " " then
      unless contextCase tag plan graph do
        throw (IO.userError s!"wrong contextual projection at {i} ({tag})")
      continue
    if let ["choose",name,index] := expect.splitOn " " then
      let (metadata,tail) := header.span fun row => !row.startsWith "block "
      let (blocks,_) := tail.span (·.startsWith "block ")
      let some d := Data.Live.check metadata blocks graph plan
        | throw (IO.userError "unlinked open schedule")
      let some text := issueOpen d graph name index | throw (IO.userError "no ordered witness")
      IO.println text
      continue
    if ["open","later","crossed","outside"].contains expect then
      let (metadata,tail) := header.span fun row => !row.startsWith "block "
      let (blocks,_) := tail.span (·.startsWith "block ")
      let name := entries[n*i+3]!
      let dag := entries[n*i+4]! ++ "\n"
      let some d := Data.Live.check metadata blocks graph plan
        | throw (IO.userError s!"missing live schedule at {i}")
      if expect == "crossed" then
        let some lines := No.EventText.tableBody "NO-LF-1" dag 1048576
          | throw (IO.userError "missing graph")
        let footer :: body := lines.reverse | throw (IO.userError "missing binding")
        unless (Data.Live.proposal d body.reverse footer).isSome do
          throw (IO.userError "crossed graph failed before comparing the continuation")
      let hit := Data.Live.checkOpen metadata blocks graph plan name dag
      if let some (a,t) := hit then
        unless uniform d && covers d a.ctx do
          throw (IO.userError "unexpected uncovered payload in open execution")
        if expect == "later" then
          let some w := choose d a.ctx a.input | throw (IO.userError "no earlier witness")
          unless reopen d w.value == a.answer do
            throw (IO.userError "later witness changed the answer")
        unless (selected d a t).isSome == (expect == "open") do
          throw (IO.userError s!"wrong clause priority at {i} ({expect})")
      -- Recheck from only the public plan and the supplied LF graph.
      let agrees := match checkOrdered plan dag with
        | .ok first => expect == (if first then "open" else "later")
        | .error .invalid => expect == "crossed" || expect == "outside"
        | .error (.exhausted _) => false
      unless agrees do
        throw (IO.userError s!"plan-relative open execution mismatch at {i} ({expect})")
      unless hit.isSome == (expect == "open" || expect == "later") do
        throw (IO.userError s!"open execution mismatch at {i} ({expect})")
      continue
    let typed := ["bind","bind-many","unknown","bind-reusable","stale-block"].contains expect
    if typed || ["uncovered","local-tree","local-output","overlap","linear","reuse","erased","stale","imbalance"].contains expect then
      let (metadata,tail) := header.span fun row => !row.startsWith "block "
      let (blocks,_) := tail.span (·.startsWith "block ")
      let test := if typed then bindingCase else resourceCase
      unless test expect metadata blocks graph plan do
        throw (IO.userError s!"resource case failed at {i} ({expect})")
      continue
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

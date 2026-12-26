import ScalarTrial

/- Generate the checked rows and their local probe schedule. The Rust
   comparison measures the full reader on these exact certificates.
   Compare each phase and the predicted peak before issuing a key. -/
open No SignedText QuadraticProduct
open ReplayTrace (Phase)

private def numbers (xs : List Nat) :=
  String.intercalate " " (xs.map toString)

private def position (d : Application) (c : Deck) (row : Array Int) : Option Nat := do
  let k := (d.shown row).toList
  let i ← rank d c k
  guard (issue d c i == some row)
  return i


-- Check the attaining cut again with pooled numeral loading and an
-- owned answer. Use a single hash bucket so rollback must restore
-- the same head even when different magnitudes collide.
private def cutoff (q : Problem) (labels : ScalarTrial.Labels) (ambient : Bool)
    (p : AnswerPhases.Program) (vs : Array Int) (peak : Nat) : Bool := Id.run do
  let hash : WordPool.Hash := fun _ => 0
  let (_,s) := WordPool.Store.empty.assign hash [1] true
  let arena := #[LiteralSpine.Node.widening,.family q.call.family.name]
  for budget in [peak,peak+1] do
    let some (t,key) := ScalarTrial.deliver hash s arena 0 1 q labels ambient p vs budget
      | return false
    unless t.values == s.values && t.links == s.links && t.heads 0 == s.heads 0 do
      return false
    if budget == peak then
      unless key.isNone do return false
    else
      let some parts := key | return false
      let cells := (AnswerKey.arguments parts).map fun f =>
        (⟨f.tag,.pooled f.limbs⟩ : AnswerKey.Cell)
      unless cells.map AnswerKey.Cell.value == (q.call.shown vs).toList &&
          cells.map AnswerKey.Cell.isInt == q.call.family.sorts.toList.map (!·) do return false
  return true

private def run (ambient : Bool) (source : String) : IO Unit := do
  let some p := problem "16" source | throw (IO.userError "expected a signed application")
  let d := p.call
  let some c := generate d | throw (IO.userError "could not separate polynomial components")
  let ks := order d
  let n := Rectangle.width (axes d c)
  let labels : ScalarTrial.Labels := ⟨0,1,2,3,4,5⟩
  let shape := ScalarTrial.shape d labels ambient
  let some b := AnswerPhases.compile d shape | throw (IO.userError "unsupported reader")
  let some (peakRank,peak) := ScalarTrial.measure d c labels ambient
    | throw (IO.userError "could not find the attaining rank")
  IO.println (numbers [n,ks.length,peakRank,peak])
  let mut profiles := #[]
  for i in [:n] do
    let some vs := issue d c i | throw (IO.userError "unresolved rank")
    if i == peakRank then
      unless cutoff p labels ambient b vs peak do throw (IO.userError "wrong pooled cutoff")
    let text := certificate p vs
    let visits := InputCharge.visits d vs
    let ticks := ComputedReplay.ticks shape b vs visits
    let count (phase : Phase) := ticks.countP (·.1 == phase)
    let k := (d.shown vs).toList
    unless (ComputedReplay.read d shape (ticks.length+1) text) == .accepted k ticks &&
        (ComputedReplay.read d shape ticks.length text) == .exhausted ticks &&
        recover d c k == some vs && rank d c k == some i do
      throw (IO.userError "source replay or inverse mismatch")
    let observation := (vs.map fun v => decide (0 ≤ v), ComputedLine.digits d vs)
    let prior := profiles.idxOf observation
    profiles := profiles.push observation
    let some indices := ks.mapM (fun owner =>
      position d c (ReplayBudget.single d.query (owners d) (seed d c) owner vs))
      | throw (IO.userError "missing component trial")
    unless indices.sum == i do throw (IO.userError "wrong aggregate rank")
    IO.println (numbers [i,prior,count .parse,count .key])
    IO.println (String.intercalate " " (k.map DecimalText.signed))
    IO.println (numbers visits)
    for stage in [Phase.claimElab,.claimCheck,.matching,.proofElab,.proofCheck] do
      IO.println (numbers (ticks.filterMap fun (phase,label) =>
        if phase = stage then some label else none))
    IO.println (numbers indices)
    IO.println text
  for owner in ks do
    let some ranks := (ReplayBudget.probes d (slice d c owner)).mapM (position d c)
      | throw (IO.userError "missing probe")
    IO.println (numbers ranks)

def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).trim.splitOn "\n" do
    match line.splitOn "\t" with
    | ["true",decl,query] => run true (decl ++ "\n" ++ query)
    | ["false",decl,query] => run false (decl ++ "\n" ++ query)
    | _ => throw (IO.userError "expected elaboration mode and source")

import QuadraticAdmission
import ClaimElab

/- Generate the checked rows and their local probe schedule. The Rust
   comparison measures the full reader on these exact certificates.
   Proof elaboration and proof checking are measured by Rust alone. -/
open No SignedText QuadraticProduct
open ReplayTrace (Phase)

private def numbers (xs : List Nat) :=
  String.intercalate " " (xs.map toString)

private def position (d : Application) (c : Deck) (row : Array Int) : Option Nat := do
  let k := (d.shown row).toList
  let i ← rank d c k
  guard (issue d c i == some row)
  return i

private def run (ambient : Bool) (source : String) : IO Unit := do
  let some p := problem "16" source | throw (IO.userError "expected a signed application")
  let d := p.call
  let some c := generate d | throw (IO.userError "could not separate polynomial components")
  let ks := order d
  let n := Rectangle.width (axes d c)
  let el := ClaimElab.shape d ⟨0,1⟩ ambient ⟨[],[],[],[],fun _ _ _ => []⟩
  let shape := ClaimVisit.shape d ⟨0,1,2,3⟩ el
  let some b := AnswerPhases.compile d shape | throw (IO.userError "unsupported reader")
  IO.println (numbers [n,ks.length])
  let mut profiles := #[]
  for i in [:n] do
    let some vs := issue d c i | throw (IO.userError "unresolved rank")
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
    for stage in [Phase.claimElab,.claimCheck,.matching] do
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
    | ["true",source] => run true source
    | ["false",source] => run false source
    | _ => throw (IO.userError "expected elaboration mode and source")

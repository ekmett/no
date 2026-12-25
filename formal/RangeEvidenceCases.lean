import RangeEvidence
import Lean.Data.Json

/- Test-only observations from decoder::range_law::compare. Compare
   independently reconstructed bounds, mass, proof slot and public
   suffix. The caller supplies no decoder state for intermediate steps. -/
open No WeightedTable GraphEvidence

private structure Choice where
  count : Nat
  weights : List Nat
  index : Nat
  deriving Lean.FromJson

private structure Terminal where
  bits : String
  low : String
  high : Option String
  width : Nat
  depth : Nat
  graph : Option String
  steps : List Choice
  deriving Lean.FromJson

private structure Sample where
  source : String
  claim : String
  selected : String
  words : List Nat
  size : Nat
  rank : Nat
  slot : Nat
  used : Nat
  word : Nat
  left : Nat
  terminals : List Terminal
  deriving Lean.FromJson

private def binary (s : String) : Option (List Bool) := do
  guard (s.data.all fun c => c == '0' || c == '1')
  return s.data.map (· == '1')

private def terminalTrace (e : Terminal) : Option (Trace String) := do
  let input ← binary e.bits
  let steps : List RangeBound.Request :=
    e.steps.map (fun r => ⟨r.count,r.weights,r.index⟩)
  let cursor ← RangeBound.replay input steps
  let c := cursor.receipt e.graph
  let upper ← e.high.mapM binary
  guard (cursor.used == input && c.observation.low == some (← binary e.low) &&
    c.observation.high == upper && c.hi-c.lo == e.width && c.depth == e.depth)
  return (input,steps,e.graph)

private def check (sample : Sample) : Option String := do
  let problem ← SignedText.problem "16" sample.source
  let d := problem.call
  let traces ← sample.terminals.mapM terminalTrace
  guard (sample.words.all (· < 2^64))
  let tape := BitTape.fromWords (sample.words.map Nat.toUInt64)
  let (k,p,t) ← drawRange d traces tape
  let ts ← traces.mapM (annotate d)
  let cs ← ts.mapM RangeBound.receive
  let table := evidence d Proof.assignment (events cs)
  guard (table.classes.size == sample.size && table.classes.keys[sample.rank]? == some k &&
    table.classes[k]? == some sample.slot && table.saved[sample.slot]? == some p &&
    p.text == sample.selected)
  guard (t.used == sample.used && t.left == sample.left && t.word.toNat == sample.word &&
    BitTape.stream t == (BitTape.stream tape).drop sample.used && t.words.isEmpty)
  let (wire,raw) ← ProbeOpening.write problem p.assignment.toArray
  let (_,claim) ← SignedOpening.link "16" sample.source wire raw p.text
  return claim

-- Preserve the weights and consumed bits. Even with equal weights,
-- the selected ordinal must be the one recorded by the solver.
private def shifted (sample : Sample) : Option Sample := do
  let some i := sample.terminals.findIdx? (fun e => e.steps.any (·.count > 1)) | failure
  let e ← sample.terminals[i]?
  let j ← e.steps.findIdx? (·.count > 1)
  let r ← e.steps[j]?
  let steps := e.steps.set j {r with index := (r.index+1)%r.count}
  return {sample with terminals := sample.terminals.set i {e with steps}}

-- Exchange two legal arrivals behind one key. Coverage, class
-- masses, public rank, slot and suffix all survive. The old retained
-- proof must fail and the new first proof must succeed.
private def switched (s : Sample) : Option (Sample × String) := do
  let d ← SignedText.Application.parse s.source
  let (shown,inputs) ← SignedGraph.coordinates d s.selected
  let i ← s.terminals.findIdx? (fun c => c.graph == some s.selected)
  let j ← s.terminals.findIdx? fun c =>
    (c.graph.bind (SignedGraph.coordinates d)).any fun (v,h) => v == shown && h != inputs
  let a ← s.terminals[i]?
  let b ← s.terminals[j]?
  return ({s with terminals := (s.terminals.set i b).set j a},← b.graph)

def main : IO Unit := do
  let mut uniform := false
  let mut equal := false
  let mut weighted := false
  let mut changed := false
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if line.isEmpty then continue
    let sample : Sample ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
    unless check sample == some sample.claim do
      throw (IO.userError "range replay disagrees with committed Rust callbacks")
    let some bad := shifted sample | throw (IO.userError "missing nontrivial ordinal")
    unless (check bad).isNone do throw (IO.userError "accepted a shifted ordinal")
    -- Flip an unused bit, leaving every consumed bit unchanged.
    if sample.left > 0 then
      let last := sample.words.length-1
      let some word := sample.words[last]? | throw (IO.userError "missing public word")
      unless (check {sample with words := sample.words.set last (word ^^^ 1)}).isNone do
        throw (IO.userError "accepted a different public suffix")
    let choices := sample.terminals.flatMap Terminal.steps
    uniform := uniform || choices.all (·.weights.isEmpty)
    let allOnes := choices.any (fun r => r.weights.length > 1) &&
      choices.all (fun r => r.weights.all (· == 1))
    equal := equal || allOnes
    weighted := weighted || choices.any (fun r => r.weights.any (· != 1))
    if allOnes then
      if let some (moved,next) := switched sample then
        let some fresh := check {moved with selected := next}
          | throw (IO.userError "failed to recover the new first proof")
        unless (check moved).isNone && fresh != sample.claim do
          throw (IO.userError "callback order lost behind an equal-weight key")
        changed := true
  unless uniform && equal && weighted && changed do
    throw (IO.userError "missing a weighted, uniform or repeated-key control")

import DrawOpening

/- Compile original claims with no-check. The paths below are explicit
   legal partitions, independent of discovery order and search cost. -/
open No Exposure WeightedTable GraphEvidence

private def source := "p : int -> type = z => lt -3 z & lt z 0. %query p (sub (int_mul X X) 2)."

private def compile (check file : String) (d : SignedText.Application) (z x : Int) : IO String := do
  let graph ← IO.FS.withTempFile fun handle claim => do
    handle.putStrLn s!"%check decide : ({d.query.name} {z}).\n%inputs {x}."
    handle.flush
    IO.Process.run {cmd := check, args := #["--compile-proof",claim.toString,file]}
  unless SignedGraph.coordinates d graph == some (#[z],#[x]) do
    throw (IO.userError s!"wrong graph coordinates for {x}")
  return graph

-- The signed opening suite's shifted square has two private inputs
-- for key 4. Rank two selects that key in either arrival order.
private def testShifted (check : String) : IO Unit := do
  let src := "square : int -> type = z => not (lt z 0) & ne z 3 & lt z 10.\n" ++
    "%query square (int_mul (sub X 126) (sub X 126)).\n"
  let some narrow := SignedText.problem "8" src | throw (IO.userError "missing 8-bit plan")
  let some wide := SignedText.problem "16" src | throw (IO.userError "missing 16-bit plan")
  let paths ← IO.FS.withTempFile fun handle file => do
    handle.putStr src
    handle.flush
    let rows ← (List.range 7).mapM fun (i : Nat) => do
      let x := (i : Int) + 123
      let graph ← compile check file.toString narrow.call ((x-126)*(x-126)) x
      return (⟨i,i+1,some graph⟩ : Path String)
    return rows ++ [⟨7,8,none⟩]
  let tape : BitTape.Tape := ⟨#[true,false,true],0,0,0,[]⟩
  let some (k,a,t) := draw narrow.call 3 paths tape | throw (IO.userError "first draw")
  let some (j,b,u) := draw narrow.call 3 paths.reverse tape | throw (IO.userError "second draw")
  unless k == [4] && j == k && a.inputs == #[124] && b.inputs == #[128] &&
      BitTape.stream t == [true] && BitTape.stream u == [true] do
    throw (IO.userError "changed key, hidden proof order or tape suffix")
  let checkBytes := fun width (d : SignedText.Problem) (proof wrong : Proof) => do
    let row := proof.assignment.toArray
    let some full := SignedGraph.graphValues width src proof.text
      | throw (IO.userError "drawn graph did not fit")
    let some (wire,raw) := ProbeOpening.write d row
      | throw (IO.userError "missing compact opening")
    let some (body,claim) := SignedOpening.link width src wire raw proof.text
      | throw (IO.userError "drawn proof did not open")
    unless SignedText.build d row == some full && SignedText.recover d full == some row &&
        RecordLimbs.compactBytes wire raw == some body && claim == SignedText.certificate d row &&
        (SignedOpening.link width src wire raw wrong.text).isNone do
      throw (IO.userError "incorrect signed opening or private substitution")
  checkBytes "16" wide a b
  checkBytes "16" wide b a
  checkBytes "8" narrow a b
  let some deck := AnswerSupport.support narrow.call (SignedText.within narrow)
    | throw (IO.userError "missing width-filtered support")
  unless (SignedGraph.graphValues "8" src b.text).isNone &&
      (ProbeOpening.write narrow b.assignment.toArray).isNone &&
      deck.witness k == some [4,124] do
    throw (IO.userError "width filtering replaced the drawn proof")

def main (args : List String) : IO Unit := do
  let [check] := args | throw (IO.userError "expected a path to no-check")
  let some d := SignedText.Application.parse source | throw (IO.userError "source rejected")
  let (a,b,c) ← IO.FS.withTempFile fun handle file => do
    handle.putStrLn source
    handle.flush
    let proof := fun x => compile check file.toString d (x*x-2) x
    return (← proof (-1),← proof 0,← proof 1)
  let paths : List (Path String) := [⟨0,1,some a⟩,⟨2,4,some b⟩,⟨1,2,some c⟩]
  let pick := fun ps bit => (draw d 2 ps ⟨#[bit,true],0,0,0,[]⟩).map
    fun (k,p,t) => (k,p.inputs,p.text,BitTape.stream t)
  unless pick paths false == some ([-2],#[0],b,[true]) &&
      pick paths.reverse false == pick paths false &&
      pick paths true == some ([-1],#[-1],a,[true]) &&
      pick paths.reverse true == some ([-1],#[1],c,[true]) do
    throw (IO.userError "wrong public rank, private completion or tape suffix")
  -- A legal alternative can still leave a hole in the private census.
  let missing := paths.set 0 ⟨0,1,some c⟩
  unless (read d missing).isSome && (pick missing false).isNone do
    throw (IO.userError "accepted incomplete private support")
  -- Split an interval so the same complete support survives a real failure.
  -- Neither malformed text nor a readable graph with a wrong input may
  -- turn into that failure, even when the winning proof came earlier.
  let extra := fun answer => paths.set 1 ⟨2,3,some b⟩ ++ [⟨3,4,answer⟩]
  let malformed := a.replace "\ninput " "\ninput bad "
  let shifted := c.replace "int 1\nquery" "int 0\nquery"
  unless pick (extra none) true == pick paths true && (SignedGraph.readGraph d shifted).isSome &&
      (read d (extra (some shifted))).isNone && (read d (extra (some malformed))).isNone do
    throw (IO.userError "invalid success confused with a terminal failure")
  testShifted check

import EvidenceDraw

/- Compile original claims with no-check. The paths below are explicit
   legal partitions, independent of discovery order and search cost. -/
open No Exposure WeightedTable GraphEvidence

private def source := "p : int -> type = z => lt -3 z & lt z 0. %query p (sub (int_mul X X) 2)."

private def compile (check file : String) (d : SignedText.Application) (x : Int) : IO String := do
  let z := x*x - 2
  let graph ← IO.FS.withTempFile fun handle claim => do
    handle.putStrLn s!"%check decide : (p {z}).\n%inputs {x}."
    handle.flush
    IO.Process.run {cmd := check, args := #["--compile-proof",claim.toString,file]}
  unless SignedGraph.coordinates d graph == some (#[z],#[x]) do
    throw (IO.userError s!"wrong graph coordinates for {x}")
  return graph

def main (args : List String) : IO Unit := do
  let [check] := args | throw (IO.userError "expected a path to no-check")
  let some d := SignedText.Application.parse source | throw (IO.userError "source rejected")
  let (a,b,c) ← IO.FS.withTempFile fun handle file => do
    handle.putStrLn source
    handle.flush
    let proof := compile check file.toString d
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

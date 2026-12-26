import SignedRetained

/- Cross-check the source-derived plan, comparison expansion and packed
   payload with the Rust compiler in ring::tests::compare_lean. -/
open No No.Record No.SignedRetained

private def runCase (dir name width source answer : String) : IO Unit := do
  let some d := SignedText.problem width source | throw (IO.userError "bad signed source")
  let some ring := SignedText.planText width source | throw (IO.userError "bad ring plan")
  let some row := SignedText.valuesText width source answer | throw (IO.userError "bad answer")
  let some (full,b) := pack d ring row | throw (IO.userError "bad full record")
  let some xs := prepare d.ring full | throw (IO.userError "bad assignment")
  let compact := String.intercalate " " ("$boundary" :: (Boundary.pack d.ring xs).map toString)
  let some (_,a) := SignedText.link width source ring compact | throw (IO.userError "bad link")
  unless pack d ring compact == some (full,b) && replay d b == some (full,a) &&
      SignedText.build d a == some full do throw (IO.userError "changed signed witness")
  let p := original d
  let m := middle d full
  let statement := Compare.render p
  unless TextRecord.decodePlan statement == some p && TextRecord.decodeValues (Compare.words m) == some m &&
      Compare.expand p m == some full do throw (IO.userError "invalid intermediate record")
  let first::tail := b | throw (IO.userError "expected nonempty fixture")
  unless (pack d statement row).isNone && (replay d tail).isNone &&
      (replay d ((first ^^^ 1)::tail)).isNone do throw (IO.userError "accepted wrong plan or bytes")
  let file := fun ext => s!"{dir}/{name}.{ext}"
  IO.FS.writeFile (file "air") statement
  IO.FS.writeFile (file "middle") (Compare.words m)
  IO.FS.writeFile (file "ring") ring
  IO.FS.writeFile (file "values") row
  IO.FS.writeFile (file "compact") compact
  IO.FS.writeBinFile (file "bytes") (ByteArray.mk b.toArray)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a test directory")
  -- Same displayed square, different hidden operand.
  let square := "positiveDigit : int -> type = z => lt 0 z & lt z 10\n%query positiveDigit (X*X)\n"
  runCase dir "negative" "8" square "$values 4 -2"
  runCase dir "positive" "8" square "$values 4 2"
  -- guards-96 from proof/bench/destinations.py.
  let terms := (List.range 96).map fun i => s!"ne (add x {i+1}) y"
  let source := "guards : int -> int -> int -> type = x y z =>\n  " ++
    String.intercalate " & " terms ++
    " & ne (add x y) 0 & not (ne (mul (add x y) (add x y)) z)\n%query guards _ _ _\n"
  let x := 2^124 + 8
  runCase dir "guards" "256" source s!"$values {x} -1 {(x-1)^2}"

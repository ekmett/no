import SlotBits

/- Test-only word replay for decoder::answers::bit_tape. The Rust
   test supplies the actual words, independently of the seed. -/
open No.BitTape

private def casesFor (line : String) : Option (List String) := do
  let count :: used :: word :: left :: cache :: words := line.splitOn " " | failure
  let count ← count.toNat?
  let 'b' :: bits := cache.data | failure
  guard (bits.all fun b => b == '0' || b == '1')
  let initial := Tape.mk (bits.map (· == '1')).toArray (← used.toNat?)
    (← word.toNat?).toUInt64 (← left.toNat?) ((← words.mapM String.toNat?).map Nat.toUInt64)
  guard (initial.used ≤ initial.bits.size ∧ initial.left ≤ 64)
  let mut s := initial
  let mut picks := #[]
  let mut output := #[]
  for n in (List.range count).reverse.map Nat.succ do
    let (i,t) ← below n s
    output := output.push (String.intercalate " "
      ([n,i,t.used-s.used,t.bits.size-t.used,t.word.toNat,t.left].map toString))
    picks := picks.push i
    s := discard t
  let (slots,rest) ← draw count initial
  guard (slots == picks.toList && rest.words.isEmpty && stream rest == stream s)
  return output.toList

def main : IO Unit := do
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    unless line.isEmpty do
      let some rows := casesFor line | throw (IO.userError "invalid bit-tape case")
      for row in rows do IO.println row

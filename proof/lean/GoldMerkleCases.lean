import BoundedRead
import GoldAdmission
import GoldPlainReceipt
import RuntimeHash

open No No.Encoding

private def nibble (x : UInt8) : Option UInt8 :=
  if 48 ≤ x && x ≤ 57 then some (x-48)
  else if 97 ≤ x && x ≤ 102 then some (x-87)
  else none

private def bytes (s : String) : Option ByteArray := do
  let raw := s.toUTF8
  guard (raw.size % 2 = 0)
  let mut out := ByteArray.emptyWithCapacity (raw.size / 2)
  for i in [:raw.size / 2] do
    let a ← nibble raw[2*i]!
    let b ← nibble raw[2*i+1]!
    out := out.push (16*a+b)
  return out

-- A deterministic cursor is available only in this test executable.
-- Split large requests at a non-word boundary, and never read ahead.
private def pull (tape : ByteArray) : BoundedRead.Pull Unit Nat := fun n i =>
  let chunk := tape.extract i (i + min 1021 n.toNat)
  .ok chunk (i + chunk.size)

private def unread (tape : ByteArray) (i : Nat) (xs : Bytes) :=
  i ≤ tape.size ∧ xs = tape.data.toList.drop i

private theorem law (tape : ByteArray) : BoundedRead.Law (pull tape) (unread tape) := by
  intro i bs n chunk j start pos _ hit
  obtain ⟨inside,rfl⟩ := start
  cases hit
  let k := min 1021 n.toNat
  let part := tape.extract i (i+k)
  have eq : part.data.toList = (tape.data.toList.drop i).take k := by
    simp [part,ByteArray.extract,ByteArray.copySlice,ByteArray.empty,List.extract_eq_drop_take]
    exact .inr (Nat.zero_le _)
  have size : part.size = min k (tape.size-i) := by
    simpa only [ByteArray.size,Array.length_toList,List.length_take,List.length_drop]
      using congrArg List.length eq
  change part.size ≤ n.toNat ∧ (part.size = 0 → tape.data.toList.drop i = []) ∧ _
  refine ⟨by unfold k at *; omega,fun empty => List.drop_eq_nil_of_le ?_,?_⟩
  · rw [Array.length_toList]
    change tape.size ≤ i
    unfold k at *
    omega
  · refine ⟨(tape.data.toList.drop i).drop part.size,?_,
      by change i + part.size ≤ tape.size; omega,List.drop_drop⟩
    have prefixEq : part.data.toList = (tape.data.toList.drop i).take part.size := by
      rw [eq,size]
      by_cases h : k ≤ tape.size-i
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by simp [ByteArray.size] at *; omega),
          List.take_of_length_le (by simp [ByteArray.size])]
    rw [prefixEq,List.take_append_drop]

private theorem replay {hash plan values job tape result used}
    (ready : GoldAdmission.prepareWriter hash 256 .padded plan values = .ok job)
    (ran : BoundedRead.issue (pull tape) job 0 = .ok result used) :
    result.toOption.join = GoldAdmission.issue hash .padded plan values tape.data.toList ∧
    (result = .error () ↔ BoundedRead.leftover job tape.data.toList = none) ∧
    unread tape used ((BoundedRead.leftover job tape.data.toList).getD []) := by
  rw [GoldAdmission.issue,ready]
  exact BoundedRead.issue_ok (law tape) (show unread tape 0 tape.data.toList from
    ⟨Nat.zero_le _,rfl⟩) ran

#print axioms replay

private def hashes : NativeFri.Suite := ⟨RuntimeHash.blake3,RuntimeHash.shake256⟩

-- The header gives the consumed prefix length and either a packet
-- length, a normal refusal, or an entropy short read. Only the latter
-- omits the sentinel. Read the large fields as raw bytes, not hex.
private def padded (stdin : IO.FS.Stream) (source values count allowance outcome : String) : IO Bool := do
  unless source.utf8ByteSize ≤ 2*GoldWriterInput.planLimit &&
      values.utf8ByteSize ≤ 2*GoldWriterInput.recordLimit do return false
  let some plan := bytes source | return false
  let some inputs := bytes values | return false
  let some used := count.toNat? | return false
  let .ok job := GoldAdmission.prepareWriter hashes 256 .padded plan inputs | return false
  let .padded cap _ := job | return false
  unless allowance == toString cap && used ≤ cap do return false
  let short := outcome == "short"
  let refused := outcome == "refused"
  let some n := (if short || refused then some 0 else outcome.toNat?) | return false
  unless n ≤ GoldCRTReader.limit do return false
  let size := used + if short then 0 else 1
  let tape ← BoundedRead.readUpTo stdin.read size
  unless tape.size == size do return false
  let expected ← BoundedRead.readUpTo stdin.read n
  unless expected.size == n do return false
  let .ok result pos := BoundedRead.issue (pull tape) job 0 | return false
  unless pos == used do return false
  if short then return result matches .error ()
  unless tape[used]? == some 0xa5 do return false
  if refused then return result matches .ok none
  let .ok (some proof) := result | return false
  return n > 0 && proof.toArray == expected.data &&
    GoldAdmission.verify hashes 256 .padded plan none expected

private def check (fields : List String) : Option Unit := do
  match fields with
  -- Only the test harness supplies the nonce tape.
  | ["issue",source,values,tape,expected] =>
    let proof ← GoldPlainReceipt.raw hashes 256 (← bytes source) (← bytes values)
      (← bytes tape).data.toList
    guard (proof.toArray == (← bytes expected).data)
  | [source,mode,proof] =>
    let plan ← String.fromUTF8? (← bytes source)
    let profile ← match mode with
      | "0" => some GoldProtocol.Mode.plain
      | "1" => some GoldProtocol.Mode.padded
      | _ => none
    guard (GoldCRTReader.verify hashes 256 profile plan (← bytes proof).data.toList)
  | _ => failure

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut count := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let valid ← match line.trim.splitOn " " with
      | ["padded",src,values,used,cap,outcome] => padded stdin src values used cap outcome
      | fields => pure (check fields).isSome
    unless valid do
      IO.eprintln "rejected Goldilocks batch"
      return 1
    count := count + 1
  IO.println s!"verified {count} batches"
  return 0

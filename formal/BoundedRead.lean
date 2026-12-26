import GoldVerifierInput

/- The driver supplies a handle read. Every positive short fragment is
   appended and the remaining budget shrinks by the bytes returned.
   Only the primitive read and its external effects are assumptions. -/
namespace No.BoundedRead
set_option autoImplicit false
open Encoding (Bytes)
open GoldVerifierInput (Read reader packets)
open GoldWriterInput (Job)

-- IO is EStateM IO.Error IO.RealWorld. This is the same loop for a
-- handle and for an instrumented cursor, including error propagation.
variable {ε σ : Type}
abbrev Pull (ε σ : Type) := USize → EStateM ε σ ByteArray

def request (left : Nat) := (min 65536 left).toUSize

private def fill (read : Pull ε σ) (left : Nat) (acc : ByteArray) : EStateM ε σ ByteArray := do
  if _done : left = 0 then return acc
  else
    let chunk ← read (request left)
    if _eof : chunk.size = 0 then return acc
    else fill read (left - chunk.size) (acc ++ chunk)
termination_by left
decreasing_by omega

def readUpTo (read : Pull ε σ) (n : Nat) := fill read n ByteArray.empty

def stream (read : Pull ε σ) : Read → EStateM ε σ Bool
  | .done result => pure result
  | .ask n _ next => do stream read (next (← readUpTo read n))

private def budget : Job → Nat
  | .done _ => 0
  | .plain .. => 1
  | .padded n _ => n

private theorem less {j : Job} {n h next}
    (hit : j.step = .read n h next) (chunk : Bytes) : budget (next chunk) < budget j := by
  cases j with
  | done => contradiction
  | plain => cases hit; exact Nat.zero_lt_one
  | padded n p =>
    rw [Job.step] at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    cases hit
    simp only [budget]
    omega

-- A short entropy tape is a distinct CLI error. A complete tape can
-- still yield a normal refusal from the writer.
def issue (read : Pull ε σ) (j : Job) : EStateM ε σ (Except Unit (Option Bytes)) := do
  match _hit : j.step with
  | .done result => return .ok result
  | .read n _ next =>
    let chunk ← readUpTo read n
    if chunk.size ≠ n then return .error ()
    else issue read (next chunk.data.toList)
termination_by budget j
decreasing_by exact less _hit _

theorem request_bounds {n : Nat} (pos : 0 < n) :
    0 < (request n).toNat ∧ (request n).toNat ≤ 65536 ∧ (request n).toNat ≤ n := by
  have eq : (request n).toNat = min 65536 n := USize.toNat_ofNat_of_lt_32 (by omega)
  omega

private theorem appended (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  change (ByteArray.append a b).data.toList = _
  simp [ByteArray.append,ByteArray.copySlice,ByteArray.size]

-- The state may carry arbitrary extra information, e.g. a fragmentation
-- schedule. A successful nonempty request may return any prefix up to
-- its bound. It may return zero bytes only on an empty unread suffix.
def Law (read : Pull ε σ) (cursor : σ → Bytes → Prop) : Prop :=
  ∀ {s bs n chunk t}, cursor s bs → 0 < n.toNat → n.toNat ≤ 65536 →
    read n s = .ok chunk t →
      chunk.size ≤ n.toNat ∧ (chunk.size = 0 → bs = []) ∧
      ∃ rest, bs = chunk.data.toList ++ rest ∧ cursor t rest

private theorem bind_ok {α β : Type} {x : EStateM ε σ α} {f : α → EStateM ε σ β}
    {s y t} (hit : (x >>= f) s = .ok y t) :
    ∃ u v, x s = .ok u v ∧ f u v = .ok y t := by
  change EStateM.bind x f s = _ at hit
  unfold EStateM.bind at hit
  split at hit
  · exact ⟨_,_,by assumption,hit⟩
  · contradiction

variable {read : Pull ε σ} {cursor : σ → Bytes → Prop}
  {s t : σ} {bs : Bytes} {n : Nat} {out : ByteArray}

private theorem fill_ok {s : σ} {bs : Bytes} {n : Nat} (law : Law read cursor) (acc : ByteArray)
    (start : cursor s bs) (hit : fill read n acc s = .ok out t) :
    out.data.toList = acc.data.toList ++ bs.take n ∧ cursor t (bs.drop n) := by
  rw [fill] at hit
  split at hit
  · rename_i empty
    subst n
    cases hit
    simp [start]
  rename_i more
  obtain ⟨chunk,u,got,next⟩ := bind_ok hit
  obtain ⟨lo,hi,need⟩ := request_bounds (Nat.pos_of_ne_zero more)
  obtain ⟨bound,eof,rest,eq,after⟩ := law start lo hi got
  have len : chunk.data.toList.length = chunk.size := by simp [ByteArray.size]
  split at next
  · rename_i empty
    have done := eof empty
    have nil : rest = [] := (List.append_eq_nil_iff.mp (eq.symm.trans done)).2
    subst rest
    cases next
    simp [done,after]
  · have size : chunk.size ≤ n := Nat.le_trans bound need
    obtain ⟨result,tail⟩ := fill_ok law (acc ++ chunk) after next
    have sub : chunk.data.toList.length ≤ n := by omega
    rw [eq,List.take_append,List.drop_append]
    simp [result,appended,List.take_of_length_le sub,List.drop_eq_nil_of_le sub,len,tail]
termination_by n
decreasing_by omega

theorem readUpTo_ok (law : Law read cursor)
    (start : cursor s bs) (hit : readUpTo read n s = .ok out t) :
    out = ⟨(bs.take n).toArray⟩ ∧ cursor t (bs.drop n) := by
  obtain ⟨result,tail⟩ := fill_ok law _ start hit
  exact ⟨ByteArray.ext (by simpa using congrArg List.toArray result),tail⟩

theorem size_ok (law : Law read cursor)
    (start : cursor s bs) (hit : readUpTo read n s = .ok out t) :
    out.size ≤ n ∧ (out.size < n → cursor t []) := by
  obtain ⟨rfl,tail⟩ := readUpTo_ok law start hit
  simp only [ByteArray.size,List.size_toArray,List.length_take]
  refine ⟨by omega,fun short => ?_⟩
  rwa [List.drop_eq_nil_of_le (by omega : bs.length ≤ n)] at tail

-- A parser can stop early, including on failure. Record the unread
-- suffix instead of assuming that every run exhausts the input.
noncomputable def remaining : Read → Bytes → Bytes
  | .done _, bytes => bytes
  | .ask n _ next, bytes => remaining (next ⟨(bytes.take n).toArray⟩) (bytes.drop n)

theorem stream_ok {r : Read} {result : Bool} (law : Law read cursor)
    (start : cursor s bs) (hit : stream read r s = .ok result t) :
    result = r.run bs ∧ cursor t (remaining r bs) := by
  induction r generalizing s bs with
  | done => cases hit; exact ⟨rfl,start⟩
  | ask n _ next ih =>
    rw [stream] at hit
    obtain ⟨chunk,u,got,more⟩ := bind_ok hit
    obtain ⟨rfl,after⟩ := readUpTo_ok law start got
    exact ih _ after more

-- Primitive calls may split the same file at entirely different offsets.
theorem chunking {δ τ : Type} {other : Pull δ τ} {atRest : τ → Bytes → Prop}
    {u v : τ} {r : Read} {x y : Bool}
    (law : Law read cursor) (law' : Law other atRest)
    (left : cursor s bs) (right : atRest u bs)
    (one : stream read r s = .ok x t) (two : stream other r u = .ok y v) : x = y :=
  (stream_ok law left one).1.trans (stream_ok law' right two).1.symm

theorem verifier {hash fuel mode text result} (law : Law read cursor)
    (start : cursor s bs)
    (hit : stream read (GoldVerifierInput.reader hash fuel mode text) s = .ok result t) :
    result = GoldCRTReader.verify hash fuel mode text bs :=
  (stream_ok law start hit).1.trans (GoldVerifierInput.reader_eq ..)

private theorem packets_end {reader : GoldCRTReader.Reader} {bs : Bytes}
    (ok : (packets reader).run bs = true) : remaining (packets reader) bs = [] := by
  induction reader generalizing bs with
  | stop pin => cases pin <;> cases bs <;> first | rfl | contradiction
  | packet next ih =>
    rw [packets,Read.run] at ok
    rw [packets,remaining]
    split at ok <;> try contradiction
    rw [Read.run] at ok
    rw [remaining]
    split at ok
    · rename_i fit
      rw [if_pos fit]
      exact ih _ ok
    · contradiction

theorem accepted_end {hash fuel mode text}
    (law : Law read cursor) (start : cursor s bs)
    (hit : stream read (reader hash fuel mode text) s = .ok true t) : cursor t [] := by
  obtain ⟨ok,after⟩ := stream_ok law start hit
  unfold reader at ok after
  split at ok <;> try contradiction
  rename_i p c eq
  rw [eq] at after
  dsimp only at after
  split at ok
  · rw [Read.run] at ok
    simp [Read.run,ByteArray.size] at ok
    rename_i zero
    have short : bs.length ≤ GoldCRTReader.limit + 1 := by omega
    rw [if_pos zero,remaining,remaining,List.drop_eq_nil_of_le short] at after
    exact after
  · rename_i pos
    rw [if_neg pos,packets_end ok.symm] at after
    exact after

-- Track the writer cursor separately from the result. A writer may
-- refuse after complete reads. Only a missing suffix is an entropy error.
noncomputable def leftover (j : Job) (bs : Bytes) : Option Bytes :=
  match j.step with
  | .done _ => some bs
  | .read n _ next =>
    if n ≤ bs.length then leftover (next (bs.take n)) (bs.drop n) else none
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

theorem issue_ok {s : σ} {bs : Bytes} {j : Job} {result : Except Unit (Option Bytes)}
    (law : Law read cursor) (start : cursor s bs) (hit : issue read j s = .ok result t) :
    result.toOption.join = GoldWriterInput.run j bs ∧
      (result = .error () ↔ leftover j bs = none) ∧
      cursor t ((leftover j bs).getD []) := by
  rw [issue] at hit
  rw [GoldWriterInput.run,leftover]
  cases eq : j.step with
  | done output =>
    rw [eq] at hit
    cases hit
    exact ⟨rfl,by simp,start⟩
  | read n pos next =>
    rw [eq] at hit
    dsimp only
    obtain ⟨chunk,u,got,more⟩ := bind_ok hit
    obtain ⟨rfl,after⟩ := readUpTo_ok law start got
    simp only [ByteArray.size,List.size_toArray,List.length_take] at more
    split at more
    · cases more
      have short : ¬n ≤ bs.length := by omega
      simp only [if_neg short]
      exact ⟨rfl,by simp,by rwa [List.drop_eq_nil_of_le (by omega : bs.length ≤ n)] at after⟩
    · simp only [if_pos (by omega : n ≤ bs.length)]
      exact issue_ok law after more
termination_by budget j
decreasing_by exact less eq _

#print axioms request_bounds
#print axioms readUpTo_ok
#print axioms size_ok
#print axioms stream_ok
#print axioms chunking
#print axioms verifier
#print axioms accepted_end
#print axioms issue_ok

-- A successful bounded job ended before the allowance stopped it.
-- The padded writer therefore returns the very same unread suffix
-- on the full tape, including bytes beyond the allowance.
private theorem padded_run {p : GoldPaddedStream.Program} {bs proof : Bytes} {limit : Nat}
    (sent : GoldWriterInput.run (.padded limit p) bs = some proof) :
    GoldPaddedStream.replay p bs =
      some (proof,(leftover (.padded limit p) bs).getD []) := by
  rw [GoldWriterInput.run,GoldWriterInput.Job.step] at sent
  rw [GoldPaddedStream.replay,leftover,GoldWriterInput.Job.step]
  cases step : p.step with
  | done result =>
    rw [step] at sent
    dsimp only at sent
    rw [sent]
    rfl
  | read n width next =>
    by_cases room : n ≤ limit
    · by_cases enough : n ≤ bs.length
      · simp only [step,if_pos room,if_pos enough] at sent
        simp only [if_pos room,if_pos enough]
        exact padded_run sent
      · simp [step,room,enough] at sent
    · simp [step,room] at sent
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

private theorem short_input {p : GoldPaddedStream.Program} {bs : Bytes} {limit : Nat}
    (miss : leftover (.padded limit p) bs = none) : bs.length < limit := by
  rw [leftover,GoldWriterInput.Job.step] at miss
  cases step : p.step with
  | done => simp [step] at miss
  | read n width next =>
    by_cases room : n ≤ limit
    · by_cases enough : n ≤ bs.length
      · simp only [step,if_pos room,if_pos enough] at miss
        have less := short_input miss
        rw [List.length_drop] at less
        omega
      · omega
    · simp [step,room] at miss
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

-- The semantic writer sees at most the allowed bytes on failure.
-- In particular, exhausting that allowance need not exhaust the tape.
theorem padded_cases {s : σ} {bs : Bytes} {P : Record.Plan}
    {src : SingleRelease.Source P} {hash : NativeFri.Suite} {xs : List Nat}
    {result : Except Unit (Option Bytes)}
    (law : Law read cursor) (start : cursor s bs)
    (hit : issue read (GoldWriterInput.paddedJob hash src xs) s = .ok result t) :
    let limit := GoldPaddedStream.limit P
    let tail := leftover (GoldWriterInput.paddedJob hash src xs) bs
    let prove := GoldPaddedWriter.prove hash src.fuel src.text xs
    match result with
    | .error () => tail = none ∧ cursor t [] ∧ bs.length < limit ∧ prove bs = none
    | .ok none => ∃ rest, tail = some rest ∧ cursor t rest ∧ prove (bs.take limit) = none
    | .ok (some proof) => ∃ rest, tail = some rest ∧ cursor t rest ∧ prove bs = some (proof,rest) := by
  obtain ⟨sent,short,after⟩ := issue_ok law start hit
  have bounded := sent.trans (GoldWriterInput.padded_eq hash src xs bs)
  dsimp only
  cases result with
  | error e =>
    have miss := short.mp rfl
    have lt := short_input miss
    rw [miss] at after
    rw [List.take_of_length_le (Nat.le_of_lt lt)] at bounded
    exact ⟨miss,after,lt,Option.map_eq_none_iff.mp bounded.symm⟩
  | ok output =>
    obtain ⟨rest,tail⟩ := Option.ne_none_iff_exists'.mp (fun h => by cases short.mpr h)
    rw [tail] at after
    cases output with
    | none => exact ⟨rest,tail,after,Option.map_eq_none_iff.mp bounded.symm⟩
    | some proof =>
      have out := padded_run sent.symm
      rw [GoldPaddedStream.exact] at out
      unfold GoldWriterInput.paddedJob at tail
      rw [tail] at out
      exact ⟨rest,tail,after,out⟩

#print axioms padded_cases

-- Replay on the consumed prefix followed by any suffix gives the
-- same proof under the same ideal suite.
theorem padded_suffix {s : σ} {bs proof : Bytes} {P : Record.Plan}
    {src : SingleRelease.Source P} {hash : NativeFri.Suite} {xs : List Nat}
    (xof : NativeJoint.Xof hash) (law : Law read cursor) (start : cursor s bs)
    (hit : issue read (GoldWriterInput.paddedJob hash src xs) s = .ok (.ok (some proof)) t) :
    ∃ used rest, bs = used ++ rest ∧ cursor t rest ∧
      ∀ tail, GoldPaddedWriter.prove hash src.fuel src.text xs (used ++ tail) = some (proof,tail) := by
  obtain ⟨rest,_,unread,replayed⟩ := padded_cases law start hit
  obtain ⟨_,_,used,eq,repeatable⟩ := GoldPaddedWriter.sound xof replayed
  exact ⟨used,rest,eq,unread,repeatable⟩

#print axioms padded_suffix

-- Progress is a separate assumption on the primitive. Law alone
-- permits a handle that always throws. Require progress only on
-- reachable cursors and requests within the primitive size bound.
structure Reliable (read : Pull ε σ) (cursor : σ → Bytes → Prop) : Prop where
  law : Law read cursor
  total : ∀ {s bs} (n : USize), cursor s bs → 0 < n.toNat → n.toNat ≤ 65536 →
    ∃ chunk t, read n s = .ok chunk t

private theorem bind_step {α β : Type} {x : EStateM ε σ α} (f : α → EStateM ε σ β)
    {a : α} (hit : x s = .ok a t) : (x >>= f) s = f a t := by
  change EStateM.bind x f s = _
  simp only [EStateM.bind,hit]

private theorem fill_total {s : σ} {bs : Bytes} (ok : Reliable read cursor) (acc : ByteArray)
    (start : cursor s bs) (n : Nat) : ∃ out t, fill read n acc s = .ok out t := by
  rw [fill]
  split
  · exact ⟨_,_,rfl⟩
  rename_i more
  obtain ⟨lo,hi,_⟩ := request_bounds (Nat.pos_of_ne_zero more)
  obtain ⟨chunk,u,got⟩ := ok.total _ start lo hi
  obtain ⟨_,_,rest,_,after⟩ := ok.law start lo hi got
  rw [bind_step _ got]
  split
  · exact ⟨_,_,rfl⟩
  · exact fill_total ok _ after _
termination_by n
decreasing_by omega

theorem readUpTo_total (ok : Reliable read cursor) (start : cursor s bs) (n : Nat) :
    ∃ t, readUpTo read n s = .ok ⟨(bs.take n).toArray⟩ t ∧ cursor t (bs.drop n) := by
  obtain ⟨out,t,got⟩ := fill_total ok ByteArray.empty start n
  obtain ⟨rfl,tail⟩ := readUpTo_ok ok.law start got
  exact ⟨t,got,tail⟩

theorem stream_total (ok : Reliable read cursor) (start : cursor s bs) (r : Read) :
    ∃ t, stream read r s = .ok (r.run bs) t ∧ cursor t (remaining r bs) := by
  induction r generalizing s bs with
  | done => exact ⟨s,rfl,start⟩
  | ask n _ next ih =>
    obtain ⟨u,got,after⟩ := readUpTo_total ok start n
    rw [stream,bind_step _ got]
    exact ih _ after

-- Preserve the short-input error as well as both normal outcomes.
theorem issue_total {s : σ} {bs : Bytes} (ok : Reliable read cursor) (start : cursor s bs) (j : Job) :
    ∃ result t, issue read j s = .ok result t := by
  rw [issue]
  cases step : j.step with
  | done => exact ⟨_,_,rfl⟩
  | read n pos next =>
    obtain ⟨u,got,after⟩ := readUpTo_total ok start n
    dsimp only
    rw [bind_step _ got]
    split
    · exact ⟨_,_,rfl⟩
    · exact issue_total ok after _
termination_by budget j
decreasing_by exact less step _

-- The unread suffix can extend arbitrarily beyond the writer's
-- allowance. Even on refusal no short-entropy error is possible.
theorem padded_full (ok : Reliable read cursor) {tape tail : Bytes}
    (start : cursor s (tape ++ tail)) (p : GoldPaddedStream.Program) :
    let j := Job.padded tape.length p
    ∃ t rest, issue read j s = .ok (.ok (GoldWriterInput.run j tape)) t ∧
      leftover j (tape ++ tail) = some rest ∧ cursor t rest := by
  intro j
  obtain ⟨out,t,hit⟩ := issue_total ok start j
  obtain ⟨sent,short,after⟩ := issue_ok ok.law start hit
  have enough : leftover j (tape ++ tail) ≠ none := by
    intro miss
    have lt := short_input miss
    rw [List.length_append] at lt
    omega
  obtain ⟨rest,eq⟩ := Option.ne_none_iff_exists'.mp enough
  rw [eq] at after
  refine ⟨t,rest,?_,eq,after⟩
  cases out with
  | error => exact False.elim (enough (short.mp rfl))
  | ok output =>
    have same : GoldWriterInput.run j (tape ++ tail) = GoldWriterInput.run j tape := by
      simp [j,GoldWriterInput.padded]
    have eq' : output = GoldWriterInput.run j tape := sent.trans same
    rwa [← eq']

#print axioms readUpTo_total
#print axioms stream_total
#print axioms issue_total
#print axioms padded_full

-- Single-byte reads split even the length prefix. The first member is
-- empty, so a zero body must leave the next length prefix untouched.
#guard Id.run do
  let fragment : Pull Unit Bytes := fun n bs =>
    if n.toNat = 0 || n.toNat > 65536 then .error () bs
    else .ok ⟨(bs.take 1).toArray⟩ (bs.drop 1)
  let pin : MerklePrefix.Pin := ⟨List.replicate 32 0,by simp⟩
  let program := GoldVerifierInput.packets (.packet fun a => .packet fun b =>
    .stop (if a.isEmpty && b == [7,8] then some pin else none))
  let input : Bytes := [0,0,0,0,2,0,0,0,7,8]
  let .ok true [] := stream fragment program input | return false
  let .ok false [10] := stream fragment program (input ++ [9,10]) | return false
  let .ok false [] := stream fragment program (input.take 9) | return false
  let .ok false [] := stream fragment program (input.take 3) | return false
  let .ok false [9] := stream fragment program [1,0,128,0,9] | return false
  let tape : Bytes := List.range 32 |>.map Nat.toUInt8
  let job := Job.plain 0 some
  let .ok (.ok (some out)) [99] := issue fragment job (tape ++ [99]) | return false
  let .ok (.error ()) [] := issue fragment job (tape.drop 1) | return false
  let .ok (.ok none) [42] := issue fragment (.padded 31 (.nonce fun _ => .done none)) [42]
    | return false
  return out == tape

-- Zero requests and exact fills never probe ahead. Primitive errors
-- propagate. The request cap applies even to a much larger logical read.
#guard Id.run do
  let pull : Pull Nat Nat := fun n s =>
    if s = n.toNat then .ok ⟨#[42]⟩ 0 else .error n.toNat s
  let .ok empty 1 := readUpTo pull 0 1 | return false
  let .ok full 0 := readUpTo pull 1 1 | return false
  let .error 65536 0 := readUpTo pull 1000000 0 | return false
  let .error 1 0 := readUpTo pull 2 2 | return false
  return empty.isEmpty && full.data.toList == [42]

end No.BoundedRead

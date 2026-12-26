import GoldPlainReceipt
import GoldPaddedStream
import GoldPaddedReceipt

/- Common byte boundary for both proof writers. The caller interprets
   one step at a time, supplying exactly the requested bytes. The pure
   interpreter below uses a finite tape, including short reads. -/
namespace No.GoldWriterInput
open Encoding (Bytes)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldPlainReceipt (assignment nonces)

def planLimit := 2^18
def recordLimit := 2^20

def parse (plan values : ByteArray) : Except String (String × List Nat) :=
  if plan.size > planLimit then .error "plan exceeds 256 KiB"
  else if values.size > recordLimit then .error "assignment exceeds 1 MiB"
  else
    match String.fromUTF8? plan, String.fromUTF8? values with
    | none, _ => .error "invalid UTF-8 plan"
    | _, none => .error "invalid UTF-8 assignment"
    | some text, some record =>
      match assignment record with
      | none => .error "expected one full assignment record"
      | some xs => .ok (text,xs)

theorem parse_iff {plan values : ByteArray} {text : String} {xs : List Nat} :
    parse plan values = .ok (text,xs) ↔
      plan.size ≤ planLimit ∧ values.size ≤ recordLimit ∧
      String.fromUTF8? plan = some text ∧
      ∃ record, String.fromUTF8? values = some record ∧ assignment record = some xs := by
  unfold parse
  split
  · simp [show ¬plan.size ≤ planLimit by omega]
  split
  · simp [show ¬values.size ≤ recordLimit by omega]
  have hp : plan.size ≤ planLimit := by omega
  have hv : values.size ≤ recordLimit := by omega
  cases String.fromUTF8? plan <;> cases String.fromUTF8? values <;> simp [hp,hv]
  rename_i src record
  cases assignment record <;> simp

inductive Job where
  | done (output : Option Bytes)
  | plain (cap : Nat) (finish : Bytes → Option Bytes)
  | padded (limit : Nat) (program : GoldPaddedStream.Program)

inductive Step where
  | done (output : Option Bytes)
  | read (n : Nat) (positive : 0 < n) (next : Bytes → Job)

def Job.step : Job → Step
  | .done out => .done out
  | .plain cap finish =>
    .read (32*(cap+1)) (by omega) fun chunk => .done (finish chunk)
  | .padded limit program =>
    match program.step with
    | .done out => .done out
    | .read n size next =>
      if n ≤ limit then .read n size.1 fun chunk => .padded (limit-n) (next chunk)
      else .done none

def run (job : Job) (tape : Bytes) : Option Bytes :=
  match job.step with
  | .done out => out
  | .read n _ next =>
    if n ≤ tape.length then run (next (tape.take n)) (tape.drop n) else none
termination_by tape.length
decreasing_by rw [List.length_drop]; omega

theorem padded (limit : Nat) (p : GoldPaddedStream.Program) (tape : Bytes) :
    run (.padded limit p) tape =
      (GoldPaddedStream.replay p (tape.take limit)).map Prod.fst := by
  rw [run,Job.step,GoldPaddedStream.replay]
  cases p.step with
  | done out => cases out <;> rfl
  | read n hn next =>
    by_cases fits : n ≤ limit
    · simp only [fits,↓reduceIte,List.length_take,Nat.le_min,true_and]
      split
      · rw [padded,List.take_take,Nat.min_eq_left fits,List.drop_take]
      · rfl
    · simp [fits,List.length_take,Nat.le_min]
termination_by tape.length
decreasing_by rw [List.length_drop]; omega

def plainJob {P : Record.Plan} (hash : Suite) (fuel : Nat) (src : GoldPlain.Source P)
    (xs : List Nat) : Job :=
  .plain (GoldTrial.cap P) fun tape => do
    let ns ← nonces (GoldTrial.cap P + 1) tape
    GoldPlainWriter.file hash fuel src xs ns

def paddedJob {P : Record.Plan} (hash : Suite) (src : SingleRelease.Source P)
    (xs : List Nat) : Job :=
  .padded (GoldPaddedStream.limit P) (GoldPaddedStream.program hash src xs)

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (plan values : ByteArray) :
    Except String Job :=
  match parse plan values with
  | .error msg => .error msg
  | .ok (text,xs) =>
    match mode with
    | .plain =>
      match GoldPlainPrior.source text with
      | none => .error "unsupported plain Goldilocks plan"
      | some ⟨_,src⟩ => .ok (plainJob hash fuel src xs)
    | .padded =>
      match GoldPaddedWriter.source fuel text with
      | none => .error "unsupported padded Goldilocks plan"
      | some ⟨_,src⟩ => .ok (paddedJob hash src xs)

theorem plain_eq {P : Record.Plan} (hash : Suite) (fuel : Nat) (src : GoldPlain.Source P)
    {xs : List Nat} {record : String} (read : assignment record = some xs) (tape : Bytes) :
    run (plainJob hash fuel src xs) tape =
      GoldPlainReceipt.receipt hash fuel src.text record
        (tape.take (32*(GoldTrial.cap P+1))) := by
  rw [plainJob,run,Job.step]
  simp only [GoldPlainReceipt.receipt,GoldPlainReceipt.parse,GoldPlainPrior.source_ok src,
    read,Option.bind_eq_bind,Option.bind_some]
  split
  · rw [run,Job.step]
    cases nonces (GoldTrial.cap P + 1) (tape.take (32*(GoldTrial.cap P+1))) <;> rfl
  · have miss : nonces (GoldTrial.cap P+1) (tape.take (32*(GoldTrial.cap P+1))) = none := by
      rw [← Option.not_isSome_iff_eq_none,GoldPlainReceipt.nonce_size,List.length_take]
      omega
    rw [miss]
    rfl

theorem padded_eq {P : Record.Plan} (hash : Suite) (src : SingleRelease.Source P)
    (xs : List Nat) (tape : Bytes) :
    run (paddedJob hash src xs) tape =
      (GoldPaddedWriter.prove hash src.fuel src.text xs
        (tape.take (GoldPaddedStream.limit P))).map Prod.fst := by
  rw [paddedJob,padded,GoldPaddedStream.exact]

-- Match the original complete nonce tape on plain calls and the
-- finite-stream release experiment on padded calls, including refusals.
theorem plain_raw {P : Record.Plan} (hash : Suite) (fuel : Nat) (src : GoldPlain.Source P)
    {plan values : ByteArray} {xs : List Nat} (parsed : parse plan values = .ok (src.text,xs))
    (tape : Bytes) (short : tape.length ≤ 32*(GoldTrial.cap P+1)) :
    let job := plainJob hash fuel src xs
    prepare hash fuel .plain plan values = .ok job ∧
    run job tape = GoldPlainReceipt.raw hash fuel plan values tape := by
  intro job
  obtain ⟨hp,hv,text,record,input,read⟩ := parse_iff.mp parsed
  constructor
  · rw [prepare,parsed]
    simp only [GoldPlainPrior.source_ok src]
    rfl
  · unfold job
    have room : plan.size ≤ 2^18 ∧ values.size ≤ 2^20 := ⟨hp,hv⟩
    rw [plain_eq hash fuel src read,List.take_of_length_le short]
    simp [GoldPlainReceipt.raw,guard,room,text,input]

theorem padded_stream {P : Record.Plan} (hash : Suite) (src : SingleRelease.Source P)
    {plan values : ByteArray} {xs : List Nat} (parsed : parse plan values = .ok (src.text,xs))
    (tape : Bytes) (short : tape.length ≤ GoldPaddedStream.limit P) :
    let job := paddedJob hash src xs
    prepare hash src.fuel .padded plan values = .ok job ∧
    run job tape =
      (GoldPaddedStream.replay (GoldPaddedStream.program hash src xs) tape).map Prod.fst := by
  intro job
  constructor
  · rw [prepare,parsed]
    simp only [GoldPaddedWriter.source_ok src]
    rfl
  · rw [padded_eq,GoldPaddedStream.exact,List.take_of_length_le short]

-- This is the pure side of the CLI boundary. The same preparation and
-- transitions are used when requests are answered from an OS handle.
theorem verified {hash : Suite} {fuel : Nat} {mode : Mode} {plan values : ByteArray}
    {job : Job} {tape proof : Bytes} (law : NativeJoint.Xof hash)
    (ready : prepare hash fuel mode plan values = .ok job)
    (issued : run job tape = some proof) :
    plan.size ≤ planLimit ∧ values.size ≤ recordLimit ∧
    ∃ text record P xs, String.fromUTF8? plan = some text ∧
      String.fromUTF8? values = some record ∧ TextRecord.decodePlan text = some P ∧
      assignment record = some xs ∧ Record.check P xs = true ∧
      GoldCRTReader.verify hash fuel mode text proof = true := by
  unfold prepare at ready
  cases read : parse plan values with
  | error => rw [read] at ready; contradiction
  | ok input =>
    obtain ⟨text,xs⟩ := input
    rw [read] at ready
    obtain ⟨hp,hv,source,record,valuesRead,decoded⟩ := parse_iff.mp read
    refine ⟨hp,hv,text,record,?_⟩
    cases mode with
    | plain =>
      cases h : GoldPlainPrior.source text with
      | none => simp [h] at ready
      | some src =>
        obtain ⟨P,src⟩ := src
        simp only [h,Except.ok.injEq] at ready
        subst job
        rw [plain_eq _ _ _ decoded,GoldPlainPrior.source_text h] at issued
        obtain ⟨pass,Q,ys,parsed,assignmentRead,valid,_⟩ := GoldPlainReceipt.verified law issued
        exact ⟨Q,ys,source,valuesRead,parsed,assignmentRead,valid,pass⟩
    | padded =>
      cases h : GoldPaddedWriter.source fuel text with
      | none => simp [h] at ready
      | some src =>
        obtain ⟨P,src⟩ := src
        simp only [h,Except.ok.injEq] at ready
        subst job
        obtain ⟨name,rounds⟩ := GoldPaddedWriter.source_text h
        rw [padded_eq,name,rounds] at issued
        obtain ⟨⟨b,rest⟩,hit,e⟩ := Option.map_eq_some_iff.mp issued
        change b = proof at e
        subst b
        obtain ⟨⟨Q,parsed,valid⟩,pass,_⟩ := GoldPaddedWriter.sound law hit
        exact ⟨Q,xs,source,valuesRead,parsed,decoded,valid,pass⟩

#print axioms parse_iff
#print axioms padded
#print axioms plain_eq
#print axioms padded_eq
#print axioms plain_raw
#print axioms padded_stream
#print axioms verified
end No.GoldWriterInput

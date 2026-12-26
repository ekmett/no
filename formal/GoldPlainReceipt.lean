import RevisionText
import GoldPlainWriter

/- Plain proof production from the exact public plan and one source
   assignment. Nonces are a tape of ordinary 32-byte blocks in member
   order. All inputs are checked before any bytes are released. -/
namespace No.GoldPlainReceipt
open Encoding
open GoldPlain (Data Source)
open MerklePrefix (Pin)
open NativeFri (Suite)
open TapeRevision.RecordText (fullFields Fields)

def assignment (values : String) : Option (List Nat) := do
  guard (values.utf8ByteSize ≤ 2^20)
  (← fullFields values).mapM TextRecord.number

theorem assignment_iff {values : String} {xs : List Nat} :
    assignment values = some xs ↔ values.utf8ByteSize ≤ 2^20 ∧
      ∃ line forms, '\n' ∉ line ∧ (values.data = line ∨ values.data = line ++ ['\n']) ∧
        Fields line ("$values"::forms) ∧ forms.mapM TextRecord.number = some xs := by
  simp only [assignment,Option.bind_eq_bind,Option.bind_eq_some_iff,
    TapeRevision.RecordText.full_iff]
  constructor
  · rintro ⟨_,size,forms,⟨line,noLF,spelling,fields⟩,decoded⟩
    exact ⟨by simpa [guard] using size,line,forms,noLF,spelling,fields,decoded⟩
  · rintro ⟨size,line,forms,noLF,spelling,fields,decoded⟩
    exact ⟨(),by simp [guard,size],forms,⟨line,noLF,spelling,fields⟩,decoded⟩

private def block : BatchBytes.Reader Pin := fun tape => do
  let (b,tail) ← BatchBytes.block tape
  return (NativeMerkle.pin b,tail)

private theorem block_iff {b : Pin} {tape tail : Bytes} :
    block tape = some (b,tail) ↔ tape = b.val ++ tail := by
  constructor
  · intro hit
    obtain ⟨⟨k,rest⟩,read,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    obtain ⟨fit,rfl⟩ := BatchBytes.block_iff.mp read
    simp [NativeMerkle.pin,fit]
  · rintro rfl
    obtain ⟨v,fit⟩ := b
    exact Option.bind_eq_some_iff.mpr
      ⟨(v,tail),BatchBytes.block_iff.mpr ⟨fit,rfl⟩,by simp [NativeMerkle.pin,fit]⟩

def concat (ns : List Pin) : Bytes := ns.flatMap Subtype.val
def nonces (n : Nat) (tape : Bytes) := BatchBytes.exactRead (BatchBytes.many block n) tape

theorem length (ns : List Pin) : (concat ns).length = 32*ns.length := by
  induction ns with
  | nil => rfl
  | cons a as ih =>
    rw [concat,List.flatMap_cons,List.length_append,a.property,List.length_cons,Nat.mul_succ]
    rw [concat] at ih
    omega

private theorem many_iff {ns : List Pin} {n : Nat} {tape tail : Bytes} :
    BatchBytes.many block n tape = some (ns,tail) ↔
      ns.length = n ∧ tape = concat ns ++ tail := by
  induction n generalizing ns tape with
  | zero =>
    cases ns <;> simp [BatchBytes.many,concat]
  | succ n ih =>
    constructor
    · intro read
      obtain ⟨⟨v,t⟩,head,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨⟨_,_⟩,next,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      obtain ⟨len,rfl⟩ := ih.mp next
      simp [block_iff.mp head,len,concat]
    · rintro ⟨size,rfl⟩
      cases ns with
      | nil => contradiction
      | cons h hs =>
        rw [concat,List.flatMap_cons,List.append_assoc]
        refine Option.bind_eq_some_iff.mpr ⟨(h,concat hs ++ tail),block_iff.mpr rfl,?_⟩
        exact Option.bind_eq_some_iff.mpr ⟨(hs,tail),ih.mpr ⟨Nat.succ.inj size,rfl⟩,rfl⟩

theorem nonces_iff {ns : List Pin} {n : Nat} {tape : Bytes} :
    nonces n tape = some ns ↔ ns.length = n ∧ tape = concat ns := by
  rw [nonces,BatchBytes.exact_iff,many_iff,List.append_nil]

theorem nonce_size {n : Nat} {tape : Bytes} :
    (nonces n tape).isSome = true ↔ tape.length = 32*n := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨ns,hit⟩
    obtain ⟨size,rfl⟩ := nonces_iff.mp hit
    rw [length,size]
  · intro size
    induction n generalizing tape with
    | zero =>
      rw [Nat.mul_zero] at size
      exact ⟨[],nonces_iff.mpr ⟨rfl,List.length_eq_zero_iff.mp size⟩⟩
    | succ n ih =>
      rw [Nat.mul_succ] at size
      have first : (tape.take 32).length = 32 := by rw [List.length_take]; omega
      obtain ⟨tail,tailRead⟩ := ih (tape:=tape.drop 32) (by rw [List.length_drop]; omega)
      obtain ⟨count,rest⟩ := nonces_iff.mp tailRead
      refine ⟨⟨_,first⟩::tail,nonces_iff.mpr ⟨congrArg Nat.succ count,?_⟩⟩
      exact (List.take_append_drop 32 tape).symm.trans (congrArg (tape.take 32 ++ ·) rest)

#guard assignment "$values 01\t2\r\n" == some [1,2]
#guard assignment "$values 1\n$values 2" == none
#guard assignment "$boundary 1" == none
#guard (nonces 1 (List.replicate 32 0)).isSome
#guard (nonces 1 (List.replicate 31 0)).isNone
#guard (nonces 1 (List.replicate 33 0)).isNone

structure Input where
  plan : Record.Plan
  src : Source plan
  xs : List Nat
  ns : List Pin

def parse (plan values : String) (tape : Bytes) : Option Input := do
  let ⟨p,src⟩ ← GoldPlainPrior.source plan
  let xs ← assignment values
  let ns ← nonces (GoldTrial.cap p + 1) tape
  return ⟨p,src,xs,ns⟩

variable {plan values : String} {tape bytes : Bytes} {i : Input}

theorem parse_iff :
    parse plan values tape = some i ↔
      i.src.text = plan ∧ assignment values = some i.xs ∧
      i.ns.length = GoldTrial.cap i.plan + 1 ∧ tape = concat i.ns := by
  constructor
  · intro read
    obtain ⟨⟨p,src⟩,ok,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,xs,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,ns,done⟩ := Option.bind_eq_some_iff.mp read
    cases done
    exact ⟨GoldPlainPrior.source_text ok,xs,nonces_iff.mp ns⟩
  · rintro ⟨rfl,xs,ns⟩
    refine Option.bind_eq_some_iff.mpr ⟨⟨i.plan,i.src⟩,GoldPlainPrior.source_ok i.src,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,xs,Option.bind_eq_some_iff.mpr ⟨_,nonces_iff.mpr ns,rfl⟩⟩

-- The number of consumed bytes is fixed before any oracle response.
theorem parsed {P : Record.Plan} (src : Source P) :
    (parse src.text values tape).isSome = true ↔
      (assignment values).isSome = true ∧ tape.length = 32 * (GoldTrial.cap P + 1) := by
  rw [← nonce_size]
  simp only [parse,GoldPlainPrior.source_ok src,Option.bind_eq_bind,Option.bind_some]
  cases assignment values <;> cases nonces (GoldTrial.cap P+1) tape <;> simp

def receipt (hash : Suite) (fuel : Nat) (plan values : String) (tape : Bytes) : Option Bytes := do
  let request ← parse plan values tape
  GoldPlainWriter.file hash fuel request.src request.xs request.ns

def raw (hash : Suite) (fuel : Nat) (plan values : ByteArray) (tape : Bytes) : Option Bytes := do
  guard (plan.size ≤ 2^18 ∧ values.size ≤ 2^20)
  let text ← String.fromUTF8? plan
  let record ← String.fromUTF8? values
  receipt hash fuel text record tape

variable {hash : Suite} {fuel : Nat} {planBytes valueBytes : ByteArray}

theorem raw_iff :
    raw hash fuel planBytes valueBytes tape = some bytes ↔
      planBytes.size ≤ 2^18 ∧ valueBytes.size ≤ 2^20 ∧
      ∃ text record, String.fromUTF8? planBytes = some text ∧
        String.fromUTF8? valueBytes = some record ∧ receipt hash fuel text record tape = some bytes := by
  simp only [raw,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,size,text,read,record,parsedFile,output⟩
    obtain ⟨p,v⟩ : planBytes.size ≤ 2^18 ∧ valueBytes.size ≤ 2^20 := by simpa [guard] using size
    exact ⟨p,v,text,record,read,parsedFile,output⟩
  · rintro ⟨p,v,text,record,read,parsedFile,output⟩
    exact ⟨(),by simp [guard,p,v],text,read,record,parsedFile,output⟩

-- The condition refers to the source assignment, the statement,
-- the fixed nonce order and actual sampler responses.
structure Ready (hash : Suite) (fuel : Nat) (i : Input) (d : Data i.plan)
    (draws : List GoldPlain.Draw) : Prop where
  expanded : Compare.expand i.plan i.xs = some d.x.record.inputs
  packed : d.bytes = GoldOpening.pack i.plan d.x.record.words []
  order : draws.map GoldPlain.Draw.nonce = i.ns
  distinct : GoldPlain.Distinct i.plan draws
  good : ∀ a ∈ draws, GoldPlain.Success hash fuel i.src d a

theorem Ready.valid {d : Data i.plan} {draws : List GoldPlain.Draw}
    (ok : Ready hash fuel i d draws) : Record.check i.plan i.xs = true :=
  (Compare.expand_iff.mp ok.expanded).choose_spec.2.2.1

theorem Ready.order_eq {d : Data i.plan} {draws : List GoldPlain.Draw}
    (ok : Ready hash fuel i d draws) (read : parse plan values tape = some i) :
    draws.length = GoldTrial.cap i.plan + 1 ∧ tape = concat (draws.map GoldPlain.Draw.nonce) := by
  have h := (parse_iff.mp read).2.2
  simpa [← ok.order] using h

def Available (hash : Suite) (fuel : Nat) (plan values : String) (tape : Bytes) :=
  ∃ i, parse plan values tape = some i ∧ ∃ d draws, Ready hash fuel i d draws

theorem complete (law : NativeJoint.Xof hash) (read : parse plan values tape = some i)
    {d : Data i.plan} {draws : List GoldPlain.Draw} (ok : Ready hash fuel i d draws) :
    ∃ b, receipt hash fuel plan values tape = some b ∧
      GoldPlainWriter.Receipt hash fuel i.src d draws b := by
  obtain ⟨b,emit,issued⟩ := GoldPlainWriter.file_of hash fuel i.src i.xs law
    ok.expanded ok.packed draws (ok.order_eq read).1 ok.distinct ok.good
  rw [ok.order] at emit
  exact ⟨b,Option.bind_eq_some_iff.mpr ⟨i,read,emit⟩,issued⟩

theorem sound (law : NativeJoint.Xof hash)
    (hit : receipt hash fuel plan values tape = some bytes) :
    ∃ i, parse plan values tape = some i ∧
      ∃ d draws, Ready hash fuel i d draws ∧ GoldPlainWriter.Receipt hash fuel i.src d draws bytes := by
  obtain ⟨request,read,output⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,d,ds,expanded,packed,order,_,distinct,good,issued⟩ :=
    GoldPlainWriter.file_sound hash fuel request.src request.xs request.ns bytes law output
  exact ⟨request,read,d,ds,⟨expanded,packed,order,distinct,good⟩,issued⟩

theorem decline (law : NativeJoint.Xof hash) :
    receipt hash fuel plan values tape = none ↔ ¬Available hash fuel plan values tape := by
  constructor
  · rintro refused ⟨request,read,d,draws,ok⟩
    obtain ⟨b,hit,_⟩ := complete law read ok
    rw [refused] at hit
    contradiction
  · intro unavailable
    cases out : receipt hash fuel plan values tape with
    | none => rfl
    | some b =>
      obtain ⟨request,read,d,ds,ok,_⟩ := sound law out
      exact False.elim (unavailable ⟨request,read,d,ds,ok⟩)

theorem verified (law : NativeJoint.Xof hash)
    (hit : receipt hash fuel plan values tape = some bytes) :
    GoldCRTReader.verify hash fuel .plain plan bytes = true ∧
    ∃ P xs, TextRecord.decodePlan plan = some P ∧ assignment values = some xs ∧
      Record.check P xs = true ∧ tape.length = 32*(GoldTrial.cap P+1) ∧
      bytes.length ≤ (GoldTrial.cap P+1)*(4+GoldCRTReader.limit) := by
  obtain ⟨request,read,d,ds,ok,_,_,_,_,accepted,_,bound⟩ := sound law hit
  obtain ⟨rfl,parsedValues,size,rfl⟩ := parse_iff.mp read
  exact ⟨accepted,request.plan,request.xs,request.src.parsed,parsedValues,ok.valid,
    by rw [length,size],bound⟩

theorem raw_verified (law : NativeJoint.Xof hash)
    (hit : raw hash fuel planBytes valueBytes tape = some bytes) :
    ∃ text record, String.fromUTF8? planBytes = some text ∧
      String.fromUTF8? valueBytes = some record ∧
      GoldCRTReader.verify hash fuel .plain text bytes = true ∧
      ∃ P xs, TextRecord.decodePlan text = some P ∧ assignment record = some xs ∧
        Record.check P xs = true ∧ tape.length = 32*(GoldTrial.cap P+1) ∧
        bytes.length ≤ (GoldTrial.cap P+1)*(4+GoldCRTReader.limit) := by
  obtain ⟨_,_,text,record,plan,values,issued⟩ := raw_iff.mp hit
  exact ⟨text,record,plan,values,verified law issued⟩

-- A refusal may be caused by the byte limits, decoding, an invalid
-- assignment, missing or extra nonce bytes, or unsuccessful draws.
theorem raw_decline (law : NativeJoint.Xof hash) :
    raw hash fuel planBytes valueBytes tape = none ↔
      ¬(planBytes.size ≤ 2^18 ∧ valueBytes.size ≤ 2^20 ∧
        ∃ text record, String.fromUTF8? planBytes = some text ∧
          String.fromUTF8? valueBytes = some record ∧ Available hash fuel text record tape) := by
  constructor
  · rintro noneOut ⟨planSize,valueSize,text,record,p,v,request,read,d,ds,ready⟩
    obtain ⟨b,hit,_⟩ := complete law read ready
    have success := raw_iff.mpr ⟨planSize,valueSize,text,record,p,v,hit⟩
    rw [noneOut] at success
    contradiction
  · intro failed
    cases hit : raw hash fuel planBytes valueBytes tape with
    | none => rfl
    | some b =>
      obtain ⟨planSize,valueSize,text,record,p,v,output⟩ := raw_iff.mp hit
      obtain ⟨request,read,d,ds,ok,_⟩ := sound law output
      exact False.elim (failed ⟨planSize,valueSize,text,record,p,v,request,read,d,ds,ok⟩)

#print axioms assignment_iff
#print axioms nonces_iff
#print axioms nonce_size
#print axioms parse_iff
#print axioms raw_iff
#print axioms complete
#print axioms sound
#print axioms decline
#print axioms raw_verified
#print axioms raw_decline
end No.GoldPlainReceipt

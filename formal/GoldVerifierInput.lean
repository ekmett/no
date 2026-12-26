import Utf8
import GoldClaimQuery
import GoldWriterInput

/- One input program for a complete file or a stream of CRT members.
   The interpreter supplies up to the requested number of bytes,
   returning fewer only at EOF. No length prefix determines a request
   until the existing packet reader has checked it. -/
namespace No.GoldVerifierInput
open Encoding (Bytes)
open GoldClaim (Query)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (planLimit)
open GoldCRTReader (limit Reader extent scan)

inductive Read where
  | done (result : Bool)
  | ask (n : Nat) (bound : n ≤ limit + 1) (next : ByteArray → Read)

def Read.run : Read → Bytes → Bool
  | .done result, _ => result
  | .ask n _ next, bytes =>
    (next ⟨(bytes.take n).toArray⟩).run (bytes.drop n)

private theorem fits {head : Bytes} {n : Nat} (checked : extent head = some n) :
    n ≤ limit + 1 := by
  simp only [extent] at checked
  split at checked
  · cases checked
    omega
  · contradiction

def packets : Reader → Read
  | .stop none => .done false
  | .stop (some _) => .ask 1 (by omega) fun tail => .done (tail.size == 0)
  | .packet next => .ask 4 (by decide) fun head =>
    match checked : extent head.data.toList with
    | none => .done false
    | some n => .ask n (fits checked) fun body =>
      if body.size = n then packets (next body.data.toList) else .done false

theorem packets_eq (reader : Reader) (b : Bytes) :
    (packets reader).run b = (reader.run b).isSome := by
  induction reader generalizing b with
  | stop root =>
    cases root <;> cases b <;> rfl
  | packet next ih =>
    rw [packets,Read.run,Reader.run,GoldCRTReader.split]
    simp only [List.toList_toArray]
    split
    · rename_i h
      rw [h]
      rfl
    · rename_i n h
      rw [Read.run,h]
      simp only [ByteArray.size,List.size_toArray,List.length_take,
        Option.bind_eq_bind,Option.bind_some,guard,pure]
      split
      · exact ih _ _
      · rfl

def reader (hash : Suite) (fuel : Nat) (mode : Mode) (text : String) : Read :=
  match GoldCRTReader.prepare mode text with
  | none => .done false
  | some (p,c) =>
    if c = 0 then
      .ask (limit+1) (Nat.le_refl _) fun raw =>
        .done (decide (raw.size ≤ limit) &&
          GoldVerifier.verify hash fuel mode text raw.data.toList)
    else packets (scan hash fuel p text (c+1) none [])

variable {hash : Suite} {fuel : Nat} {mode : Mode} {text : String} {b : Bytes}

private theorem single (pass : GoldVerifier.verify hash fuel mode text b = true) :
    b.length ≤ limit := by
  obtain ⟨_,_,_,_,read,_⟩ := GoldVerifier.verify_iff.mp pass
  obtain ⟨_,_,_,_,_,_,_,parsed,_⟩ := GoldProtocol.linked read
  exact (GoldProtocol.canonical parsed).2.1

theorem reader_eq (hash : Suite) (fuel : Nat) (mode : Mode) (text : String) (b : Bytes) :
    (reader hash fuel mode text).run b = GoldCRTReader.verify hash fuel mode text b := by
  unfold reader GoldCRTReader.verify
  cases GoldCRTReader.prepare mode text with
  | none => rfl
  | some result =>
    obtain ⟨p,c⟩ := result
    dsimp only
    split
    · rw [Read.run]
      by_cases short : b.length ≤ limit
      · rw [List.take_of_length_le (Nat.le_succ_of_le short)]
        simp [ByteArray.size,short,Read.run]
      · have no : GoldVerifier.verify hash fuel mode text b = false :=
          Bool.eq_false_iff.mpr fun hit => short (single hit)
        simp [Read.run,ByteArray.size,Nat.min_eq_left (Nat.lt_of_not_le short),no,Nat.not_succ_le_self]
    · exact packets_eq ..

-- The width stays a separate argument on the signed path. The CLI
-- replaces the path with its bounded contents before preparing a read.
inductive Relation (α : Type) where
  | natural (source : α)
  | signed (width : String) (source : α)

def source : Query → String
  | .natural src | .signed _ src => src

def encode : Query → Relation ByteArray
  | .natural src => .natural src.toUTF8
  | .signed width src => .signed width src.toUTF8

def Bounded (data : ByteArray) (text : String) :=
  data.size ≤ planLimit ∧ String.fromUTF8? data = some text

def Decoded : Option (Relation ByteArray) → Option Query → Prop
  | none, none => True
  | some (.natural data), some (.natural src) => Bounded data src
  | some (.signed w data), some (.signed v src) => w = v ∧ Bounded data src
  | _, _ => False

def decode (data : ByteArray) : Option String :=
  if data.size ≤ planLimit then String.fromUTF8? data else none

def query : Option (Relation ByteArray) → Option (Option Query)
  | none => some none
  | some (.natural src) => (decode src).map fun text => some (.natural text)
  | some (.signed w src) => (decode src).map fun text => some (.signed w text)

def sourceCheck (plan : String) : Option Query → Bool
  | none => true
  | some (.natural src) => GoldRelation.check src plan
  | some (.signed w src) => GoldSigned.check w src plan

def verdict (hash : Suite) (fuel : Nat) (mode : Mode) (text : String)
    (q : Option Query) (b : Bytes) :=
  match q with
  | none => GoldCRTReader.verify hash fuel mode text b
  | some rel => GoldClaim.verify rel hash fuel mode text b

def prepare (hash : Suite) (fuel : Nat) (mode : Mode)
    (plan : ByteArray) (rel : Option (Relation ByteArray)) : Except String Read :=
  match decode plan, query rel with
  | none, _ => .error "invalid or oversized UTF-8 plan"
  | _, none => .error "invalid or oversized UTF-8 source"
  | some t, some q =>
    if sourceCheck t q then .ok (reader hash fuel mode t)
    else .error "expected an unmarked source matching the plan (use --public CASE for marked queries)"

def verify (hash : Suite) (fuel : Nat) (mode : Mode)
    (plan : ByteArray) (rel : Option (Relation ByteArray)) (proof : ByteArray) : Bool :=
  match prepare hash fuel mode plan rel with
  | .error _ => false
  | .ok program => program.run proof.data.toList

variable {plan proof : ByteArray} {rel : Option (Relation ByteArray)} {q : Option Query}

theorem decode_iff : decode plan = some text ↔ Bounded plan text := by
  unfold decode Bounded
  split <;> simp [*]

theorem query_iff : query rel = some q ↔ Decoded rel q := by
  rcases rel with _|⟨_|_⟩ <;> rcases q with _|⟨_|_⟩ <;>
    simp [query,Decoded,Option.map_eq_some_iff,decode_iff]
  exact and_comm

-- A marked source requests a displayed-argument file. A bare
-- linked invocation is refused before any proof bytes are read.
theorem marked {claim : Query} (input : Decoded rel (some claim))
    (shown : GoldClaim.Marked claim) :
    (prepare hash fuel mode plan rel).toOption = none := by
  have stop (t) : sourceCheck t (some claim) = false := by
    cases claim with
    | natural source =>
      exact Bool.eq_false_iff.mpr fun yes => (GoldRelation.check_iff.mp yes).2 shown
    | signed width source =>
      exact Bool.eq_false_iff.mpr fun yes => (GoldSigned.check_iff.mp yes).2 shown
  rw [prepare,query_iff.mpr input]
  cases decode plan <;> simp [stop] <;> rfl

theorem marked_rejected {claim : Query} (input : Decoded rel (some claim))
    (shown : GoldClaim.Marked claim) :
    verify hash fuel mode plan rel proof = false := by
  have refused := marked (hash:=hash) (fuel:=fuel) (mode:=mode) (plan:=plan) input shown
  unfold verify
  cases test : prepare hash fuel mode plan rel with
  | error => rfl
  | ok => rw [test] at refused; contradiction

theorem verify_eq (a : Bounded plan text) (e : Decoded rel q) :
    verify hash fuel mode plan rel proof = verdict hash fuel mode text q proof.data.toList := by
  have eq : verdict hash fuel mode text q proof.data.toList =
      (sourceCheck text q && GoldCRTReader.verify hash fuel mode text proof.data.toList) := by
    rcases q with _|⟨_|_⟩ <;> rfl
  rw [eq,verify,prepare,decode_iff.mpr a,query_iff.mpr e]
  cases h : sourceCheck text q <;> simp [h,reader_eq]

-- The converse covers malformed, oversized or truncated inputs as
-- well as corrupt proofs. No sampling premise is needed for replay.
theorem verify_iff :
    verify hash fuel mode plan rel proof = true ↔
      ∃ text q, Bounded plan text ∧ Decoded rel q ∧
        verdict hash fuel mode text q proof.data.toList = true := by
  constructor
  · intro pass
    cases a : decode plan with
    | none => simp [verify,prepare,a] at pass
    | some t =>
      cases b : query rel with
      | none => simp [verify,prepare,a,b] at pass
      | some q =>
        have bounded := decode_iff.mp a
        have name := query_iff.mp b
        exact ⟨t,q,bounded,name,(verify_eq bounded name).symm.trans pass⟩
  · rintro ⟨t,q,bounded,name,yes⟩
    rw [verify_eq bounded name,yes]

theorem linked_iff {input : Relation ByteArray} :
    verify hash fuel mode plan (some input) proof = true ↔
      ∃ text q, Bounded plan text ∧ Decoded (some input) (some q) ∧
        GoldClaim.verify q hash fuel mode text proof.data.toList = true := by
  rw [verify_iff]
  constructor
  · rintro ⟨t,_|q,p,h,pass⟩
    · cases input <;> contradiction
    · exact ⟨t,q,p,h,pass⟩
  · rintro ⟨t,q,p,h,pass⟩
    exact ⟨t,some q,p,h,pass⟩

private theorem accepted (pass : GoldCRTReader.verify hash fuel mode text b = true) :
    ∃ P, TextRecord.decodePlan text = some P ∧
      (GoldTrial.cap P = 0 ∧ b.length ≤ limit ∨
       mode = .plain ∧ 0 < GoldTrial.cap P ∧ b.length ≤ (GoldTrial.cap P + 1)*(4+limit) ∧
         GoldTrial.cap P + 1 ≤ 5) := by
  have ok := pass
  unfold GoldCRTReader.verify at ok
  split at ok
  · contradiction
  rename_i P c check
  obtain ⟨parsed,rfl,allowed⟩ := GoldCRTReader.prepared check
  refine ⟨P,parsed,?_⟩
  split at ok
  · exact .inl ⟨by assumption,single ok⟩
  · rename_i more
    obtain rfl := allowed.resolve_right more
    have pos := Nat.pos_of_ne_zero more
    rw [GoldCRTReader.positive parsed pos] at pass
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp pass
    exact .inr ⟨rfl,pos,GoldCRTReader.bounded parsed hit⟩

theorem verified (pass : verify hash fuel mode plan rel proof = true) :
    ∃ text q P, Bounded plan text ∧ Decoded rel q ∧ TextRecord.decodePlan text = some P ∧
      (∀ claim, q = some claim → GoldClaim.Agrees claim text P) ∧
      GoldCRTReader.verify hash fuel mode text proof.data.toList = true ∧
      (GoldTrial.cap P = 0 ∧ proof.size ≤ limit ∨
       mode = .plain ∧ 0 < GoldTrial.cap P ∧ proof.size ≤ (GoldTrial.cap P+1)*(4+limit) ∧
         GoldTrial.cap P+1 ≤ 5) := by
  obtain ⟨text,q,hp,hq,yes⟩ := verify_iff.mp pass
  have reader : GoldCRTReader.verify hash fuel mode text proof.data.toList = true := by
    rcases q with _|⟨_|_⟩
    · exact yes
    · exact (GoldRelation.verify_iff.mp yes).2
    · exact (GoldSigned.verify_iff.mp yes).2
  obtain ⟨P,parsed,size⟩ := accepted reader
  refine ⟨text,q,P,hp,hq,parsed,?_,reader,by simpa [ByteArray.size] using size⟩
  rintro claim rfl
  exact ((GoldClaim.verify_iff parsed).mp yes).1

theorem plain_plan (short : text.toUTF8.size ≤ planLimit) (b : Bytes) :
    verify hash fuel mode text.toUTF8 none ⟨b.toArray⟩ =
      GoldCRTReader.verify hash fuel mode text b := by
  rw [verify_eq ⟨short,Utf8.roundtrip text⟩ (show Decoded none none from trivial)]
  rfl

theorem encoded (q : Query) (fit : (source q).toUTF8.size ≤ planLimit) :
    Decoded (some (encode q)) (some q) := by
  cases q
  · exact ⟨fit,Utf8.roundtrip _⟩
  · exact ⟨rfl,fit,Utf8.roundtrip _⟩

theorem linked (short : text.toUTF8.size ≤ planLimit) (q : Query)
    (fit : (source q).toUTF8.size ≤ planLimit) (b : Bytes) :
    verify hash fuel mode text.toUTF8 (some (encode q)) ⟨b.toArray⟩ =
      GoldClaim.verify q hash fuel mode text b := by
  rw [verify_eq ⟨short,Utf8.roundtrip text⟩ (encoded q fit)]
  rfl

#print axioms packets_eq
#print axioms reader_eq
#print axioms marked
#print axioms marked_rejected
#print axioms verify_eq
#print axioms verify_iff
#print axioms linked_iff
#print axioms verified
#print axioms plain_plan
#print axioms linked
end No.GoldVerifierInput

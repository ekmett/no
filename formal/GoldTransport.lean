import GoldProducer
import GoldVerifierInput

/- Serialized certificates and checked assignments. The relation
   file and proof are byte arrays, with the signed width passed in
   the argument position used by the reader. -/
namespace No.GoldWire
open Encoding (Bytes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldProtocol (Mode)
open GoldClaim (Query Satisfied Agrees)
open GoldVerifierInput (Relation Bounded Decoded)
open GoldFinish (Observer)
open GoldShared (PlainSource PaddedSource)
open Distance (count)
open SimulationVerify (View after accepted)
open SingleRelease (Source Space)
noncomputable section
set_option exponentiation.threshold 520

variable {A B : Type} {P : Record.Plan} {text : String} {plan : ByteArray}
  {q : Query} {rel : Option (Relation ByteArray)} {xs : List Nat}

def read (plan : ByteArray) (rel : Option (Relation ByteArray)) (mode : Mode)
    (h : Suite) (b : Bytes) :=
  GoldVerifierInput.verify h 256 mode plan rel ⟨b.toArray⟩

def TrueClaim (text : String) (P : Record.Plan) (rel : Option (Relation ByteArray)) :=
  ∃ query, Decoded rel query ∧
    match query with
    | none => ∃ xs, Record.check P xs = true
    | some q => Satisfied q text

def FalseFile (text : String) (P : Record.Plan) (plan : ByteArray)
    (mode : Mode) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), ∃ rel,
    read plan rel mode (hashes ω) b = true ∧ ¬ TrueClaim text P rel

theorem rejected (exactPlan : Bounded plan text) (parsed : TextRecord.decodePlan text = some P)
    {mode : Mode} {obs : Observer} {ω : Tape} (bad : FalseFile text P plan mode obs ω) :
    GoldCorrect.Accepts text mode 256 obs ω ∧ ∀ inputs, Record.check P inputs = false := by
  obtain ⟨b,sent,rel,pass,no⟩ := bad
  obtain ⟨t,v,seen,matchQuery,ok⟩ := GoldVerifierInput.verify_iff.mp pass
  have eq := Option.some.inj (exactPlan.2.symm.trans seen.2)
  subst t
  cases v with
  | none =>
    refine ⟨⟨b,sent,ok⟩,?_⟩
    intro xs
    exact Bool.eq_false_iff.mpr fun hit => no ⟨none,matchQuery,xs,hit⟩
  | some q =>
    exact GoldClaim.rejected parsed ⟨b,sent,q,ok,fun sat => no ⟨some q,matchQuery,sat⟩⟩

def Sound (P : Record.Plan) (text : String) (plan : ByteArray) (obs : Observer)
    (mode : Mode) (s : Support) (h : Nat) :=
  let prog := GoldCorrect.completed P mode 256 text obs
  let worlds := pool s h
  ∀ Q G, NativeIdeal.Budget prog Q →
    (∀ ω ∈ worlds, GoldRawWindows.charge (prog.run (hashes ω)).1 ≤ G) →
    2^256 * count worlds (FalseFile text P plan mode obs) ≤ GoldRawRate.error Q G * worlds.length

theorem sound (exactPlan : Bounded plan text) (parsed : TextRecord.decodePlan text = some P)
    {s : Support} {h : Nat} {obs : Observer} {before : Program B}
    {probe : List Entry × B → RawPrivacy.Observer A}
    (cover : GoldShared.Coverage obs before probe P text s h) (m : Mode) :
    Sound P text plan obs m s h := by
  obtain ⟨sub,fit⟩ := cover.readers m
  have room : 256 ≤ h := Nat.le_trans (Nat.le_max_left ..) (Nat.max_le.mp fit).1
  intro Q G calls spent
  exact GoldRelation.transfer (rejected exactPlan parsed)
    (fun no => GoldCorrect.raw_on parsed no sub room room calls spent)

theorem automatic {obs : Observer} {mode : Mode} {s : Support} {h : Nat}
    (law : Sound P text plan obs mode s h) :
    let prog := GoldCorrect.completed P mode 256 text obs
    let Q := (NativeManifest.plan prog).queries
    let worlds := pool s h
    2^256 * count worlds (FalseFile text P plan mode obs) ≤
      GoldRawRate.error Q (Q*GoldRawRate.maxWindows prog) * worlds.length :=
  law _ _ (NativeIdeal.automatic _) (fun ω _ => GoldRawRate.windows _ (NativeIdeal.automatic _) ω)

theorem linked (exactPlan : Bounded plan text) (source : Decoded rel (some q))
    (h : Suite) (m : Mode) (b : Bytes) :
    read plan rel m h b = GoldClaim.verify q h 256 m text b :=
  GoldVerifierInput.verify_eq exactPlan source

def Issued (plan values : ByteArray) (rel : Option (Relation ByteArray))
    (m : Mode) (h : Suite) (tape : Bytes) :=
  ∃ b, GoldProducer.issue h m plan values tape = some b ∧ read plan rel m h b = true

variable {values : ByteArray}

-- Alternative whitespace or decimal spellings cannot affect the job.
theorem same (exactPlan : Bounded plan text) (parsed : TextRecord.decodePlan text = some P)
    (valid : Record.check P xs = true) (accepted : GoldWriterInput.parse plan values = .ok (text,xs))
    (h : Suite) (m : Mode) (bs : Bytes) :
    GoldProducer.issue h m plan values bs =
      GoldProducer.issue h m plan (GoldValues.encode xs) bs := by
  rw [GoldProducer.issue,GoldProducer.issue,GoldWriterInput.prepare,GoldWriterInput.prepare,
    accepted,GoldValues.accepted exactPlan.1 exactPlan.2 parsed valid]

variable {q : Option Query}

theorem verdict (exactPlan : Bounded plan text) (source : Decoded rel q)
    (h : Suite) (m : Mode) (b : Bytes) :
    read plan rel m h b = GoldVerifierInput.verdict h 256 m text q b :=
  GoldVerifierInput.verify_eq exactPlan source

theorem plain {src : GoldPlain.Source P} (exactPlan : Bounded plan src.text)
    (source : Decoded rel q) (valid : Record.check P xs = true)
    (accepted : GoldWriterInput.parse plan values = .ok (src.text,xs))
    {z : List Bytes × Tape} {worlds : List Tape}
    (mem : z ∈ GoldPlainRate.worlds (GoldTrial.cap P + 1) worlds) :
    Issued plan values rel .plain (hashes z.2) z.1.flatten ↔
      GoldShared.PlainVerified src q xs z := by
  obtain ⟨bs,hb,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  simp only [Issued,same exactPlan src.parsed valid accepted,
    GoldProducer.plain _ exactPlan.1 src exactPlan.2 valid hb,
    verdict exactPlan source,GoldShared.PlainVerified]

theorem padded {src : SingleRelease.Source P} (fuel : src.fuel = 256)
    (exactPlan : Bounded plan src.text) (source : Decoded rel q)
    (valid : Record.check P xs = true)
    (accepted : GoldWriterInput.parse plan values = .ok (src.text,xs)) {z : Tape × Bytes} {worlds : List Tape}
    (mem : z ∈ GoldPaddedRate.population P worlds) :
    Issued plan values rel .padded (hashes z.1) z.2 ↔
      GoldShared.PaddedVerified src q xs z := by
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨bs,hb,rfl⟩ := List.mem_map.mp h
  have room : bs.length ≤ GoldPaddedStream.limit P := Nat.le_of_eq (LateMask.draw_length hb)
  simp only [Issued,same exactPlan src.parsed valid accepted,
    GoldProducer.padded _ exactPlan.1 src fuel exactPlan.2 valid room,
    verdict exactPlan source,GoldShared.PaddedVerified,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,⟨⟨b,r⟩,hit,rfl⟩,pass⟩
    exact ⟨b,r,hit,pass⟩
  · rintro ⟨b,r,hit,pass⟩
    exact ⟨b,⟨(b,r),hit,rfl⟩,pass⟩

-- Retain the full verifier audit log. The Boolean in the observation
-- comes directly from passing the proof bytes to the input reader.
variable (src : Source P) (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)

def observe (plan values : ByteArray) (rel : Option (Relation ByteArray))
    (z : Tape × Bytes) : View B A :=
  let h := hashes z.1
  let first := before.run h
  let out := GoldProducer.issue h .padded plan values z.2
  let result := (after src probe first out).run h
  (first,out,result.1,result.2.1,(out.map (read plan rel .padded h)).getD false)

def observations (plan values : ByteArray) (rel : Option (Relation ByteArray))
    (s : Space P) :=
  (GoldPaddedRate.population P s.suites).map (observe src before probe plan values rel)

theorem replay (fuel : src.fuel = 256) (exactPlan : Bounded plan src.text)
    (source : Decoded rel q) (agree : GoldShared.Linked q src.text P)
    (valid : Record.check P xs = true)
    (accepted : GoldWriterInput.parse plan values = .ok (src.text,xs)) (s : Space P) :
    observations src before probe plan values rel s =
      GoldWriterRelease.streamed src s before (after src probe) xs := by
  have eq (h : Suite) : read plan rel .padded h =
      GoldCRTReader.verify h src.fuel .padded src.text := by
    rw [fuel]
    exact funext fun b => (verdict exactPlan source h .padded b).trans agree.verdict_eq
  rw [observations,GoldPaddedRate.population,List.map_flatMap,GoldWriterRelease.streamed]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x _
  rw [List.map_map]
  apply List.map_congr_left
  intro bs mem
  have room : bs.length ≤ GoldPaddedStream.limit P := Nat.le_of_eq (LateMask.draw_length mem)
  simp only [Function.comp_def,observe,GoldWriterRelease.observe,
    same exactPlan src.parsed valid accepted,
    GoldProducer.padded _ exactPlan.1 src fuel exactPlan.2 valid room,eq]
  let out := (GoldPaddedStream.replay (GoldPaddedStream.program (hashes x) src xs) bs).map Prod.fst
  have yes := congrArg Prod.snd (SimulationVerify.verdict src probe (NativeWorld.xof x)
    (before.run (hashes x)) out)
  exact congrArg (fun result => (_,_,_,_,result)) yes.symm

#print axioms rejected
#print axioms sound
#print axioms automatic
#print axioms same
#print axioms plain
#print axioms padded
#print axioms replay
end
end No.GoldWire

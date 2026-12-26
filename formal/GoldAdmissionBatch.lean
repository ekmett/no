import GoldAdmissionRelease
import LinkedBatch

/- Fix the public statement and its selected route before the first
   request. A private input determines original record bytes. Only the
   effective assignment is handed to the physical batch writer. -/
namespace No.GoldAdmissionBatch
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Program)
open NativeFri (Suite)
open SingleRelease (Space)
open GoldAdmission (Route select Crossing)
open LinkedBatch

structure Source where
  X : Type
  publicData : X
  text : String
  route : Route .padded text
  selected : select .padded text = some route
  ready : ByteArray → Prop
  values : ByteArray → Option ByteArray
  issue : ByteArray → Suite → Bytes → Option Bytes
  read : Suite → Bytes → Bool
  writer : ∀ {v}, ready v →
    ∃ raw, values v = some raw ∧ GoldWire.Assignment text.toUTF8 text route.original raw ∧
      ∀ h tape, issue v h tape = GoldAdmission.issue h .padded text.toUTF8 raw tape
  reader : ∀ h b, read h b = GoldCRTReader.verify h 256 .padded route.text b

namespace Source
variable {A B : Type} (c : Source)

def project (input : ByteArray) : Option (List Nat) := do
  let raw ← c.values input
  let (_,xs) ← (GoldWriterInput.parse c.text.toUTF8 raw).toOption
  guard (Record.check c.route.original xs)
  c.route.encode xs

-- Every successful projection comes from a checked original record,
-- and every crossing gives its unique canonical assignment.
theorem project_iff {v : ByteArray} {ys : List Nat} :
    c.project v = some ys ↔
      ∃ raw xs, c.values v = some raw ∧ Crossing c.route raw xs ys := by
  constructor
  · intro done
    simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at done
    obtain ⟨raw,hit,⟨text,xs⟩,read,_,ok,mapped⟩ := done
    have parsed : GoldWriterInput.parse c.text.toUTF8 raw = .ok (text,xs) := by
      cases h : GoldWriterInput.parse c.text.toUTF8 raw <;> simp_all [Except.toOption]
    cases Option.some.inj ((GoldWriterInput.parse_iff.mp parsed).2.2.1.symm.trans
      (Utf8.roundtrip c.text))
    obtain ⟨_,_,sent⟩ := GoldAdmission.crossing c.selected
      (values := raw) ⟨xs,parsed,by simpa using ok⟩
    cases (Prod.mk.inj (Except.ok.inj (sent.parsed.symm.trans parsed))).2
    cases Option.some.inj (sent.mapped.symm.trans mapped)
    exact ⟨_,_,hit,sent⟩
  · rintro ⟨_,_,hit,mapped⟩
    simp [project,hit,mapped.parsed,Except.toOption,guard,mapped.original,mapped.mapped]

theorem linked {v} (ok : c.ready v) :
    ∃ raw xs ys, c.values v = some raw ∧ Crossing c.route raw xs ys ∧
      c.project v = some ys ∧ ∀ h tape, c.issue v h tape =
        GoldProducer.issue h .padded c.route.text.toUTF8 (GoldValues.encode ys) tape := by
  obtain ⟨raw,hit,checked,agree⟩ := c.writer ok
  obtain ⟨xs,ys,mapped⟩ := GoldAdmission.crossing c.selected checked
  exact ⟨raw,xs,ys,hit,mapped,c.project_iff.mpr ⟨_,_,hit,mapped⟩,
    fun h tape => (agree h tape).trans (mapped.writer h tape)⟩

def link : Link where
  X := c.X
  publicData := c.publicData
  P := c.route.plan
  text := c.route.text
  src := c.route.admitted
  ready := c.ready
  project := c.project
  issue := c.issue
  read := c.read
  writer := by
    intro v ok
    obtain ⟨_,_,ys,_,mapped,hit,same⟩ := c.linked ok
    exact ⟨ys,hit,mapped.checked,same⟩
  reader := c.reader

variable {s : Space c.route.plan} {r : Nat} {pre : Program B}
    {k : BatchAdaptive.Strategy B A} {choose : Policy B}

theorem adapt (first : ∃ v, c.ready v) (allowed : Allowed c.link s r pre k choose) :
    ∃ ys : BatchPolicy.History B → List Nat,
      (∀ past, Record.check c.route.plan (ys past) = true) ∧
      (∀ past, c.ready (choose past) → ∃ raw xs, c.values (choose past) = some raw ∧
        Crossing c.route raw xs (ys past)) ∧
      real c.link s r pre k choose =
        GoldWriterBatch.actual c.route.admitted.val s r pre k ys := by
  obtain ⟨ys,valid,read,same⟩ := LinkedBatch.adapt c.link first allowed
  refine ⟨ys,valid,?_,same⟩
  intro past ok
  exact c.project_iff.mp (read past ok)

variable (r : Nat) (pre : Program B) (caller : Caller B A) (old : List Bytes)

abbrev Guarantee : Prop :=
    let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c.link r caller))
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.route.plan, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.route.admitted.val s ∧
        Privacy c.link s r pre caller (margin r f.Q f.N old.length))

theorem adaptive (first : ∃ v, c.ready v) : c.Guarantee r pre caller old :=
  LinkedBatch.adaptive c.link r pre caller old first

theorem audited (first : ∃ v, c.ready v) {Q N : Nat}
    (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) r N) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.route.plan, s.support = support ∧ s.blocks = horizon ∧
        Privacy c.link s r pre caller (margin r Q (N + r*GoldFinish.perFile 256) old.length)) :=
  LinkedBatch.audited c.link r pre caller old first early later

#print axioms project_iff
#print axioms linked
#print axioms adapt
#print axioms adaptive
#print axioms audited
end Source

open GoldVerifierInput (Relation Bounded Decoded decode query decode_iff query_iff sourceCheck)
open GoldWire (Assignment)

-- Unmarked plans may be bare, or linked to one natural or signed
-- query. Use the same byte guard and source check as the real reader.
structure Case where
  plan : ByteArray
  relation : Option (Relation ByteArray)
  text : String
  q : Option GoldClaim.Query
  route : Route .padded text
  bounded : Bounded plan text
  decoded : Decoded relation q
  selected : select .padded text = some route
  spelling : route.lowered = false ∨ text.toUTF8 = plan
  agrees : GoldShared.Linked q text route.original

namespace Case

def fromFiles (plan : ByteArray) (rel : Option (Relation ByteArray)) : Option Case := do
  let ⟨text,raw⟩ ← (decode plan).attach
  let ⟨q,read⟩ ← (query rel).attach
  if ok : sourceCheck text q then
    let ⟨route,sel⟩ ← (select .padded text).attach
    if written : route.lowered = false ∨ text.toUTF8 = plan then
      return ⟨plan,rel,text,q,route,decode_iff.mp raw,query_iff.mp read,sel,written,
        (GoldAdmission.linked route.parsed).mp ok⟩
  failure

variable (c : Case)

private theorem attached {α : Type} {o : Option α} {x : α} (ok : o = some x) :
    o.attach = some ⟨x,ok⟩ := Option.attach_eq_some_iff.mpr ok

theorem roundtrip : fromFiles c.plan c.relation = some c := by
  have ok := (GoldAdmission.linked c.route.parsed).mpr c.agrees
  simp only [fromFiles,attached (decode_iff.mpr c.bounded),attached (query_iff.mpr c.decoded),
    Option.bind_eq_bind,Option.bind_some,attached c.selected,dif_pos ok,dif_pos c.spelling]
  rfl

-- Parsing the same private file gives the same list at the decoded
-- text, even on the native branch with no additional spelling check.
private theorem parsed {v : ByteArray} {xs : List Nat} :
    GoldWriterInput.parse c.plan v = .ok (c.text,xs) ↔
    GoldWriterInput.parse c.text.toUTF8 v = .ok (c.text,xs) := by
  simp only [GoldWriterInput.parse_iff,c.bounded.1,c.bounded.2,
    GoldValues.plan_size c.route.parsed,Utf8.roundtrip,true_and]

private theorem read (h : Suite) (b : Bytes) :
    GoldAdmission.verify h 256 .padded c.plan c.relation ⟨b.toArray⟩ =
      GoldCRTReader.verify h 256 .padded c.route.text b := by
  apply Bool.eq_iff_iff.mpr
  rw [GoldAdmission.verify_iff]
  constructor
  · rintro ⟨_,_,r,raw,_,sel,_,_,pass⟩
    cases Option.some.inj (raw.2.symm.trans c.bounded.2)
    cases Option.some.inj (sel.symm.trans c.selected)
    exact pass
  · exact fun pass => ⟨_,_,_,c.bounded,c.decoded,c.selected,c.spelling,c.agrees,pass⟩

def source : Source where
  X := ByteArray × Option (Relation ByteArray)
  publicData := (c.plan,c.relation)
  text := c.text
  route := c.route
  selected := c.selected
  ready := Assignment c.plan c.text c.route.original
  values := some
  issue := fun v h => GoldAdmission.issue h .padded c.plan v
  read := fun h b => GoldAdmission.verify h 256 .padded c.plan c.relation ⟨b.toArray⟩
  writer := by
    rintro v ⟨xs,ok,checked⟩
    have same := c.parsed.mp ok
    refine ⟨v,rfl,⟨xs,same,checked⟩,?_⟩
    intro h tape
    rcases c.spelling with native|bytes
    · have raw := (GoldWire.canonical c.route.parsed).1
      rw [GoldAdmission.issue,GoldAdmission.issue,
        GoldAdmission.writer_native c.bounded c.selected native,
        GoldAdmission.writer_native raw c.selected native,
        GoldWriterInput.prepare,GoldWriterInput.prepare,ok,same]
    · rw [bytes]
  reader := c.read

theorem first_iff : (∃ v, c.source.ready v) ↔ GoldShared.Holds c.q c.text c.route.original := by
  rw [c.agrees.exact]
  constructor
  · rintro ⟨_,xs,_,valid⟩
    exact ⟨xs,valid⟩
  · rintro ⟨xs,valid⟩
    exact ⟨GoldValues.encode xs,xs,
      GoldValues.accepted c.bounded.1 c.bounded.2 c.route.parsed valid,valid⟩

theorem project_iff {v : ByteArray} {ys : List Nat} :
    c.source.project v = some ys ↔
    ∃ xs, GoldWriterInput.parse c.plan v = .ok (c.text,xs) ∧ Crossing c.route v xs ys := by
  rw [c.source.project_iff]
  constructor
  · rintro ⟨raw,xs,hit,mapped⟩
    cases Option.some.inj (show some v = some raw from hit)
    exact ⟨xs,c.parsed.mpr mapped.parsed,mapped⟩
  · rintro ⟨xs,_,mapped⟩
    exact ⟨v,xs,rfl,mapped⟩

theorem adaptive {A B : Type} (r : Nat) (pre : Program B) (caller : Caller B A)
    (old : List Bytes) (holds : GoldShared.Holds c.q c.text c.route.original) :
    c.source.Guarantee r pre caller old :=
  c.source.adaptive r pre caller old (c.first_iff.mpr holds)

#print axioms roundtrip
#print axioms first_iff
#print axioms project_iff
#print axioms adaptive
end Case

-- Two full records for the same unmarked query give distinct checked
-- assignments. Neither an incorrect product nor a marked source passes.
#guard Id.run do
  let p := "NO-NAT-1 512\nv\nv\nv\nv\nmul 0 1 3\neq 3 2\n".toUTF8
  let rel := fun tail => some (Relation.natural
    ("product : nat -> nat -> nat -> type = a b c => not (ne (mul a b) c)\n%query product " ++
      tail).toUTF8)
  let some c := Case.fromFiles p (rel "X Y Z") | return false
  let some left := c.source.project "$values 6 7 42 42\n".toUTF8 | return false
  let some right := c.source.project "$values 3 8 24 24\n".toUTF8 | return false
  return c.route.lowered && left != right && Record.check c.route.plan left &&
    Record.check c.route.plan right && (c.source.project "$values 3 8 25 25\n".toUTF8).isNone &&
    (Case.fromFiles p (rel "X Y public Z")).isNone && (Case.fromFiles p (rel "X Y X")).isNone

end No.GoldAdmissionBatch

import PublicNatural
import PublicSigned
import GoldVerifierInput
import GoldValues

/- Derive the public arithmetic statement from the verifier's original
   query, plan and one explicit case. The assignment never participates
   in selecting the public coordinates or regenerating the statement. -/
namespace No.PublicStatement
open Record (Plan)
open GoldClaim (Query)
open GoldVerifierInput (Relation Read)
open PublicValues (Claims Pins)

structure Statement where
  base : Plan
  pins : Pins

def Statement.plan (s : Statement) := PublicValues.specialize s.base s.pins

private def resolve (q : Query) (text : String) (shown : Claims) : Option Statement := do
  match q with
  | .natural source =>
    let d ← SourceText.problemWith source text []
    guard (Source.certified d.query d.plan d.formula)
    let pins ← PublicNatural.translate d shown
    guard (PublicValues.Valid d.plan pins)
    return ⟨d.plan,pins⟩
  | .signed width source =>
    let d ← SignedAir.read width source text
    return ⟨SignedRetained.original d,← PublicSigned.translate d shown⟩

variable (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)

def decode : Option (Query × String × Claims) := do
  let some q ← GoldVerifierInput.query (some relation) | failure
  let text ← GoldVerifierInput.decode plan
  let line ← GoldVerifierInput.decode claims
  return (q,text,← PublicValues.parse line)

def read : Option Statement := do
  let (q,text,shown) ← decode plan relation claims
  resolve q text shown

def Holds (q : Query) (text : String) (shown : Claims) : Prop :=
  match q with
  | .natural src => ∃ d, GoldRelation.Agrees src text d ∧ PublicNatural.Satisfied d shown
  | .signed width src => ∃ d, SignedAir.Agrees width src text d ∧ PublicSigned.Satisfied d shown

def Satisfied : Prop :=
  ∃ q text shown, decode plan relation claims = some (q,text,shown) ∧ Holds q text shown

inductive Output where
  | direct
  | files (plan : ByteArray) (record : Option ByteArray)

private def derived : Except String (Statement × Option String) := do
  let some s := read plan relation claims
    | throw "expected a matching query and plan with distinct in-range ARG=VALUE claims"
  if s.plan.slots.any Option.isNone then
    let some text := PublicValues.render s.base s.pins
      | throw "specialized plan exceeds the arithmetic reader or comparison limits"
    return (s,some text)
  else if Record.check s.plan [] then return (s,none)
  else throw "public values fail the original equations"

private def convert (plan : ByteArray) (s : Statement) :
    Option ByteArray → Except String (Option ByteArray)
  | none => .ok none
  | some record => do
    let (_,xs) ← GoldWriterInput.parse plan record
    let some ys := PublicValues.project s.base s.pins xs
      | throw "assignment fails the original plan or the public values"
    return some (GoldValues.encode ys)

def compile (values : Option ByteArray) : Except String Output := do
  let (s,out) ← derived plan relation claims
  match out with
  | none =>
    if values.isNone then return .direct
    else throw "all slots are public, omit the record and output paths"
  | some text => return .files text.toUTF8 (← convert plan s values)

def prepare (hash : NativeFri.Suite) (fuel : Nat) (mode : GoldProtocol.Mode)
    (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray) : Except String Read := do
  let (_,out) ← derived plan relation claims
  let some text := out
    | throw "all slots are public, run --specialize without output paths for an exact check"
  return GoldVerifierInput.reader hash fuel mode text

variable {plan relation claims} {s : Statement} {q : Query} {text : String}
    {shown : Claims} {hash : NativeFri.Suite} {fuel : Nat} {mode : GoldProtocol.Mode}
    {reader : Read} {values : Option ByteArray}

private theorem resolved (ok : resolve q text shown = some s) :
    GoldClaim.Agrees q text s.base ∧ PublicValues.Valid s.base s.pins ∧
      (Holds q text shown ↔ ∃ ys, Record.check s.plan ys = true) := by
  cases q with
  | natural src =>
    simp [resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨d,read,cert,pins,translated,valid,rfl⟩ := ok
    have a : GoldRelation.Agrees src text d := ⟨read,cert⟩
    refine ⟨⟨a.shape.1,d,a⟩,valid,?_⟩
    refine Iff.trans ?_ (PublicNatural.satisfied_iff a translated valid)
    constructor
    · rintro ⟨e,h,sat⟩
      exact Option.some.inj (h.read.symm.trans a.read) ▸ sat
    · exact fun sat => ⟨d,a,sat⟩
  | signed width src =>
    simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨d,read,pins,translated,rfl⟩ := ok
    have a := SignedAir.read_iff.mp read
    refine ⟨⟨a.decoded,d,a⟩,(PublicSigned.translate_iff.mp translated).2,?_⟩
    refine Iff.trans ?_ (PublicSigned.satisfied_iff a translated)
    constructor
    · rintro ⟨e,h,sat⟩
      exact Option.some.inj (h.parsed.symm.trans a.parsed) ▸ sat
    · exact fun sat => ⟨d,a,sat⟩

theorem linked (hit : read plan relation claims = some s) :
    PublicValues.Valid s.base s.pins ∧
    ∃ q text shown, decode plan relation claims = some (q,text,shown) ∧
      GoldClaim.Agrees q text s.base := by
  obtain ⟨⟨q,t,cs⟩,source,ok⟩ := Option.bind_eq_some_iff.mp hit
  have good := resolved (q:=q) (text:=t) (shown:=cs) ok
  exact ⟨good.2.1,q,t,cs,source,good.1⟩

theorem exact (hit : read plan relation claims = some s) :
    Satisfied plan relation claims ↔ ∃ ys, Record.check s.plan ys = true := by
  obtain ⟨⟨q,t,cs⟩,src,ok⟩ := Option.bind_eq_some_iff.mp hit
  rw [← (resolved (q:=q) (text:=t) (shown:=cs) ok).2.2]
  constructor
  · rintro ⟨_,_,_,found,sat⟩
    rw [src] at found
    cases found
    exact sat
  · exact fun sat => ⟨q,t,cs,src,sat⟩

private theorem variable_slot {P : Plan} (parsed : TextRecord.decodePlan text = some P) :
    P.slots.any Option.isNone = true := by
  unfold TextRecord.decodePlan at parsed
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp parsed
  split at body <;> try contradiction
  split at body <;> try contradiction
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_,present,out⟩ := Option.bind_eq_some_iff.mp body
  cases out
  simp [guard] at present
  simpa using present.1

private theorem file_iff :
    derived plan relation claims = .ok (s,some text) ↔
      read plan relation claims = some s ∧ PublicValues.render s.base s.pins = some text := by
  constructor
  · intro result
    unfold derived at result
    split at result <;> try contradiction
    split at result
    · split at result <;> try contradiction
      cases result
      exact ⟨by assumption,by assumption⟩
    · split at result <;> cases result
  · rintro ⟨hit,sent⟩
    have yes : s.plan.slots.any Option.isNone = true :=
      variable_slot (PublicValues.render_ok sent).2.2.2.1
    simp [derived,hit,yes,sent]
    rfl

theorem ready (hit : read plan relation claims = some s)
    (sent : PublicValues.render s.base s.pins = some text) :
    prepare hash fuel mode plan relation claims = .ok (GoldVerifierInput.reader hash fuel mode text) := by
  rw [prepare,file_iff.mpr ⟨hit,sent⟩]
  rfl

theorem prepared (ok : prepare hash fuel mode plan relation claims = .ok reader) :
    ∃ s, read plan relation claims = some s ∧
      PublicValues.render s.base s.pins = some (Compare.render s.plan) ∧
      TextRecord.decodePlan (Compare.render s.plan) = some s.plan ∧
      ∀ b, reader.run b = GoldCRTReader.verify hash fuel mode (Compare.render s.plan) b := by
  unfold prepare at ok
  cases result : derived plan relation claims with
  | error => rw [result] at ok; contradiction
  | ok pair =>
    obtain ⟨s,_|text⟩ := pair
    · rw [result] at ok; contradiction
    obtain ⟨hit,sent⟩ := file_iff.mp result
    obtain ⟨_,_,rfl,parsed,_⟩ := PublicValues.render_ok sent
    rw [result] at ok
    cases ok
    exact ⟨s,hit,sent,parsed,GoldVerifierInput.reader_eq _ _ _ _⟩

private theorem terminal_iff :
    derived plan relation claims = .ok (s,none) ↔
      read plan relation claims = some s ∧ s.plan.slots.any Option.isNone = false ∧
      Record.check s.plan [] = true := by
  constructor
  · intro result
    unfold derived at result
    split at result <;> try contradiction
    split at result
    · split at result <;> cases result
    · split at result <;> try contradiction
      cases result
      exact ⟨by assumption,Bool.eq_false_iff.mpr (by assumption),by assumption⟩
  · rintro ⟨hit,empty,yes⟩
    simp [derived,hit,empty,yes]
    rfl

theorem direct_result :
    compile plan relation claims values = .ok .direct ↔
      values = none ∧ ∃ s, read plan relation claims = some s ∧
        s.plan.slots.any Option.isNone = false ∧ Record.check s.plan [] = true := by
  constructor
  · intro ok
    unfold compile at ok
    cases h : derived plan relation claims with
    | error => rw [h] at ok; contradiction
    | ok result =>
      obtain ⟨s,_|t⟩ := result <;> rw [h] at ok
      · cases values with
        | none => exact ⟨rfl,s,terminal_iff.mp h⟩
        | some => contradiction
      · cases projected : convert plan s values <;> simp [projected,bind,Except.bind,pure,Except.pure] at ok
  · rintro ⟨rfl,s,done⟩
    rw [compile,(terminal_iff (s:=s)).mpr done]
    rfl

theorem direct (ok : compile plan relation claims values = .ok .direct) :
    Satisfied plan relation claims := by
  obtain ⟨_,s,hit,_,yes⟩ := direct_result.mp ok
  exact (exact hit).mpr ⟨[],yes⟩

-- No-input cases have a unique possible assignment. Check it directly.
theorem direct_iff (hit : read plan relation claims = some s)
    (absent : s.plan.slots.any Option.isNone = false) :
    compile plan relation claims none = .ok .direct ↔ Satisfied plan relation claims := by
  refine ⟨direct,fun sat => ?_⟩
  obtain ⟨ys,checked⟩ := (exact hit).mp sat
  obtain ⟨_,bind,_⟩ := Record.check_iff.mp checked
  have empty : ys = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [Compare.count bind,List.count_eq_zero]
    intro mem
    exact Bool.noConfusion (absent.symm.trans (List.any_eq_true.mpr ⟨none,mem,rfl⟩))
  exact direct_result.mpr ⟨rfl,s,hit,absent,empty ▸ checked⟩

theorem decoded (got : decode plan relation claims = some (q,text,shown)) :
    GoldVerifierInput.Decoded (some relation) (some q) ∧ GoldVerifierInput.Bounded plan text ∧
      ∃ line, GoldVerifierInput.Bounded claims line ∧ PublicValues.parse line = some shown := by
  unfold decode at got
  obtain ⟨_|a,source,rest⟩ := Option.bind_eq_some_iff.mp got
  · contradiction
  obtain ⟨t,read,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨line,caseFile,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,fields,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  exact ⟨GoldVerifierInput.query_iff.mp source,GoldVerifierInput.decode_iff.mp read,
    line,GoldVerifierInput.decode_iff.mp caseFile,fields⟩

theorem exported (hit : read plan relation claims = some s)
    (sent : PublicValues.render s.base s.pins = some text) :
    compile plan relation claims none = .ok (.files text.toUTF8 none) := by
  rw [compile,file_iff.mpr ⟨hit,sent⟩]
  rfl

theorem compile_iff (hit : read plan relation claims = some s)
    (sent : PublicValues.render s.base s.pins = some text) {v out} :
    compile plan relation claims (some v) = .ok (.files text.toUTF8 (some out)) ↔
    ∃ original xs ys, GoldWriterInput.parse plan v = .ok (original,xs) ∧
      PublicValues.project s.base s.pins xs = some ys ∧ out = GoldValues.encode ys := by
  rw [compile,file_iff.mpr ⟨hit,sent⟩]
  cases parse : GoldWriterInput.parse plan v with
  | error => simp [convert,parse,bind,Except.bind]
  | ok result =>
    obtain ⟨t,xs⟩ := result
    cases got : PublicValues.project s.base s.pins xs <;>
      simp [convert,parse,got,bind,Except.bind,pure,Except.pure,throw,and_assoc,eq_comm]

theorem compiled (hit : read plan relation claims = some s)
    (sent : PublicValues.render s.base s.pins = some text) {v out}
    (output : compile plan relation claims (some v) = .ok (.files text.toUTF8 (some out))) :
    ∃ ys, Record.check s.plan ys = true ∧ out = GoldValues.encode ys := by
  obtain ⟨_,_,ys,_,proj,rfl⟩ := (compile_iff hit sent).mp output
  exact ⟨ys,((PublicValues.project_iff (linked hit).1).mp proj).2,rfl⟩

theorem realize (hit : read plan relation claims = some s)
    (sent : PublicValues.render s.base s.pins = some text) {ys}
    (checked : Record.check s.plan ys = true) :
    ∃ values, compile plan relation claims (some values) =
      .ok (.files text.toUTF8 (some (GoldValues.encode ys))) := by
  obtain ⟨valid,_,t,_,got,a⟩ := linked hit
  obtain ⟨xs,restored,yes,_⟩ := (PublicValues.check_iff valid).mp checked
  have parsed := GoldValues.accepted (decoded got).2.1.1 (decoded got).2.1.2 a.parsed yes
  exact ⟨_,(compile_iff hit sent).mpr ⟨t,xs,ys,parsed,(PublicValues.roundtrip valid).mpr restored,rfl⟩⟩

-- A successful export is the same plan the verifier will derive.
-- The second artifact exists exactly when a full record was supplied.
theorem files {out : ByteArray} {record : Option ByteArray}
    (ok : compile plan relation claims values = .ok (.files out record)) :
    ∃ s text, read plan relation claims = some s ∧ PublicValues.render s.base s.pins = some text ∧
      out = text.toUTF8 ∧ record.isSome = values.isSome := by
  unfold compile at ok
  cases result : derived plan relation claims with
  | error => rw [result] at ok; contradiction
  | ok pair =>
    obtain ⟨s,_|t⟩ := pair <;> rw [result] at ok
    · cases values <;> cases ok
    obtain ⟨hit,sent⟩ := file_iff.mp result
    refine ⟨s,t,hit,sent,?_⟩
    cases values with
    | none => cases ok; exact ⟨rfl,rfl⟩
    | some v =>
      cases parsed : GoldWriterInput.parse plan v with
      | error => simp [convert,parsed,bind,Except.bind] at ok
      | ok pair =>
        obtain ⟨_,xs⟩ := pair
        cases sent : PublicValues.project s.base s.pins xs <;>
          simp [convert,parsed,sent,bind,Except.bind,pure,Except.pure,throw] at ok
        rw [← ok.1,← ok.2]
        exact ⟨rfl,rfl⟩

#print axioms linked
#print axioms exact
#print axioms prepared
#print axioms direct_iff
#print axioms compile_iff
#print axioms compiled
#print axioms realize
#print axioms files
end No.PublicStatement

import PublicSelection
import PublicNames
import PublicSigned
import PublicStatement

namespace No.PublicNatural
open PublicValues (Case)
open PublicNames (Definitions)
open SourceText (Problem)
open Record (values)
variable {d : Problem} {xs : List Nat}

-- Read only the designated results from the checked assignment. Both
-- positional and named references must resolve against the same plan.
def publish (d : Problem) (marks : List Nat) (defs : Definitions) (xs : List Nat) : Option Case := do
  guard (marks ≠ [] ∨ defs ≠ [])
  let ws ← Record.prepare d.plan xs
  guard (d.plan.gates.all (Record.test (values ws)))
  let shown ← PublicValues.select marks (← lookup d ws)
  let named ← PublicNames.lookup d defs ws
  let pins ← PublicNames.translate d defs shown named
  guard (PublicValues.Valid d.plan pins)
  return ⟨shown,named⟩

theorem publish_ok {marks : List Nat} {defs : Definitions} {out : Case}
    (hit : publish d marks defs xs = some out) :
    (marks ≠ [] ∨ defs ≠ []) ∧ out.shown.map Prod.fst = marks ∧
    Record.check d.plan xs = true ∧
    (∃ ws, Record.prepare d.plan xs = some ws ∧ Agrees out.shown d ws ∧
      out.named = PublicNames.answer d defs ws) ∧
    ∃ pins, PublicNames.translate d defs out.shown out.named = some pins ∧
      PublicValues.Valid d.plan pins := by
  simp [publish,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨live,ws,ready,pass,display,read,shown,got,named,localRead,pins,bound,valid,rfl⟩ := hit
  have yes : Record.check d.plan xs = true := by simpa [Record.check,ready] using pass
  rw [lookup_ok ready yes read] at got
  obtain ⟨same,agree⟩ := PublicValues.select_iff.mp got
  exact ⟨by grind,same,yes,⟨ws,ready,by simpa [Agrees] using agree,
    PublicNames.lookup_ok ready yes localRead⟩,pins,bound,valid⟩

#print axioms publish_ok
end No.PublicNatural

namespace No.PublicPublish
open GoldClaim (Query)
open PublicValues (Case)
open GoldVerifierInput (Relation)

-- Print one-based positions first, then marked names in source order.
def line (c : Case) : String :=
  let args := c.shown.map fun p => toString (p.1 + 1) ++ "=" ++ DecimalText.signed p.2
  let names := c.named.map fun p => p.1 ++ "=" ++ DecimalText.signed p.2
  String.intercalate " " (args ++ names) ++ "\n"

def extract (q : Query) (text : String) (xs : List Nat) : Option Case := do
  match q with
  | .natural src =>
    let (d,marks,defs) ← SourceText.namedProblemWith src text []
    guard (Source.certified d.query d.plan d.formula)
    PublicNatural.publish d marks defs xs
  | .signed width src =>
    let d ← SignedAir.read width src text
    return ⟨← PublicSigned.publish d d.call.publicPositions xs,[]⟩

-- Use the writer's full input reader. Round-trip the one case line
-- through the existing bounded parser before releasing any bytes.
def publish (plan : ByteArray) (relation : Relation ByteArray) (values : ByteArray) : Option String := do
  let some q ← GoldVerifierInput.query (some relation) | failure
  let (text,xs) ← (GoldWriterInput.parse plan values).toOption
  let shown ← extract q text xs
  let output := line shown
  guard (PublicValues.parseCase output = some shown)
  return output

variable {plan values : ByteArray} {relation : Relation ByteArray}
    {q : Query} {text out : String} {xs : List Nat} {shown : Case}

-- Preserve the order and multiplicity of the marked fields. Names
-- follow the source declarations. Hidden operands stay off the line.
def Marked (q : Query) (text : String) (xs : List Nat) (shown : Case) : Prop :=
  match q with
  | .natural src =>
    ∃ d marks defs ws, SourceText.namedProblemWith src text [] = some (d,marks,defs) ∧
      Source.certified d.query d.plan d.formula = true ∧
      (marks ≠ [] ∨ defs ≠ []) ∧ shown.shown.map Prod.fst = marks ∧
      Record.prepare d.plan xs = some ws ∧ PublicNatural.Agrees shown.shown d ws ∧
      shown.named = PublicNames.answer d defs ws
  | .signed width src =>
    ∃ d a, SignedAir.read width src text = some d ∧ d.call.publicPositions ≠ [] ∧
      shown.shown.map Prod.fst = d.call.publicPositions ∧ shown.named = [] ∧
      SignedText.recover d xs = some a ∧ PublicSigned.Shown d shown.shown a

theorem publish_iff :
    publish plan relation values = some out ↔
      ∃ q text xs shown,
        GoldVerifierInput.query (some relation) = some (some q) ∧
        GoldWriterInput.parse plan values = .ok (text,xs) ∧
        extract q text xs = some shown ∧ PublicValues.parseCase out = some shown ∧ out = line shown := by
  constructor
  · intro h
    obtain ⟨_|q,src,h⟩ := Option.bind_eq_some_iff.mp h
    · contradiction
    obtain ⟨⟨text,xs⟩,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨shown,found,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,valid,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine ⟨q,text,xs,shown,src,?_,found,by simpa [guard] using valid,rfl⟩
    cases eq : GoldWriterInput.parse plan values <;> rw [eq] at read <;> cases read
    rfl
  · rintro ⟨q,text,xs,shown,src,parsed,found,check,rfl⟩
    simp [publish,src,parsed,found,check,guard,Except.toOption]

private theorem case_ok (ok : PublicValues.parseCase out = some shown) :
    GoldVerifierInput.decode out.toUTF8 = some out := by
  obtain ⟨_,size,_⟩ := Option.bind_eq_some_iff.mp ok
  exact GoldVerifierInput.decode_iff.mpr
    ⟨by simpa [String.size_toUTF8,GoldWriterInput.planLimit,guard] using size,Utf8.roundtrip _⟩

theorem extract_ok (hit : extract q text xs = some shown) :
    Marked q text xs shown ∧
      ∃ base pins, PublicStatement.select q text shown = some (base,pins) ∧
        (PublicValues.project base pins xs).isSome = true := by
  cases q with
  | natural src =>
    obtain ⟨⟨d,marks,defs⟩,parsed,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,cert,ok⟩ := Option.bind_eq_some_iff.mp tail
    have proof : Source.certified d.query d.plan d.formula = true := by simpa [guard] using cert
    obtain ⟨live,positions,yes,⟨ws,ready,agree,names⟩,pins,bound,valid⟩ :=
      PublicNatural.publish_ok ok
    have policy : PublicStatement.required marks defs shown = true :=
      PublicStatement.required_iff.mpr (.inr (List.Perm.of_eq positions))
    refine ⟨⟨d,marks,defs,ws,parsed,proof,live,positions,ready,agree,names⟩,d.plan,pins,?_,
      (PublicNames.project_some bound valid).mpr ⟨yes,ws,ready,agree,List.Perm.of_eq names⟩⟩
    simp [PublicStatement.select,parsed,proof,policy,bound,valid,guard]
  | signed width src =>
    obtain ⟨d,parsed,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨fields,ok,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨_,live,_,positions,⟨a,read,agree⟩,_⟩ := PublicSigned.publish_ok ok
    obtain ⟨_,_,pins,ys,bound,projected,_⟩ :=
      PublicSigned.published (SignedAir.read_iff.mp parsed) ok
    have policy := (QueryMarks.required_iff (claims:=fields) (marks:=d.call.publicPositions)).mpr
      (.inr (List.Perm.of_eq positions))
    refine ⟨⟨d,a,parsed,live,positions,rfl,read,agree⟩,_,pins,?_,
      Option.isSome_iff_exists.mpr ⟨ys,projected⟩⟩
    simp [PublicStatement.select,parsed,policy,bound,guard]

/-- Only the designated coordinates are printed. Feeding that very line
    back to the public statement reader accepts the original assignment,
    and restoring its projection recovers every private input. -/
theorem linked (issued : publish plan relation values = some out) :
    ∃ q text xs shown, ∃ (s : PublicStatement.Statement) (ys : List Nat),
      PublicStatement.inputs plan relation = some (q,text) ∧
      GoldWriterInput.parse plan values = .ok (text,xs) ∧
      Marked q text xs shown ∧ out = line shown ∧ PublicValues.parseCase out = some shown ∧
      PublicStatement.read plan relation out.toUTF8 = some s ∧
      Record.check s.base xs = true ∧ s.project xs = some ys ∧
      (s.restore ys = some xs ∧ Record.check s.plan ys = true) ∧
      ∃ ws, Record.prepare s.base xs = some ws ∧ Record.prepare s.plan ys = some ws := by
  obtain ⟨q,t,inputs,cs,source,parse,hit,back,printed⟩ := publish_iff.mp issued
  obtain ⟨cap,_,utf,_⟩ := GoldWriterInput.parse_iff.mp parse
  have parsed := PublicStatement.inputs_iff.mpr
    ⟨GoldVerifierInput.query_iff.mp source,cap,utf⟩
  have returned : PublicStatement.decode plan relation out.toUTF8 = some (q,t,cs) := by
    simp [PublicStatement.decode,parsed,case_ok back,back]
  obtain ⟨marks,base,pins,selected,projected⟩ := extract_ok hit
  obtain ⟨mid,proj⟩ := Option.isSome_iff_exists.mp projected
  have valid := (PublicStatement.selected selected).2.1
  have checked := ((PublicValues.project_iff valid).mp proj).2
  obtain ⟨more,reduction⟩ := PublicReduce.complete checked
  let s : PublicStatement.Statement := ⟨base,pins,more⟩
  have read : PublicStatement.read plan relation out.toUTF8 = some s :=
    PublicStatement.read_iff.mpr ⟨q,t,cs,returned,selected,reduction⟩
  obtain ⟨ys,last⟩ := Option.isSome_iff_exists.mp ((PublicReduce.project_some reduction).mpr checked)
  have same : s.project inputs = some ys := Option.bind_eq_some_iff.mpr ⟨mid,proj,last⟩
  have pass := ((PublicStatement.project_some read).mp
    (Option.isSome_iff_exists.mpr ⟨ys,same⟩)).1
  exact ⟨q,t,inputs,cs,s,ys,parsed,parse,marks,printed,back,read,pass,same,
    (PublicStatement.project_iff read).mp same,(PublicStatement.projected read same).2⟩

#print axioms publish_iff
#print axioms extract_ok
#print axioms linked
end No.PublicPublish

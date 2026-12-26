import PublicReduce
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
  pins : Pins  -- displayed arguments selected by the case
  more : Pins  -- values inferred from the public equations

def Statement.literal (s : Statement) := PublicValues.specialize s.base s.pins
def Statement.plan (s : Statement) := PublicReduce.plan s.literal s.more
def Statement.render (s : Statement) := PublicReduce.render s.literal s.more

-- Project through the explicit and inferred pins in order. Undo them
-- in reverse order to recover the full original record.
def Statement.project (s : Statement) (xs : List Nat) : Option (List Nat) := do
  let mid ← PublicValues.project s.base s.pins xs
  PublicValues.project s.literal s.more mid

def Statement.restore (s : Statement) (ys : List Nat) : Option (List Nat) := do
  let mid ← PublicValues.restore s.literal s.more ys
  PublicValues.restore s.base s.pins mid

def select (q : Query) (text : String) (shown : Claims) : Option (Plan × Pins) := do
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
  let (base,pins) ← select q text shown
  let more ← PublicReduce.reduce (PublicValues.specialize base pins)
  return ⟨base,pins,more⟩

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
    | throw "expected a matching query and plan with consistent, distinct ARG=VALUE claims"
  if s.plan.gates = [] then return (s,none)
  else
    let some text := s.render
      | throw "specialized plan exceeds the arithmetic reader or comparison limits"
    return (s,some text)

private def convert (plan : ByteArray) (s : Statement) :
    Option ByteArray → Except String (Option ByteArray)
  | none => .ok none
  | some record => do
    let (_,xs) ← GoldWriterInput.parse plan record
    let some ys := s.project xs
      | throw "assignment fails the original plan or the public values"
    return some (GoldValues.encode ys)

def compile (values : Option ByteArray) : Except String Output := do
  let (s,out) ← derived plan relation claims
  match out with
  | none =>
    if values.isNone then return .direct
    else throw "no equations remain, omit the record and output paths"
  | some text => return .files text.toUTF8 (← convert plan s values)

def prepare (hash : NativeFri.Suite) (fuel : Nat) (mode : GoldProtocol.Mode)
    (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray) : Except String Read := do
  let (_,out) ← derived plan relation claims
  let some text := out
    | throw "no equations remain, run --specialize without output paths for an exact check"
  return GoldVerifierInput.reader hash fuel mode text

variable {plan relation claims} {s : Statement} {q : Query} {text : String}
    {shown : Claims} {hash : NativeFri.Suite} {fuel : Nat} {mode : GoldProtocol.Mode}
    {reader : Read} {values : Option ByteArray}

private theorem selected {base pins} (ok : select q text shown = some (base,pins)) :
    GoldClaim.Agrees q text base ∧ PublicValues.Valid base pins ∧
      (Holds q text shown ↔ ∃ ys, Record.check (PublicValues.specialize base pins) ys = true) := by
  cases q with
  | natural src =>
    simp [select,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨d,read,cert,pins,translated,valid,rfl,rfl⟩ := ok
    have a : GoldRelation.Agrees src text d := ⟨read,cert⟩
    refine ⟨⟨a.shape.1,d,a⟩,valid,?_⟩
    refine Iff.trans ?_ (PublicNatural.satisfied_iff a translated valid)
    constructor
    · rintro ⟨e,h,sat⟩
      exact Option.some.inj (h.read.symm.trans a.read) ▸ sat
    · exact fun sat => ⟨d,a,sat⟩
  | signed width src =>
    simp [select,Option.bind_eq_some_iff] at ok
    obtain ⟨d,read,translated,rfl⟩ := ok
    have a := SignedAir.read_iff.mp read
    refine ⟨⟨a.decoded,d,a⟩,(PublicSigned.translate_iff.mp translated).2,?_⟩
    refine Iff.trans ?_ (PublicSigned.satisfied_iff a translated)
    constructor
    · rintro ⟨e,h,sat⟩
      exact Option.some.inj (h.parsed.symm.trans a.parsed) ▸ sat
    · exact fun sat => ⟨d,a,sat⟩

theorem read_iff :
    read plan relation claims = some s ↔
      ∃ q text shown, decode plan relation claims = some (q,text,shown) ∧
        select q text shown = some (s.base,s.pins) ∧ PublicReduce.reduce s.literal = some s.more := by
  constructor
  · intro hit
    obtain ⟨⟨q,t,cs⟩,src,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨base,pins⟩,named,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨more,ok,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact ⟨q,t,cs,src,named,ok⟩
  · rintro ⟨q,t,cs,src,named,ok⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,src,Option.bind_eq_some_iff.mpr
      ⟨_,named,Option.bind_eq_some_iff.mpr ⟨_,ok,rfl⟩⟩⟩

theorem linked (hit : read plan relation claims = some s) :
    PublicValues.Valid s.base s.pins ∧
    ∃ q text shown, decode plan relation claims = some (q,text,shown) ∧
      GoldClaim.Agrees q text s.base := by
  obtain ⟨q,t,cs,src,named,_⟩ := read_iff.mp hit
  have good := selected named
  exact ⟨good.2.1,q,t,cs,src,good.1⟩

theorem reduced (hit : read plan relation claims = some s) :
    PublicReduce.reduce s.literal = some s.more := by
  obtain ⟨_,_,_,_,_,ok⟩ := read_iff.mp hit
  exact ok

theorem render_ok (sent : s.render = some text) :
    s.plan.gates ≠ [] ∧ text = Compare.render s.plan ∧
      TextRecord.decodePlan text = some s.plan ∧ Compare.supported s.plan = true :=
  PublicReduce.render_ok sent

private theorem pinned {base pins}
    (got : decode plan relation claims = some (q,text,shown))
    (named : select q text shown = some (base,pins)) :
    Satisfied plan relation claims ↔
      ∃ ys, Record.check (PublicValues.specialize base pins) ys = true := by
  rw [← (selected named).2.2]
  constructor
  · rintro ⟨_,_,_,found,sat⟩
    rw [got] at found
    cases found
    exact sat
  · exact fun sat => ⟨q,text,shown,got,sat⟩

-- Once the public arguments are well-formed, propagation and the closed
-- gate checks cannot reject a satisfiable case.
theorem complete {base pins}
    (got : decode plan relation claims = some (q,text,shown))
    (named : select q text shown = some (base,pins))
    (yes : Satisfied plan relation claims) : ∃ s, read plan relation claims = some s := by
  obtain ⟨_,ok⟩ := (pinned got named).mp yes
  obtain ⟨more,hit⟩ := PublicReduce.complete ok
  exact ⟨⟨base,pins,more⟩,read_iff.mpr ⟨q,text,shown,got,named,hit⟩⟩

theorem exact (hit : read plan relation claims = some s) :
    Satisfied plan relation claims ↔ ∃ ys, Record.check s.plan ys = true := by
  obtain ⟨_,_,_,src,named,ok⟩ := read_iff.mp hit
  exact (pinned src named).trans (PublicReduce.exact ok)

private theorem file_iff :
    derived plan relation claims = .ok (s,some text) ↔
      read plan relation claims = some s ∧ s.render = some text := by
  constructor
  · intro result
    unfold derived at result
    split at result <;> try contradiction
    split at result
    · cases result
    split at result <;> try contradiction
    cases result
    exact ⟨by assumption,by assumption⟩
  · rintro ⟨hit,sent⟩
    simp [derived,hit,(render_ok sent).1,sent]
    rfl

theorem ready (hit : read plan relation claims = some s)
    (sent : s.render = some text) :
    prepare hash fuel mode plan relation claims = .ok (GoldVerifierInput.reader hash fuel mode text) := by
  rw [prepare,file_iff.mpr ⟨hit,sent⟩]
  rfl

theorem prepared (ok : prepare hash fuel mode plan relation claims = .ok reader) :
    ∃ s, read plan relation claims = some s ∧
      s.render = some (Compare.render s.plan) ∧
      TextRecord.decodePlan (Compare.render s.plan) = some s.plan ∧
      ∀ b, reader.run b = GoldCRTReader.verify hash fuel mode (Compare.render s.plan) b := by
  unfold prepare at ok
  cases result : derived plan relation claims with
  | error => rw [result] at ok; contradiction
  | ok pair =>
    obtain ⟨s,_|text⟩ := pair
    · rw [result] at ok; contradiction
    obtain ⟨hit,sent⟩ := file_iff.mp result
    obtain ⟨_,rfl,parsed,_⟩ := render_ok sent
    rw [result] at ok
    cases ok
    exact ⟨s,hit,sent,parsed,GoldVerifierInput.reader_eq _ _ _ _⟩

private theorem terminal_iff :
    derived plan relation claims = .ok (s,none) ↔
      read plan relation claims = some s ∧ s.plan.gates = [] := by
  constructor
  · intro result
    unfold derived at result
    split at result <;> try contradiction
    split at result
    · cases result
      exact ⟨by assumption,by assumption⟩
    · split at result <;> cases result
  · rintro ⟨hit,empty⟩
    simp [derived,hit,empty]
    rfl

theorem direct_result :
    compile plan relation claims values = .ok .direct ↔
      values = none ∧ ∃ s, read plan relation claims = some s ∧
        s.plan.gates = [] := by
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

-- With no residual equations, any unused slots can take zero.
theorem direct (ok : compile plan relation claims values = .ok .direct) :
    Satisfied plan relation claims := by
  obtain ⟨_,s,hit,none⟩ := direct_result.mp ok
  exact (exact hit).mpr ⟨_,PublicReduce.zero (reduced hit) none⟩

theorem direct_iff (hit : read plan relation claims = some s) (empty : s.plan.gates = []) :
    compile plan relation claims none = .ok .direct ↔ Satisfied plan relation claims :=
  ⟨direct,fun _ => direct_result.mpr ⟨rfl,s,hit,empty⟩⟩

theorem all_literal (hit : read plan relation claims = some s)
    (absent : s.plan.slots.any Option.isNone = false) :
    compile plan relation claims none = .ok .direct :=
  direct_result.mpr ⟨rfl,s,hit,PublicReduce.empty (reduced hit) absent⟩

variable {xs ys : List Nat}

theorem roundtrip (hit : read plan relation claims = some s) :
    s.project xs = some ys ↔ s.restore ys = some xs := by
  simp only [Statement.project,Statement.restore,Option.bind_eq_bind,Option.bind_eq_some_iff]
  apply exists_congr
  intro mid
  rw [PublicValues.roundtrip (linked hit).1,
    PublicValues.roundtrip (PublicReduce.valid (reduced hit)),and_comm]

theorem restored (hit : read plan relation claims = some s) :
    Record.check s.plan ys = true ↔ ∃ xs, s.restore ys = some xs ∧
      Record.check s.base xs = true ∧
      ∃ ws, Record.prepare s.base xs = some ws ∧ PublicValues.Matches s.pins ws := by
  constructor
  · intro pass
    obtain ⟨mid,got,good⟩ := (PublicReduce.check_iff (reduced hit)).mp pass
    obtain ⟨xs,back,ok⟩ := (PublicValues.check_iff (linked hit).1).mp good
    exact ⟨xs,Option.bind_eq_some_iff.mpr ⟨mid,got,back⟩,ok⟩
  · rintro ⟨xs,back,_⟩
    obtain ⟨mid,_,proj⟩ := Option.bind_eq_some_iff.mp ((roundtrip hit).mpr back)
    exact ((PublicReduce.project_iff (reduced hit)).mp proj).2

-- The projection preserves the entire physical vector, including
-- results of original gates that now have only public arguments.
theorem projected (hit : read plan relation claims = some s) (out : s.project xs = some ys) :
    ys.length + s.more.length + s.pins.length = xs.length ∧
    ∃ ws, Record.prepare s.base xs = some ws ∧ Record.prepare s.plan ys = some ws := by
  obtain ⟨mid,left,right⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨n,ws,base,first⟩ := PublicValues.projected (linked hit).1 left
  obtain ⟨m,v,second,last⟩ := PublicValues.projected (PublicReduce.valid (reduced hit)) right
  obtain rfl := Option.some.inj (first.symm.trans second)
  obtain ⟨w,b,range,_⟩ := Record.check_iff.mp ((PublicReduce.project_iff (reduced hit)).mp right).2
  have same := (Record.prepare_iff.mp last).1.unique b
  exact ⟨by omega,_,base,by rw [same];exact Record.prepare_iff.mpr ⟨b,range⟩⟩

theorem project_iff (hit : read plan relation claims = some s) :
    s.project xs = some ys ↔ s.restore ys = some xs ∧ Record.check s.plan ys = true := by
  refine ⟨fun h => ⟨(roundtrip hit).mp h,?_⟩,fun h => (roundtrip hit).mpr h.1⟩
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp h
  exact ((PublicReduce.project_iff (reduced hit)).mp last).2

theorem project_some (hit : read plan relation claims = some s) :
    (s.project xs).isSome = true ↔ Record.check s.base xs = true ∧
      ∃ ws, Record.prepare s.base xs = some ws ∧ PublicValues.Matches s.pins ws := by
  rw [← PublicValues.project_some (linked hit).1,Statement.project]
  cases found : PublicValues.project s.base s.pins xs with
  | none => rfl
  | some mid =>
    exact ⟨fun _ => rfl,fun _ => ((PublicReduce.project_some (reduced hit)).mpr
      ((PublicValues.project_iff (linked hit).1).mp found).2)⟩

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
    (sent : s.render = some text) :
    compile plan relation claims none = .ok (.files text.toUTF8 none) := by
  rw [compile,file_iff.mpr ⟨hit,sent⟩]
  rfl

theorem compile_iff (hit : read plan relation claims = some s)
    (sent : s.render = some text) {v out} :
    compile plan relation claims (some v) = .ok (.files text.toUTF8 (some out)) ↔
    ∃ original xs ys, GoldWriterInput.parse plan v = .ok (original,xs) ∧
      s.project xs = some ys ∧ out = GoldValues.encode ys := by
  rw [compile,file_iff.mpr ⟨hit,sent⟩]
  cases parse : GoldWriterInput.parse plan v with
  | error => simp [convert,parse,bind,Except.bind]
  | ok result =>
    obtain ⟨t,xs⟩ := result
    cases got : s.project xs <;>
      simp [convert,parse,got,bind,Except.bind,pure,Except.pure,throw,and_assoc,eq_comm]

theorem compiled (hit : read plan relation claims = some s)
    (sent : s.render = some text) {v out}
    (output : compile plan relation claims (some v) = .ok (.files text.toUTF8 (some out))) :
    ∃ ys, Record.check s.plan ys = true ∧ out = GoldValues.encode ys := by
  obtain ⟨_,_,ys,_,proj,rfl⟩ := (compile_iff hit sent).mp output
  exact ⟨ys,((project_iff hit).mp proj).2,rfl⟩

theorem realize (hit : read plan relation claims = some s)
    (sent : s.render = some text) {ys}
    (checked : Record.check s.plan ys = true) :
    ∃ values, compile plan relation claims (some values) =
      .ok (.files text.toUTF8 (some (GoldValues.encode ys))) := by
  obtain ⟨_,_,t,_,got,a⟩ := linked hit
  obtain ⟨xs,restored,yes,_⟩ := (restored hit).mp checked
  have parsed := GoldValues.accepted (decoded got).2.1.1 (decoded got).2.1.2 a.parsed yes
  exact ⟨_,(compile_iff hit sent).mpr ⟨t,xs,ys,parsed,(roundtrip hit).mpr restored,rfl⟩⟩

-- A successful export is the same plan the verifier will derive.
-- The second artifact exists exactly when a full record was supplied.
theorem files {out : ByteArray} {record : Option ByteArray}
    (ok : compile plan relation claims values = .ok (.files out record)) :
    ∃ s text, read plan relation claims = some s ∧ s.render = some text ∧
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
        cases sent : s.project xs <;>
          simp [convert,parsed,sent,bind,Except.bind,pure,Except.pure,throw] at ok
        rw [← ok.1,← ok.2]
        exact ⟨rfl,rfl⟩

#print axioms linked
#print axioms complete
#print axioms all_literal
#print axioms restored
#print axioms projected
#print axioms project_some
#print axioms exact
#print axioms prepared
#print axioms direct_iff
#print axioms compile_iff
#print axioms compiled
#print axioms realize
#print axioms files
end No.PublicStatement

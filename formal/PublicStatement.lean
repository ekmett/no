import PublicReduce
import PublicNames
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
open PublicValues (Case Pins)
open PublicExtend (Op)

structure Statement where
  base : Plan
  ops : List Op  -- additional arithmetic required only for publication
  pins : Pins  -- argument and local slots selected by the case
  more : Pins  -- values inferred from the public equations

def Statement.expanded (s : Statement) := PublicExtend.plan s.base s.ops
def Statement.literal (s : Statement) := PublicValues.specialize s.expanded s.pins
def Statement.plan (s : Statement) := PublicReduce.plan s.literal s.more
def Statement.render (s : Statement) := PublicReduce.render s.literal s.more

-- Compute the added cells from the checked original assignment before
-- projecting. Restore both sets of pins before taking the original prefix.
def Statement.project (s : Statement) (xs : List Nat) : Option (List Nat) := do
  let extra ← PublicExtend.project s.base s.ops xs
  let mid ← PublicValues.project s.expanded s.pins extra
  PublicValues.project s.literal s.more mid

def Statement.restore (s : Statement) (ys : List Nat) : Option (List Nat) := do
  let mid ← PublicValues.restore s.literal s.more ys
  let extra ← PublicValues.restore s.expanded s.pins mid
  PublicExtend.restore s.base s.ops extra

-- With any public name present, even an empty positional list is
-- fixed by the source. Only an entirely unmarked query allows a subset.
def required (marks : List Nat) (defs : PublicNames.Definitions) (c : Case) :=
  if defs.isEmpty then QueryMarks.required marks c.shown
  else decide ((c.shown.map Prod.fst).Perm marks)

theorem required_iff {marks : List Nat} {defs : PublicNames.Definitions} {c : Case} :
    required marks defs c = true ↔
      (marks = [] ∧ defs = []) ∨ (c.shown.map Prod.fst).Perm marks := by
  cases defs <;> simp [required,QueryMarks.required_iff]

def select (q : Query) (text : String) (c : Case) : Option (Plan × List Op × Pins) := do
  match q with
  | .natural source =>
    let (d,marks,defs) ← SourceText.namedProblemWith source text []
    guard (Source.certified d.query d.plan d.formula)
    guard (required marks defs c)
    let (ops,pins) ← PublicNames.translate d defs c.shown c.named
    guard (PublicValues.Valid (PublicExtend.plan d.plan ops) pins)
    return ⟨d.plan,ops,pins⟩
  | .signed width source =>
    let d ← SignedAir.read width source text
    guard c.named.isEmpty
    guard (QueryMarks.required d.call.publicPositions c.shown)
    return ⟨SignedRetained.original d,[],← PublicSigned.translate d c.shown⟩

variable (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)

def inputs : Option (Query × String) := do
  let some q ← GoldVerifierInput.query (some relation) | failure
  let text ← GoldVerifierInput.decode plan
  return (q,text)

def decode : Option (Query × String × Case) := do
  let (q,text) ← inputs plan relation
  let line ← GoldVerifierInput.decode claims
  return (q,text,← PublicValues.parseCase line)

def read : Option Statement := do
  let (q,text,shown) ← decode plan relation claims
  let (base,ops,pins) ← select q text shown
  let more ← PublicReduce.reduce (PublicValues.specialize (PublicExtend.plan base ops) pins)
  return ⟨base,ops,pins,more⟩

def Holds (q : Query) (text : String) (c : Case) : Prop :=
  match q with
  | .natural src => ∃ d defs, GoldRelation.Agrees src text d ∧ SourceText.named src = some defs ∧
      PublicNames.Satisfied d defs c.shown c.named
  | .signed width src => ∃ d, SignedAir.Agrees width src text d ∧
      PublicSigned.Satisfied d c.shown

-- Match each marked position or name, even when another spelling
-- would select the same physical wire.
def Declared (q : Query) (text : String) (c : Case) : Prop :=
  match q with
  | .natural src => ∃ d marks defs, SourceText.namedProblemWith src text [] = some (d,marks,defs) ∧
      ((marks = [] ∧ defs = []) ∨ (c.shown.map Prod.fst).Perm marks) ∧
      (c.named.map Prod.fst).Perm (defs.map Prod.fst)
  | .signed width src => ∃ d, SignedAir.read width src text = some d ∧ c.named = [] ∧
      (d.call.publicPositions = [] ∨ (c.shown.map Prod.fst).Perm d.call.publicPositions)

def Satisfied : Prop :=
  ∃ q text shown, decode plan relation claims = some (q,text,shown) ∧
    Holds q text shown ∧ Declared q text shown

inductive Output where
  | direct
  | files (plan : ByteArray) (record : Option ByteArray)

private def derived : Except String (Statement × Option String) := do
  let some s := read plan relation claims
    | throw "expected a matching bounded plan and consistent claims on distinct slots covering every mark (names require a natural query)"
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

-- Lower only the residual text. Selection, specialization and the direct
-- case remain independent of the arithmetic reader.
def prepareWith (receive : String → Read)
    (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray) : Except String Read := do
  let (_,out) ← derived plan relation claims
  let some text := out
    | throw "no equations remain, run --specialize without output paths for an exact check"
  return receive text

def prepare (hash : NativeFri.Suite) (fuel : Nat) (mode : GoldProtocol.Mode)
    (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray) : Except String Read :=
  prepareWith (GoldVerifierInput.reader hash fuel mode) plan relation claims

variable {plan relation claims} {s : Statement} {q : Query} {text : String}
    {shown : Case} {hash : NativeFri.Suite} {fuel : Nat} {mode : GoldProtocol.Mode}
    {reader : Read} {values : Option ByteArray}

theorem selected {base ops pins} (ok : select q text shown = some (base,ops,pins)) :
    GoldClaim.Matches q text base ∧ PublicValues.Valid (PublicExtend.plan base ops) pins ∧
      PublicExtend.Valid base ops ∧
      (Holds q text shown ↔ ∃ ys,
        Record.check (PublicValues.specialize (PublicExtend.plan base ops) pins) ys = true) := by
  cases q with
  | natural src =>
    simp [select,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨d,marks,defs,read,cert,_,ops,pins,translated,valid,rfl,rfl,rfl⟩ := ok
    obtain ⟨parsed,names⟩ := SourceText.namedProblemWith_iff.mp read
    have a : GoldRelation.Agrees src text d := ⟨(SourceText.markedProblemWith_iff.mp parsed).1,cert⟩
    refine ⟨⟨a.shape.1,d,a⟩,valid,PublicNames.wellFormed translated,?_⟩
    refine Iff.trans ?_ (PublicNames.satisfied_iff a translated valid)
    constructor
    · rintro ⟨e,other,h,spelling,sat⟩
      obtain rfl := Option.some.inj (spelling.symm.trans names)
      exact Option.some.inj (h.read.symm.trans a.read) ▸ sat
    · exact fun sat => ⟨d,defs,a,names,sat⟩
  | signed width src =>
    simp [select,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨d,read,_,_,pins,translated,rfl,rfl,rfl⟩ := ok
    have a := SignedAir.read_iff.mp read
    rw [PublicExtend.plan_nil]
    refine ⟨⟨a.decoded,d,a⟩,(PublicSigned.translate_iff.mp translated).2,PublicExtend.valid_nil _,?_⟩
    refine Iff.trans ?_ (PublicSigned.satisfied_iff a translated)
    constructor
    · rintro ⟨e,h,sat⟩
      exact Option.some.inj (h.parsed.symm.trans a.parsed) ▸ sat
    · exact fun sat => ⟨d,a,sat⟩

theorem marks_select {base ops pins} (ok : select q text shown = some (base,ops,pins)) :
    Declared q text shown := by
  cases q with
  | natural src =>
    obtain ⟨⟨d,marks,defs⟩,src,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,translated,_⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨d,marks,defs,src,required_iff.mp (by simpa [guard] using hit),
      PublicNames.covered translated⟩
  | signed width src =>
    obtain ⟨d,src,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,empty,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨d,src,by simpa [guard] using empty,
      QueryMarks.required_iff.mp (by simpa [guard] using hit)⟩

theorem read_iff :
    read plan relation claims = some s ↔
      ∃ q text shown, decode plan relation claims = some (q,text,shown) ∧
        select q text shown = some (s.base,s.ops,s.pins) ∧ PublicReduce.reduce s.literal = some s.more := by
  constructor
  · intro hit
    obtain ⟨⟨q,t,cs⟩,src,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨base,ops,pins⟩,named,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨more,ok,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact ⟨q,t,cs,src,named,ok⟩
  · rintro ⟨q,t,cs,src,named,ok⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,src,Option.bind_eq_some_iff.mpr
      ⟨_,named,Option.bind_eq_some_iff.mpr ⟨_,ok,rfl⟩⟩⟩

theorem marks (hit : read plan relation claims = some s) :
    ∃ q text shown, decode plan relation claims = some (q,text,shown) ∧ Declared q text shown := by
  obtain ⟨q,t,cs,src,named,_⟩ := read_iff.mp hit
  exact ⟨q,t,cs,src,marks_select named⟩

theorem linked (hit : read plan relation claims = some s) :
    PublicValues.Valid s.expanded s.pins ∧
    ∃ q text shown, decode plan relation claims = some (q,text,shown) ∧
      GoldClaim.Matches q text s.base := by
  obtain ⟨q,t,cs,src,named,_⟩ := read_iff.mp hit
  have good := selected named
  exact ⟨good.2.1,q,t,cs,src,good.1⟩

theorem extension (hit : read plan relation claims = some s) :
    PublicExtend.Valid s.base s.ops := by
  obtain ⟨_,_,_,_,named,_⟩ := read_iff.mp hit
  exact (selected named).2.2.1

theorem extension_scope (hit : read plan relation claims = some s) : PublicExtend.Scoped s.expanded := by
  obtain ⟨_,_,_,_,_,source⟩ := linked hit
  exact PublicExtend.scope (extension hit) (TextRecord.decoded_scope source.parsed)

theorem reduced (hit : read plan relation claims = some s) :
    PublicReduce.reduce s.literal = some s.more := by
  obtain ⟨_,_,_,_,_,ok⟩ := read_iff.mp hit
  exact ok

theorem render_ok (sent : s.render = some text) :
    s.plan.gates ≠ [] ∧ text = Compare.render s.plan ∧
      TextRecord.decodePlan text = some s.plan ∧ Compare.supported s.plan = true :=
  PublicReduce.render_ok sent

private theorem pinned {base ops pins}
    (got : decode plan relation claims = some (q,text,shown))
    (named : select q text shown = some (base,ops,pins)) :
    Satisfied plan relation claims ↔
      ∃ ys, Record.check (PublicValues.specialize (PublicExtend.plan base ops) pins) ys = true := by
  rw [← (selected named).2.2.2]
  constructor
  · rintro ⟨_,_,_,found,sat,_⟩
    rw [got] at found
    cases found
    exact sat
  · exact fun sat => ⟨q,text,shown,got,sat,marks_select named⟩

-- Once the public arguments are well-formed, propagation and the closed
-- gate checks cannot reject a satisfiable case.
theorem complete {base ops pins}
    (got : decode plan relation claims = some (q,text,shown))
    (named : select q text shown = some (base,ops,pins))
    (yes : Satisfied plan relation claims) : ∃ s, read plan relation claims = some s := by
  obtain ⟨_,ok⟩ := (pinned got named).mp yes
  obtain ⟨more,hit⟩ := PublicReduce.complete ok
  exact ⟨⟨base,ops,pins,more⟩,read_iff.mpr ⟨q,text,shown,got,named,hit⟩⟩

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

theorem prepareWith_iff {receive : String → Read} :
    prepareWith receive plan relation claims = .ok reader ↔
      ∃ s text, read plan relation claims = some s ∧ s.render = some text ∧ reader = receive text := by
  constructor
  · intro ok
    unfold prepareWith at ok
    cases result : derived plan relation claims with
    | error => rw [result] at ok; contradiction
    | ok pair =>
      obtain ⟨s,_|text⟩ := pair
      · rw [result] at ok; contradiction
      obtain ⟨hit,sent⟩ := file_iff.mp result
      rw [result] at ok
      cases ok
      exact ⟨s,text,hit,sent,rfl⟩
  · rintro ⟨s,text,hit,sent,rfl⟩
    rw [prepareWith,file_iff.mpr ⟨hit,sent⟩]
    rfl

theorem ready (hit : read plan relation claims = some s)
    (sent : s.render = some text) :
    prepare hash fuel mode plan relation claims = .ok (GoldVerifierInput.reader hash fuel mode text) :=
  prepareWith_iff.mpr ⟨s,text,hit,sent,rfl⟩

theorem prepared (ok : prepare hash fuel mode plan relation claims = .ok reader) :
    ∃ s, read plan relation claims = some s ∧
      s.render = some (Compare.render s.plan) ∧
      TextRecord.decodePlan (Compare.render s.plan) = some s.plan ∧
      ∀ b, reader.run b = GoldCRTReader.verify hash fuel mode (Compare.render s.plan) b := by
  obtain ⟨s,text,hit,sent,rfl⟩ := prepareWith_iff.mp ok
  obtain ⟨_,rfl,parsed,_⟩ := render_ok sent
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
  simp only [Statement.project,Statement.restore,Option.bind_eq_bind,Option.bind_eq_some_iff,
    PublicExtend.roundtrip (extension hit),PublicValues.roundtrip (linked hit).1,
    PublicValues.roundtrip (PublicReduce.valid (reduced hit))]
  constructor
  · rintro ⟨extra,back,mid,restore,pins⟩
    exact ⟨mid,pins,extra,restore,back⟩
  · rintro ⟨mid,pins,extra,restore,back⟩
    exact ⟨extra,back,mid,restore,pins⟩

theorem project_iff (hit : read plan relation claims = some s) :
    s.project xs = some ys ↔ s.restore ys = some xs ∧ Record.check s.plan ys = true := by
  refine ⟨fun h => ⟨(roundtrip hit).mp h,?_⟩,fun h => (roundtrip hit).mpr h.1⟩
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp h
  exact ((PublicReduce.project_iff (reduced hit)).mp last).2

-- Restore every public wire, including computed cells in the added
-- suffix. The prefix is exactly the checked original assignment.
theorem restored (hit : read plan relation claims = some s) :
    Record.check s.plan ys = true ↔ ∃ xs, s.restore ys = some xs ∧
      Record.check s.base xs = true ∧
      ∃ ws, Record.prepare s.base xs = some (ws.take s.base.slots.length) ∧
        Record.prepare s.plan ys = some ws ∧ PublicValues.Matches s.pins ws := by
  constructor
  · intro pass
    obtain ⟨mid,got,good⟩ := (PublicReduce.check_iff (reduced hit)).mp pass
    obtain ⟨ext,back,full,ws,ready,agree⟩ := (PublicValues.check_iff (linked hit).1).mp good
    obtain ⟨original,checked⟩ := PublicExtend.prepared (extension hit) ready full
    have add := (PublicExtend.project_iff (extension hit)).mpr ⟨full,rfl⟩
    have undo := (PublicExtend.roundtrip (extension hit)).mp add
    refine ⟨_,Option.bind_eq_some_iff.mpr ⟨mid,got,Option.bind_eq_some_iff.mpr
      ⟨ext,back,undo⟩⟩,checked,ws,original,?_,agree⟩
    have first := (PublicValues.roundtrip (linked hit).1).mpr back
    have valid := PublicReduce.valid (reduced hit)
    have last := (PublicValues.roundtrip valid).mpr got
    obtain ⟨_,u,base,pinned⟩ := PublicValues.projected (linked hit).1 first
    obtain ⟨_,v,more,reduced⟩ := PublicValues.projected valid last
    obtain rfl := Option.some.inj (ready.symm.trans base)
    obtain rfl := Option.some.inj (pinned.symm.trans more)
    obtain ⟨w,b,range,_⟩ := Record.check_iff.mp pass
    have same := (Record.prepare_iff.mp reduced).1.unique b
    rw [same]
    exact Record.prepare_iff.mpr ⟨b,range⟩
  · rintro ⟨_,back,_⟩
    exact ((project_iff hit).mp ((roundtrip hit).mpr back)).2

theorem projected (hit : read plan relation claims = some s) (out : s.project xs = some ys) :
    ys.length + s.more.length + s.pins.length = s.expanded.slots.count none ∧
    ∃ ws, Record.prepare s.base xs = some (ws.take s.base.slots.length) ∧
      Record.prepare s.plan ys = some ws := by
  obtain ⟨back,checked⟩ := (project_iff hit).mp out
  obtain ⟨_,undo,_,ws,base,ready,_⟩ := (restored hit).mp checked
  obtain rfl := Option.some.inj (back.symm.trans undo)
  refine ⟨?_,ws,base,ready⟩
  rw [Compare.count (Record.prepare_iff.mp ready).1]
  change (PublicValues.specialize s.literal s.more).slots.count none + _ + _ = _
  rw [PublicValues.count (PublicReduce.valid (reduced hit))]
  exact PublicValues.count (linked hit).1

-- Only added variable slots consume record entries. A literal in the
-- publication suffix, like an original literal, costs no input.
theorem record_length (hit : read plan relation claims = some s) (out : s.project xs = some ys) :
    ys.length + s.more.length + s.pins.length =
      xs.length + (s.ops.map Op.slot).count none := by
  obtain ⟨n,_,ready,_⟩ := projected hit out
  rw [n,Compare.count (Record.prepare_iff.mp ready).1]
  exact List.count_append

theorem project_some (hit : read plan relation claims = some s) :
    (s.project xs).isSome = true ↔ ∃ ext, PublicExtend.project s.base s.ops xs = some ext ∧
      (PublicValues.project s.expanded s.pins ext).isSome = true := by
  simp only [Statement.project,Option.bind_eq_bind,Option.isSome_iff_exists,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,ext,ok,mid,proj,_⟩
    exact ⟨ext,ok,mid,proj⟩
  · rintro ⟨ext,ok,mid,proj⟩
    have yes := ((PublicValues.project_iff (linked hit).1).mp proj).2
    obtain ⟨ys,last⟩ :=
      Option.isSome_iff_exists.mp ((PublicReduce.project_some (reduced hit)).mpr yes)
    exact ⟨ys,ext,ok,mid,proj,last⟩

theorem inputs_iff :
    inputs plan relation = some (q,text) ↔
    GoldVerifierInput.Decoded (some relation) (some q) ∧ GoldVerifierInput.Bounded plan text := by
  rw [← GoldVerifierInput.query_iff,← GoldVerifierInput.decode_iff]
  constructor
  · intro got
    obtain ⟨_|a,source,rest⟩ := Option.bind_eq_some_iff.mp got
    · contradiction
    obtain ⟨t,read,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    exact ⟨source,read⟩
  · rintro ⟨src,plan⟩
    simp [inputs,src,plan]

theorem decoded (got : decode plan relation claims = some (q,text,shown)) :
    GoldVerifierInput.Decoded (some relation) (some q) ∧ GoldVerifierInput.Bounded plan text ∧
      ∃ line, GoldVerifierInput.Bounded claims line ∧ PublicValues.parseCase line = some shown := by
  obtain ⟨⟨a,t⟩,src,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨line,caseFile,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,fields,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨source,base⟩ := inputs_iff.mp src
  exact ⟨source,base,line,GoldVerifierInput.decode_iff.mp caseFile,fields⟩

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

#print axioms marks
#print axioms inputs_iff
#print axioms linked
#print axioms complete
#print axioms all_literal
#print axioms restored
#print axioms projected
#print axioms record_length
#print axioms project_some
#print axioms exact
#print axioms prepareWith_iff
#print axioms prepared
#print axioms direct_iff
#print axioms compile_iff
#print axioms compiled
#print axioms realize
#print axioms files
end No.PublicStatement

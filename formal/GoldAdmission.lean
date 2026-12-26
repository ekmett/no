import GoldVerifierInput
import GoldValues
import LimbCompiler

/- Choose exactly one arithmetic statement from the public plan and
   mode. Proofs and assignments cannot request a different route. -/
namespace No.GoldAdmission
set_option autoImplicit false
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldVerifierInput (Read Relation)
open Encoding (Bytes)
open Record (Plan)

-- Apply the original padded writer's structural checks on both sides.
def fits (p : Plan) :=
  Compare.supported p && decide (ProtectedPrefix.rows p ≤ 2^15 ∧ GoldRequest.scalarBytes p + 2048 < 2^18)

structure Route (mode : Mode) (source : String) where
  original : Plan
  parsed : TextRecord.decodePlan source = some original
  plan : Plan
  text : String
  decoded : TextRecord.decodePlan text = some plan
  encode : List Nat → Option (List Nat)
  lowered : Bool
  policy : (lowered = false ∧ (mode = .plain ∨ GoldTrial.cap original = 0) ∧
      plan = original ∧ text = source ∧ encode = some) ∨
    (lowered = true ∧ mode = .padded ∧ 0 < GoldTrial.cap original ∧ fits original ∧
      ∃ t : LimbCompiler.Target source original, plan = t.plan ∧
        text = Compare.render t.plan ∧ encode = t.encode)
  admittedAt : mode = .padded → fits plan ∧ GoldTrial.cap plan = 0

def native (mode : Mode) (source : String) (p : Plan)
    (parsed : TextRecord.decodePlan source = some p)
    (admit : mode = .padded → fits p ∧ GoldTrial.cap p = 0) : Route mode source :=
  ⟨p,parsed,p,source,parsed,some,false,.inl ⟨rfl,by
    cases mode with
    | plain => exact .inl rfl
    | padded => exact .inr (admit rfl).2,rfl,rfl,rfl⟩,admit⟩

def select (mode : Mode) (source : String) : Option (Route mode source) := do
  let ⟨p,parsed⟩ ← (TextRecord.decodePlan source).attach
  match mode with
  | .plain => return native .plain source p parsed (by intro h; contradiction)
  | .padded =>
    if fit : fits p then
      if free : GoldTrial.cap p = 0 then
        return native .padded source p parsed (fun _ => ⟨fit,free⟩)
      else
        let t ← LimbCompiler.lower source p
        let text := Compare.render t.plan
        if ready : TextRecord.decodePlan text = some t.plan ∧ fits t.plan ∧ GoldTrial.cap t.plan = 0 then
          return ⟨p,parsed,t.plan,text,ready.1,t.encode,true,
            .inr ⟨rfl,rfl,Nat.pos_of_ne_zero free,fit,t,rfl,rfl,rfl⟩,fun _ => ready.2⟩
    failure

variable {mode : Mode} {text : String} {r : Route mode text}

def prepareReader (hash : Suite) (fuel : Nat) (mode : Mode) (text : String) : Read :=
  match select mode text with
  | none => .done false
  | some r => GoldVerifierInput.reader hash fuel mode r.text

theorem reader_eq (selected : select mode text = some r)
    (hash : Suite) (fuel : Nat) (b : Bytes) :
    (prepareReader hash fuel mode text).run b = GoldCRTReader.verify hash fuel mode r.text b := by
  rw [prepareReader,selected]
  exact GoldVerifierInput.reader_eq ..

theorem reader_none (absent : select mode text = none)
    (hash : Suite) (fuel : Nat) (b : Bytes) :
    (prepareReader hash fuel mode text).run b = false := by
  rw [prepareReader,absent]; rfl

-- The extra public suffix commits to the original input spelling.
-- For unchanged routes the existing byte reader remains authoritative.
def routeBytes (mode : Mode) (plan : ByteArray) (source : String) :
    Option (Route mode source) := do
  let r ← select mode source
  guard (r.lowered = false ∨ source.toUTF8 = plan)
  return r

def prepareVerifier (hash : Suite) (fuel : Nat) (mode : Mode) (plan : ByteArray)
    (rel : Option (Relation ByteArray)) : Except String Read :=
  match GoldVerifierInput.decode plan, GoldVerifierInput.query rel with
  | none, _ => .error "invalid or oversized UTF-8 plan"
  | _, none => .error "invalid or oversized UTF-8 source"
  | some source, some q =>
    if GoldVerifierInput.sourceCheck source q then
      match routeBytes mode plan source with
      | none => .ok (.done false)
      | some r => .ok (GoldVerifierInput.reader hash fuel mode r.text)
    else .error "expected an unmarked source matching the plan (use --public CASE for marked queries)"

def verify (hash : Suite) (fuel : Nat) (mode : Mode) (plan : ByteArray)
    (rel : Option (Relation ByteArray)) (proof : ByteArray) : Bool :=
  match prepareVerifier hash fuel mode plan rel with
  | .error _ => false
  | .ok reader => reader.run proof.data.toList

def write (r : Route mode text) (hash : Suite) (fuel : Nat) (plan values : ByteArray) :
    Except String GoldWriterInput.Job :=
  if r.lowered then do
    let (_,xs) ← GoldWriterInput.parse plan values
    unless Record.check r.original xs do throw "invalid original assignment"
    let some ys := r.encode xs | throw "invalid limb assignment"
    unless Record.check r.plan ys do throw "invalid lowered assignment"
    GoldWriterInput.prepare hash fuel mode r.text.toUTF8 (GoldValues.encode ys)
  else GoldWriterInput.prepare hash fuel mode plan values

def prepareWriter (hash : Suite) (fuel : Nat) (mode : Mode) (plan values : ByteArray) :
    Except String GoldWriterInput.Job :=
  match GoldVerifierInput.decode plan with
  | none => .error "invalid or oversized UTF-8 plan"
  | some source =>
    match routeBytes mode plan source with
    | none => .error "invalid or unsupported Goldilocks plan"
    | some r => write r hash fuel plan values

def issue (hash : Suite) (mode : Mode) (plan values : ByteArray) (tape : Bytes) :=
  (prepareWriter hash 256 mode plan values).toOption.bind fun job => GoldWriterInput.run job tape

#print axioms reader_eq
#print axioms reader_none
end No.GoldAdmission

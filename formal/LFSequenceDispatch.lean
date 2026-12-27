import LFSequencePayloadRead
import RetainedBound
import CompareWidths
import LimbCompiler

/- Select a public comparison plan before reading any proof or
   assignment. Retain the ordinary compiler as a lazy continuation of
   the same parse, only when no comparison plan can be published. -/
namespace No.LFSequencePlan.Dispatch
set_option autoImplicit false
open LFRelative.Sequence (Schedule)
open Explicit (Raw)
open ChoiceRelation.Payload (Tape build)
variable {source path code : String} {sch : Schedule}

-- For this width the original size limits already follow from support.
-- In the positive-cap case check the actual lowered bytes as well.
def supported (text : String) (p : Record.Plan) : Bool :=
  decide (p.width ≤ 256) && Compare.supported p &&
    (RetainedBound.cap (Compare.compile p) (CompareWidths.profile p) == 0 ||
      (LimbCompiler.lower text p).any fun t => decide (TextRecord.decodePlan t.rendered = some t.plan))

set_option genInjectivity false in
structure Comparison (source path : String) where
  code : String
  loaded : Literate.source path source = .ok code
  s : Schedule
  parsed : LFRelative.Sequence.parse code = some s
  spec : Payload.Layout s
  generated : Payload.layout s = some spec
  block : Tape
  built : build spec.spec (LFRelative.Tagged.frameData 15 source path) = some block
  text : String
  rendered : text = Compare.render block.plan
  decoded : TextRecord.decodePlan text = some block.plan
  fits : supported text block.plan

def offer (loaded : Literate.source path source = .ok code)
    (parsed : LFRelative.Sequence.parseAny code = some sch) : Option (Comparison source path) := do
  guard (source.utf8ByteSize ≤ 262144 ∧ (source.utf8ByteSize+30)/31 + 2 ≤ 4096)
  if many : sch.multiple then
    let ⟨p,layout⟩ ← (Payload.layout sch).attach
    let ⟨b,built⟩ ← (build p.spec (LFRelative.Tagged.frameData 15 source path)).attach
    let text := Compare.render b.plan
    if ok : TextRecord.decodePlan text = some b.plan ∧ supported text b.plan then
      return ⟨code,loaded,sch,Option.filter_eq_some_iff.mpr ⟨parsed,many⟩,p,layout,b,built,
        text,rfl,ok.1,ok.2⟩
  failure

def inspect (source path : String) : Option (Comparison source path) × (Unit → LFSequencePlan.File source path) :=
  let input := header source path
  (input.bind (fun h => offer h.loaded h.parsed),fun _ => chooseAt input)

set_option genInjectivity false in
inductive Selected (source path : String) where
  | finite (t : Target source path) (prior : (inspect source path).1 = none)
  | payload (t : Comparison source path) (active : (inspect source path).1 = some t)

inductive File (source path : String) where
  | prior (result : LFRelativeRoute.Inspection path source)
      (eq : LFRelativeRoute.inspect path source = result)
  | sequence (t : Option (Selected source path)) (reason : String → String)

def File.result : File source path → Option (Option (Selected source path))
  | .prior .. => none
  | .sequence t _ => some t

def File.diagnostic (fallback : String) : File source path → String
  | .prior .. => fallback
  | .sequence _ reason => reason fallback

def chooseFile (source path : String) : File source path :=
  let data := inspect source path
  match hit : data.1 with
  | some p => .sequence (some (.payload p hit)) id
  | none =>
    match data.2 () with
    | .prior r h => .prior r h
    | f@(.sequence t) =>
      .sequence (t.bind fun
        | .ready p => some (.finite p hit)
        | .incomplete _ => none) (fun msg => f.diagnostic msg)

def select (source path : String) := (chooseFile source path).result
def target (source path : String) := (select source path).join

namespace Selected
variable (t : Selected source path)

def s : Schedule := match t with
  | .finite p _ => p.s
  | .payload p _ => p.s

def start : Nat := match t with
  | .finite p _ => p.problem.start
  | .payload p _ => p.spec.start

def text : String := match t with
  | .finite p _ => p.text
  | .payload p _ => p.text

def tape : Record.Plan := match t with
  | .finite p _ => p.tape
  | .payload p _ => p.block.plan

def solve : Except String (List Nat) := match t with
  | .finite p _ => p.solve
  | .payload p _ => do
    let a ← p.spec.proposal ((source.utf8ByteSize+30)/31 + 2)
    (p.block.encode a).elim (.error "invalid LF sequence comparison proposal") .ok

def project (dag : String) : Option (List Nat) := match t with
  | .finite p _ => p.project dag
  | .payload p _ => (p.spec.project dag).bind p.block.encode

def decodePair (ws : List Nat) : Option (List Raw × List Raw) := match t with
  | .finite p _ => p.decodePair ws
  | .payload p _ => do
    let cells ← Record.prepare p.block.plan ws
    p.spec.opening (p.block.decode (Record.values cells))

def decode (ws : List Nat) := (t.decodePair ws).map Prod.snd
def actuals (ws : List Nat) := (t.decodePair ws).map Prod.fst

def link (plan record : String) (dag : Option String) : Bool :=
  plan == t.text && (Boundary.record t.tape record).any fun ws =>
    match dag with
    | none => Record.check t.tape ws
    | some graph => t.project graph == some ws

#print axioms solve
#print axioms project
end Selected
#print axioms chooseFile
end No.LFSequencePlan.Dispatch

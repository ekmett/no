import LFRelativeJointFlow
import EventAssignment
import ModuleFrame

/- One chronological judgment over the supplied graph. Formation and
   type conversion run once under the checked prefixes. The integer
   problem accounts for every resulting LF usage flow. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Usage (Flow)

namespace Events
private abbrev Emit := StateT (Array String) Option

private def row (text : String) : Emit Nat := do
  let rows ← get
  guard (rows.size < 65536)
  set (rows.push (text ++ "\n"))
  return rows.size+1

-- Trace all occurrences, including erased subtrees. A non-linear
-- lambda adds no linear slot. Its exact grade stays in the LF graph.
private def visit : Flow → Emit Nat
  | .skip => row "skip"
  | .blocked => row "blocked"
  | .read i => row s!"read {i}"
  | .bind t => do row s!"bind 1 {← visit t}"
  | .erased t => do row s!"arg 0 {← visit t}"
  | .many t => do row s!"arg 2 {← visit t}"
  | .seq x y => do
    let a ← visit x
    let b ← visit y
    row s!"seq {a} {b}"
  | .alt x y => do
    let a ← visit x
    let b ← visit y
    row s!"alt {a} {b}"

private def output : List Root → List Flow → Emit Unit
  | [],[] => pure ()
  | r::rs,u::us => do
    let i ← visit u
    let _ ← row s!"root {r.ordinal+1} {r.goal+1} {r.value+1} {i}"
    output rs us
  | _,_ => failure

def render (roots : List Root) (us : List Flow) : Option String := do
  let (_,lines) ← (output roots us).run #[]
  let text := "NO-EVENTS-3\n" ++ String.join lines.toList
  guard (text.utf8ByteSize ≤ 4194304)
  return text

end Events

structure Reading (s : Schedule) (dag : String) where
  roots : List Root
  flows : List Flow
  left : Nat
  inspected : read s dag = some roots
  typed : derive s roots = .ok (flows,left)

def reading (s : Schedule) (dag : String) : Option (Reading s dag) := do
  let ⟨rs,examined⟩ ← (read s dag).attach
  match ok : derive s rs with
  | .ok (us,left) => return ⟨rs,us,left,examined,ok⟩
  | .error _ => failure

def validate (s : Schedule) (rows dag : String) : Bool :=
  match reading s dag with
  | none => false
  | some r => paid r.flows && Events.render r.roots r.flows == some rows

def frame (dag code : String) :=
  String.mk ("NO-LF-SEQUENCE-1\n".data ++ (ModuleFrame.field dag ++ ModuleFrame.field code))

-- Count original gates before allocation. A reusable argument has
-- its own zero checks even though it shares its child's result slots.
private def cost : Flow → Nat
  | .skip | .erased _ | .read _ => 2
  | .blocked => 1
  | .many x => 2 + cost x
  | .bind x => 3 + cost x
  | .seq x y => 2 + cost x + cost y
  | .alt x y => 4 + cost x + cost y

structure Derived (s : Schedule) (dag code : String) where
  reading : Reading s dag
  flow : Flow
  joined : flow = joint reading.flows
  tape : Record.Plan
  layout : tape = EventProof.compile (frame dag code) flow ∅

structure Target (s : Schedule) (dag code : String) where
  block : Derived s dag code
  text : String
  canonical : text = Compare.render block.tape
  decoded : TextRecord.decodePlan text = some block.tape

def target (s : Schedule) (dag code : String) :
    Option (Target s dag code) := do
  let r ← reading s dag
  guard (active r.flows)
  let flow := joint r.flows
  let n := max 1 (EventProof.powers flow)
  guard (n ≤ 256 ∧ 2 + cost flow ≤ 16384)
  let payload := frame dag code
  guard (1 + n + EventProof.cells flow + (payload.utf8ByteSize+30)/31 ≤ 4096)
  let tape := EventProof.compile payload flow ∅
  let text := Compare.render tape
  if ok : TextRecord.decodePlan text = some tape then
    return ⟨⟨r,flow,rfl,tape,rfl⟩,text,rfl,ok⟩
  failure

variable {s : Schedule} {dag code : String}

def Target.values (t : Target s dag code) (rows : String) : Option String := do
  guard (Events.render t.block.reading.roots t.block.reading.flows = some rows)
  let ws := EventProof.assignment t.block.flow
  guard (Record.check t.block.tape ws)
  let text := Compare.words ws ++ "\n"
  guard (Boundary.record t.block.tape text = some ws)
  return text

#print axioms Events.render
#print axioms target
#print axioms Target.values
end No.LFRelative.Sequence

namespace No.EventRoute
set_option autoImplicit false
open LFRelative.Sequence (target)

open Explicit (Raw)

-- A v2 family records an ordered list of natural and type parameters.
-- Its graph rebuilds every one as an anonymous arrow at a fixed grade.
def indexParameter (tag : String) (q : Kernel.Grade) (a : Raw) : Bool :=
  tag == "arrow" && ((q == .many && a == .nat) || (q == .zero && a == .universe))

theorem indexParameter_iff (tag : String) (q : Kernel.Grade) (a : Raw)
    (i : Nat) (ps : List EventText.Parameter) :
    indexParameter tag q a ↔ tag = "arrow" ∧ ∃ p,
      Raw.pi q a (EventText.dataFamily i ps []).kind =
        (EventText.dataFamily i (p::ps) []).kind := by
  simp only [indexParameter,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨.nat,rfl⟩
    · exact ⟨.ty,rfl⟩
  · rintro ⟨p,eq⟩
    cases p with
    | nat =>
      change Raw.pi q a _ = .pi .many .nat _ at eq
      cases eq
      exact .inl ⟨rfl,rfl⟩
    | ty =>
      change Raw.pi q a _ = .pi .zero .universe _ at eq
      cases eq
      exact .inr ⟨rfl,rfl⟩

#print axioms indexParameter_iff

-- Read the product tags in their original preorder. The second flag
-- distinguishes kinds ending in type, including motive parameters.
-- Each domain and codomain is visited once.
private def roles : Raw → List String → Option (Bool × Bool × List String)
  | .pi q a b, tag::ts => do
    let (left,kind,ts) ← roles a ts
    let (right,result,ts) ← roles b ts
    let hidden := tag == "implicit" && !(q == .zero && a == .nat)
    let callback := tag == "pi" && q == .zero && (a matches .pi ..)
    let family := result && !indexParameter tag q a
    return (left || right || family || (!kind && (hidden || callback)),result,ts)
  | .pi .., [] => none
  | .app f x,ts => do
    let (left,_,ts) ← roles f ts
    let (right,_,ts) ← roles x ts
    return (left || right,false,ts)
  | .lam x,ts => do
    let (nested,_,ts) ← roles x ts
    return (nested,false,ts)
  | x,ts => some (false,x == .universe,ts)

private def linked (d : LFRelative.Entry) :=
  (roles d.ty d.binders).any fun (required,_,rest) => required && rest.isEmpty

-- A single checked source can require a product unavailable
-- in the index grammar, even in a declaration unused by the proof.
def select (code : String) :=
  (LFRelative.Sequence.parseAny code).filter fun s => s.multiple || s.decls.any linked

theorem selected {code : String} {s : LFRelative.Sequence.Schedule}
    (h : select code = some s) : LFRelative.Sequence.parseAny code = some s :=
  (Option.filter_eq_some_iff.mp h).1

theorem multiple {code : String} {s : LFRelative.Sequence.Schedule}
    (h : LFRelative.Sequence.parse code = some s) : select code = some s := by
  obtain ⟨ok,many⟩ := Option.filter_eq_some_iff.mp h
  exact Option.filter_eq_some_iff.mpr ⟨ok,by simp [many]⟩

#print axioms selected
#print axioms multiple

-- Only the public source selects an interpretation. In particular
-- there is no retry on a different graph, row format or assignment.
def stage (dag code : String) : Option (String × (String → Option String)) :=
  match select code with
  | none => EventProof.stage dag code
  | some s => (target s dag code).map fun t => (t.text,t.values)

def planText (dag code : String) := (stage dag code).map Prod.fst

def valuesText (rows dag code : String) := (stage dag code).bind fun t => t.2 rows

def validate (rows dag code : String) :=
  match select code with
  | none => IndexEvents.validate rows dag code
  | some s => LFRelative.Sequence.validate s rows dag

def linkText (dag code text record : String) :=
  match select code with
  | none => EventProof.linkText dag code text record
  | some s =>
    let result : Option Bool := do
      let t ← target s dag code
      guard (text = t.text)
      return Record.check t.block.tape (← Boundary.record t.block.tape record)
    result == some true

theorem stage_plan (dag code : String) : (stage dag code).map Prod.fst = planText dag code := rfl
theorem stage_values (dag code rows : String) :
    (stage dag code).bind (fun t => t.2 rows) = valuesText rows dag code := rfl

variable {dag code rows text record : String}

theorem stage_single (h : select code = none) :
    stage dag code = EventProof.stage dag code := by simp [stage,h]

theorem single (h : select code = none) :
    planText dag code = EventProof.planText dag code ∧
    valuesText rows dag code = EventProof.valuesText rows dag code ∧
    validate rows dag code = IndexEvents.validate rows dag code ∧
    linkText dag code text record = EventProof.linkText dag code text record := by
  simp [planText,valuesText,stage_single h,EventProof.stage_plan,EventProof.stage_values,
    validate,linkText,h]

#print axioms stage
#print axioms single
end No.EventRoute

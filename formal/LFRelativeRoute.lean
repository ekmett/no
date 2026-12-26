import Applications
import LFRelativeTape

/- A source selects the plan before any graph, record or proof is
   supplied. Keep every existing application plan, including its
   projection and link checks, whenever that compiler succeeds. -/
namespace No.LFRelativeRoute
set_option autoImplicit false

inductive Selection (path source : String) where
  | legacy (t : Applications.Target source path)
  | relative (t : LFRelative.Target source path)

-- Only a validated relative source whose plan could not be built
-- is eligible for further explanation. Legacy always takes priority.
def inspect (path source : String) :
    Except (Option (LFRelative.Preflight source path)) (Selection path source) :=
  match Applications.target source path with
  | some t => .ok (.legacy t)
  | none =>
    match LFRelative.preflight source path with
    | none => .error none
    | some p =>
      match p.finish with
      | some t => .ok (.relative t)
      | none => .error (some p)

def select (path source : String) := (inspect path source).toOption

variable {path source : String}

theorem select_eq : select path source =
    match Applications.target source path with
    | some t => some (.legacy t)
    | none => (LFRelative.target source path).map .relative := by
  unfold select inspect LFRelative.target
  cases Applications.target source path with
  | some => rfl
  | none =>
    cases LFRelative.preflight source path with
    | none => rfl
    | some p => cases h : p.finish <;> simp [h, Except.toOption]

namespace Selection

def text : Selection path source → String
  | .legacy t => t.text
  | .relative t => t.text

def tape : Selection path source → Record.Plan
  | .legacy t => t.program.tape
  | .relative t => t.tape

def record : Selection path source → String → Option String
  | .legacy t => t.record
  | .relative t => t.record

def link : Selection path source → String → String → Option String → Bool
  | .legacy t => fun plan record dag => t.checkLink plan record dag == some true
  | .relative t => t.link

theorem decoded (s : Selection path source) : TextRecord.decodePlan s.text = some s.tape := by
  cases s with
  | legacy t => exact t.decoded
  | relative t => exact t.decoded

theorem rendered (s : Selection path source) : s.text = Compare.render s.tape := by
  cases s with
  | legacy t => exact t.rendered
  | relative t => exact t.rendered

end Selection

def planFile (path source : String) := (select path source).map Selection.text
def valuesFile (dag path source : String) := (select path source).bind (·.record dag)
def linkFile (path source plan record : String) (dag : Option String := none) :=
  (select path source).any (·.link plan record dag)

theorem legacy_iff {t : Applications.Target source path} :
    select path source = some (.legacy t) ↔ Applications.target source path = some t := by
  cases h : Applications.target source path <;> simp [select_eq,h,Option.map_eq_some_iff]

theorem relative_iff {t : LFRelative.Target source path} :
    select path source = some (.relative t) ↔
      Applications.target source path = none ∧ LFRelative.target source path = some t := by
  cases h : Applications.target source path <;> simp [select_eq,h,Option.map_eq_some_iff]

theorem unsupported_iff :
    select path source = none ↔
      Applications.target source path = none ∧ LFRelative.target source path = none := by
  cases h : Applications.target source path <;> simp [select_eq,h]

-- Preserve refusals too. A failed projection or link is final.
theorem preserved {t : Applications.Target source path}
    (hit : Applications.target source path = some t) :
    planFile path source = Applications.planFile path source ∧
    (∀ dag, valuesFile dag path source = Applications.valuesFile dag path source) ∧
    ∀ plan record dag, linkFile path source plan record dag =
      Applications.linkFile path source plan record dag := by
  simp [planFile,valuesFile,linkFile,legacy_iff.mpr hit,Selection.text,Selection.record,
    Selection.link,Applications.planFile,Applications.valuesFile,Applications.linkFile,
    Applications.planText,Applications.valuesText,Applications.linkText,hit]

#print axioms select
#print axioms select_eq
#print axioms Selection.decoded
#print axioms Selection.rendered
#print axioms legacy_iff
#print axioms relative_iff
#print axioms unsupported_iff
#print axioms preserved
end No.LFRelativeRoute

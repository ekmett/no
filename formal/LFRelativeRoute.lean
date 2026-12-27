import Applications
import LFGroundLink

/- A source selects the plan before any graph, record or proof is
   supplied. Keep every existing application plan, including its
   projection and link checks, whenever that compiler succeeds. -/
namespace No.LFRelativeRoute
set_option autoImplicit false

inductive Selection (path source : String) where
  | legacy (t : Applications.Target source path)
  | relative (t : LFRelative.Target source path)
  | ground (t : LFRelative.Ground.Target source path)

abbrev Inspection (path source : String) :=
  Except (Option (LFRelative.Preflight source path)) (Selection path source)

-- Only a validated relative source whose plan could not be built
-- is eligible for further explanation. Legacy always takes priority.
def inspect (path source : String) : Inspection path source :=
  match Applications.target source path with
  | some t => .ok (.legacy t)
  | none =>
    match LFRelative.preflight source path with
    | none => .error none
    | some p =>
      match p.finish with
      | some t => .ok (.relative t)
      | none =>
        match p.construct with
        | some t => .ok (.ground t)
        | none => .error (some p)

def select (path source : String) := (inspect path source).toOption

variable {path source : String}

theorem select_eq : select path source =
    match Applications.target source path with
    | some t => some (.legacy t)
    | none =>
      match LFRelative.target source path with
      | some t => some (.relative t)
      | none => (LFRelative.Ground.target source path).map .ground := by
  unfold select inspect LFRelative.target LFRelative.Ground.target
  cases Applications.target source path with
  | some => rfl
  | none =>
    cases LFRelative.preflight source path with
    | none => rfl
    | some p =>
      cases h : p.finish <;> cases g : p.construct <;> simp [h,g,Except.toOption]

namespace Selection

def text : Selection path source → String
  | .legacy t => t.text
  | .relative t => t.text
  | .ground t => t.text

def tape : Selection path source → Record.Plan
  | .legacy t => t.program.tape
  | .relative t => t.tape
  | .ground t => t.tape

def record : Selection path source → String → Option String
  | .legacy t => t.record
  | .relative t => t.record
  | .ground t => t.record

def link : Selection path source → String → String → Option String → Bool
  | .legacy t => fun plan record dag => t.checkLink plan record dag == some true
  | .relative t => t.link
  | .ground t => t.link

theorem decoded (s : Selection path source) : TextRecord.decodePlan s.text = some s.tape := by
  cases s with
  | legacy t => exact t.decoded
  | relative t => exact t.decoded
  | ground t => exact t.decoded

theorem rendered (s : Selection path source) : s.text = Compare.render s.tape := by
  cases s with
  | legacy t => exact t.rendered
  | relative t => exact t.rendered
  | ground t => exact t.rendered

end Selection

def planFile (path source : String) := (select path source).map Selection.text
def valuesFile (dag path source : String) := (select path source).bind (·.record dag)
def linkFile (path source plan record : String) (dag : Option String := none) :=
  (select path source).any (·.link plan record dag)

theorem legacy_iff {t : Applications.Target source path} :
    select path source = some (.legacy t) ↔ Applications.target source path = some t := by
  rw [select_eq]
  cases Applications.target source path <;> cases LFRelative.target source path <;>
    simp [Option.map_eq_some_iff]

theorem relative_iff {t : LFRelative.Target source path} :
    select path source = some (.relative t) ↔
      Applications.target source path = none ∧ LFRelative.target source path = some t := by
  rw [select_eq]
  cases Applications.target source path <;> cases LFRelative.target source path <;>
    simp [Option.map_eq_some_iff]

theorem ground_iff {t : LFRelative.Ground.Target source path} :
    select path source = some (.ground t) ↔
      Applications.target source path = none ∧ ∃ p,
        LFRelative.preflight source path = some p ∧ p.finish = none ∧ p.construct = some t := by
  rw [select_eq]
  unfold LFRelative.target LFRelative.Ground.target
  cases Applications.target source path with
  | some => simp
  | none =>
    cases LFRelative.preflight source path with
    | none => simp
    | some p => cases h : p.finish <;> simp [h,Option.map_eq_some_iff]

theorem unsupported_iff :
    select path source = none ↔ Applications.target source path = none ∧
      LFRelative.target source path = none ∧ LFRelative.Ground.target source path = none := by
  rw [select_eq]
  cases Applications.target source path <;> cases LFRelative.target source path <;> simp

-- A complete symbolic plan takes precedence over the ground compiler,
-- even if its supplied evidence is malformed or the search exhausts.
theorem relative_preserved {t : LFRelative.Target source path}
    (old : Applications.target source path = none) (built : LFRelative.target source path = some t) :
    planFile path source = some t.text ∧
    (∀ dag, valuesFile dag path source = t.record dag) ∧
    ∀ plan record dag, linkFile path source plan record dag = t.link plan record dag := by
  simp [planFile,valuesFile,linkFile,relative_iff.mpr ⟨old,built⟩,Selection.text,Selection.record,
    Selection.link]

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
#print axioms ground_iff
#print axioms relative_preserved
#print axioms unsupported_iff
#print axioms preserved
end No.LFRelativeRoute

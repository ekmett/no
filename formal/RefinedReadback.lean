import ModuleApplications

/- Print the caller of a checked refinement assignment. The registration
   supplies the method and helper names. The source supplies the binding
   name and the shape of the erased proof. -/
namespace No.RefinedReadback
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram)

structure Script where
  goal : String
  calls : List String
  bare : Bool
  samples : Foundation.Samples Nat

inductive Names (objects : List String) : List Nat → List String → Prop where
  | nil : Names objects [] []
  | cons {j name js names} : objects[j]? = some name → Names objects js names →
      Names objects (j::js) (name::names)

structure Matches {snap : Snapshot} {src : EventText.ModuleSource.Source}
    (r : RefinedProgram snap src) (js : List Nat) (short : Bool) (script : Script) : Prop where
  goal : script.goal = r.request.claim.name
  bare : script.bare = short
  samples : script.samples = r.request.samples
  calls : Names (r.certificate.registration.header.objects.map Prod.fst) js script.calls

namespace Script

-- Read labels in execution order, then print the last application
-- outermost. Join once so each qualified name is copied only once.
def chain : List String → List String → List String
  | [],tail => "X" :: tail
  | [name],tail => name :: " X" :: tail
  | name :: rest,tail => name :: " (" :: chain rest (")" :: tail)

def payload (s : Script) (tail : List String) :=
  match s.bare,s.calls with
  | true,[name] => name :: tail
  | _,_ => "X => " :: chain s.calls.reverse tail

def proof : Foundation.Samples Nat → List String → List String
  | .leaf ..,tail => "(P Z => Z)" :: tail
  | .both l r,tail => "(<" :: proof l (", " :: proof r (">)" :: tail))

def text (s : Script) : String :=
  String.join (s.goal :: " = R K => K (" :: s.payload (")" :: " " :: proof s.samples ["\n"]))

end Script

variable {snap : Snapshot}

def script (t : Target snap) (r : RefinedProgram snap t.src) (_front : t.front = .refined r)
    (words : List Nat) : Option Script := do
  let cells ← Record.checkedValues t.program.tape words
  let e := r.program.evidence (fun i => cells[i]?.getD 0)
  let (js,short) ← ModuleClassPath.decode r.inventory e
  let names := (r.certificate.registration.header.objects.map Prod.fst).toArray
  let calls ← js.mapM fun j => names[j]?
  return ⟨r.request.claim.name,calls,short,r.request.samples⟩

def render (t : Target snap) (r : RefinedProgram snap t.src) (front : t.front = .refined r)
    (words : List Nat) : Option String :=
  (script t r front words).map Script.text

theorem checked {t : Target snap} {r : RefinedProgram snap t.src} {front : t.front = .refined r}
    {words text} (ok : render t r front words = some text) :
    Record.check t.tape words = true := by
  obtain ⟨_,read,_⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨_,ready,_⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,pass,_⟩ := Record.checkedValues_iff.mp ready
  exact t.checked.mpr pass

#print axioms checked
end No.RefinedReadback

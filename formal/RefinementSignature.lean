import FoundationClass
import RefineSource

/- Raw types of the declarations available in a refinement. The three
   key spaces and the four fresh foundation slots come from the source.
   The private dictionary eliminator is outside the caller's context. -/
namespace No.Foundation
set_option autoImplicit false
open EventText
open EventText.Classes (Registration foundationKeys)
open ModuleClassDeclarations (Certificate)
open RefineSource (Request)
open Explicit (Raw)

private def globals (r : Registration) (i : Nat) : Option Raw :=
  let k := foundationKeys r
  let j := i / 3
  match i % 3 with
  | 0 => if 0 < j ∧ j < r.header.atoms.length then some .universe else none
  | 1 => r.header.families[j]?.map fun p => (dataFamily i p.2 []).kind
  | _ =>
    if j < r.header.objects.length then r.header.objects[j]?.map (·.2.dataRaw)
    else if i = k.eq then some (decl k .eq).1.1
    else if i = k.refl then some (reflTy k)
    else if i = k.refine then some refineTy
    else if i = k.pack then some (packTy k)
    else none

-- The spine checker uses literal types. Any conversion is separately
-- justified by a join in the very same definition environment.
def signature (r : Registration) : Eliminators.Signature :=
  ⟨extend (foundationKeys r) (ClassEvaluation.environment r), globals r, [], 0⟩

theorem object_global {r : Registration} {j : Nat} {name : String} {ty : Form}
    (slot : r.header.objects[j]? = some (name,ty)) :
    (signature r).globals (objectKey j) = some ty.dataRaw := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  simp only [signature,globals,objectKey,show (3*j+2)%3 = 2 by omega,
    show (3*j+2)/3 = j by omega,if_pos lt,slot,Option.map_some]

theorem foundation_global (r : Registration) (op : Op) :
    (signature r).globals ((foundationKeys r).key op) = some (decl (foundationKeys r) op).1.1 := by
  cases op <;> simp [signature,globals,foundationKeys,Keys.key,objectKey,decl] <;> grind

variable {src : ModuleSource.Source} (q : Request src) (c : Certificate q.assembly.probe)

theorem carrier_global : (signature c.registration).globals q.data.family.id = some .universe := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  have eq := q.origin.2.2.2.2.2.2.1
  have lt := (List.getElem?_eq_some_iff.mp q.named).choose
  unfold Request.color at eq
  cases ix : q.atom with
  | zero => rw [ix] at eq; contradiction
  | succ i =>
    rw [ix,Form.dataRaw] at eq
    rw [← Raw.atom.inj eq]
    simp [signature,globals,reg.atoms,ix ▸ lt]

private theorem constructor_global {j : Nat} {name : String}
    (slot : q.assembly.probe.header.objects[j]? = some (name,.atom q.atom)) :
    (signature c.registration).globals (objectKey j) = some q.color := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  apply object_global (name := name) (ty := .atom q.atom)
  rw [reg.entries,List.append_assoc,List.append_assoc,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose]
  exact slot

theorem start_global :
    (signature c.registration).globals (objectKey (q.data.first+q.input)) = some q.color :=
  constructor_global q c q.origin.2.2.2.2.1

theorem finish_global :
    (signature c.registration).globals (objectKey (q.data.first+q.output)) = some q.color :=
  constructor_global q c q.origin.2.2.2.2.2.1

#print axioms object_global
#print axioms foundation_global
#print axioms carrier_global
#print axioms start_global
#print axioms finish_global
end No.Foundation

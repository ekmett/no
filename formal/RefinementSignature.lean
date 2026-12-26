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

-- The ordered and unary signatures use the same key spaces. Materialize
-- the declaration types once for checking the concrete caller.
def symbols (h : Header) (k : Keys) : Nat → Option Raw :=
  let atoms := h.atoms.length
  let families := h.families.toArray
  let objects := (h.objects.map (·.2.dataRaw)).toArray
  fun i =>
    let j := i / 3
    match i % 3 with
    | 0 => if 0 < j ∧ j < atoms then some .universe else none
    | 1 => families[j]?.map fun p => (dataFamily i p.2 []).kind
    | _ =>
      if j < objects.size then objects[j]?
      else if i = k.eq then some (decl k .eq).1.1
      else if i = k.refl then some (reflTy k)
      else if i = k.refine then some refineTy
      else if i = k.pack then some (packTy k)
      else none

-- The spine checker uses literal types. Any conversion is separately
-- justified by a join in the very same definition environment.
def signature (r : Registration) : Eliminators.Signature :=
  ⟨extend (foundationKeys r) (ClassEvaluation.environment r), symbols r.header (foundationKeys r), [], 0⟩

theorem object_symbol {h : Header} {k : Keys} {j : Nat} {name : String} {ty : Form}
    (slot : h.objects[j]? = some (name,ty)) :
    symbols h k (objectKey j) = some ty.dataRaw := by
  obtain ⟨lt,here⟩ := List.getElem?_eq_some_iff.mp slot
  simp [symbols,objectKey,show (3*j+2)%3 = 2 by omega,
    show (3*j+2)/3 = j by omega,lt,here]

theorem object_global {r : Registration} {j : Nat} {name : String} {ty : Form}
    (slot : r.header.objects[j]? = some (name,ty)) :
    (signature r).globals (objectKey j) = some ty.dataRaw :=
  object_symbol slot

theorem foundation_global (r : Registration) (op : Op) :
    (signature r).globals ((foundationKeys r).key op) = some (decl (foundationKeys r) op).1.1 := by
  cases op <;> simp [signature,symbols,foundationKeys,Keys.key,objectKey,decl] <;> grind

-- Resolve a source datatype and its objects independently of the
-- particular goal that asked for them.
theorem datatype_symbol {h : Header} {k : Keys} {d : DataBlock} {a : Nat}
    (head : d.head = .atom a) (named : h.atoms[a]? = some d.name) :
    symbols h k d.family.id = some .universe := by
  have eq := d.checkedCase.1
  rw [head] at eq
  have lt := (List.getElem?_eq_some_iff.mp named).choose
  cases a with
  | zero => contradiction
  | succ i =>
    rw [Form.dataRaw] at eq
    rw [← Raw.atom.inj eq]
    simp [symbols,lt] <;> omega

theorem datatype_global {p : Classes.Probe} (c : Certificate p) {d : DataBlock} {a : Nat}
    (head : d.head = .atom a) (named : p.header.atoms[a]? = some d.name) :
    (signature c.registration).globals d.family.id = some .universe := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  exact datatype_symbol (h := c.registration.header) head (by rwa [reg.atoms])

#print axioms object_symbol
#print axioms datatype_symbol

theorem source_global {p : Classes.Probe} (c : Certificate p) {j : Nat} {name : String} {ty : Form}
    (slot : p.header.objects[j]? = some (name,ty)) :
    (signature c.registration).globals (objectKey j) = some ty.dataRaw := by
  obtain ⟨_,_,_,reg⟩ := c.ordered
  apply object_global (name := name) (ty := ty)
  rw [reg.entries,List.append_assoc,List.append_assoc,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose]
  exact slot

variable {src : ModuleSource.Source} (q : Request src) (c : Certificate q.assembly.probe)

theorem carrier_global : (signature c.registration).globals q.data.family.id = some .universe :=
  datatype_global c q.head q.named

theorem samples_global :
    ∀ p ∈ q.keys.pairs, (signature c.registration).globals p.1 = some q.color ∧
      (signature c.registration).globals p.2 = some q.color := by
  rw [Request.keys,Samples.pairs_map]
  intro pair mem
  obtain ⟨xy,present,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,left,right⟩ := q.slots xy present
  exact ⟨source_global c left,source_global c right⟩

#print axioms object_global
#print axioms foundation_global
#print axioms datatype_global
#print axioms source_global
#print axioms carrier_global
#print axioms samples_global
end No.Foundation

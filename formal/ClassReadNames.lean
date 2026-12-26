import ModuleApplications

/- Readback uses the registration's own labels and the entry's lexical
   scope. In particular, no open or display alias can change a slot. -/
namespace No.ClassReadNames
set_option autoImplicit false
open EventText
open ModuleApplications (ClassProgram GroupedProgram)
open ModuleSnapshot (Snapshot)

structure Names (h : Header) where
  goal : String
  objectName : Nat → Option String
  objectSlot : String → Option Nat
  atomName : Nat → Option String
  atomSlot : String → Option Nat
  goalName : goal = h.name
  valid_goal : LFSyntax.constantName goal
  object_iff {j x} : objectName j = some x ↔ objectSlot x = some j
  atom_iff {k x} : atomName k = some x ↔ atomSlot x = some k
  valid_object {j x} : objectName j = some x →
    LFReference.Valid x ∧ (h.objects.map Prod.fst)[j]? = some x
  valid_atom {k x} : atomName k = some x → LFReference.Valid x ∧ h.atoms[k]? = some x

private def lexical (x : String) : Bool :=
  LFSyntax.constantName x || match x.splitOn "::" with
    | [m,n] => x == m ++ "::" ++ n && LFSyntax.identifier m && LFSyntax.constantName n
    | _ => false

private theorem valid {x} (ok : lexical x) : LFReference.Valid x := by
  rcases Bool.or_eq_true_iff.mp ok with here | foreign
  · exact .inl here
  split at foreign <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at foreign
  exact .inr ⟨_,_,foreign.1.1,foreign.1.2,foreign.2⟩

private structure Table (xs : List String) (seen : Std.HashSet String) (role : Nat → Bool) where
  name : Nat → Option String
  slot : String → Option Nat
  inverse {i x} : name i = some x ↔ slot x = some i
  exactName {i x} : name i = some x → LFReference.Valid x ∧ xs[i]? = some x ∧ seen.contains x ∧ role i

private def index (xs : List String) (seen : Std.HashSet String) (role : Nat → Bool) :
    Table xs seen role :=
  let byName := Std.HashMap.ofList xs.zipIdx
  let labels := xs.toArray
  let name := fun i => do
    let x ← labels[i]?
    guard (role i && seen.contains x && lexical x && byName[x]? == some i)
    return x
  let slot := fun x => do
    let i ← byName[x]?
    guard (name i == some x)
    return i
  ⟨name,slot,by
    intro i x
    have back (h : name i = some x) : byName[x]? = some i := by
      simp [name,Option.bind_eq_some_iff,guard] at h
      exact h.2.2.2.2
    simp [slot,Option.bind_eq_some_iff,guard]
    exact fun h => back h,
    by
      intro i x h
      simp [name,labels,Option.bind_eq_some_iff,guard] at h
      exact ⟨valid h.2.2.2.1,h.1,by simpa using h.2.2.1,h.2.1⟩⟩

-- Only data constructors before the class section, registered methods
-- and helpers have printable object slots.
def constructors (h : Header) (first : Nat) : List Nat :=
  h.data.flatMap fun d =>
    d.ctors.zipIdx.filterMap fun v =>
      let j := d.first + v.2
      if j < first then some j else none

def make (h : Header) (visible : List String) (first : Nat) (calls : List Nat) :
    Option (Names h) :=
  if goal : LFSyntax.constantName h.name then
    let seen := Std.HashSet.ofList visible
    let roles := Std.HashSet.ofList (constructors h first ++ calls)
    let os := index (h.objects.map Prod.fst) seen roles.contains
    let ts := index h.atoms seen (fun _ => true)
    some ⟨h.name,os.name,os.slot,ts.name,ts.slot,rfl,goal,os.inverse,ts.inverse,
      fun ok => ⟨(os.exactName ok).1,(os.exactName ok).2.1⟩,
      fun ok => ⟨(ts.exactName ok).1,(ts.exactName ok).2.1⟩⟩
  else none

variable {snap : Snapshot} {src : ModuleSource.Source}

def unary (c : ClassProgram snap src) : Option (Names c.certificate.registration.header) :=
  let r := c.certificate.registration
  make r.header c.assembly.visible r.block.first ((r.methods ++ r.helpers).map Prod.fst)

def ordered (a : ModuleClassAssembly.Grouped.Assembly) : Option (Names a.bundle.header) :=
  let b := a.bundle
  make b.header a.visible b.first (b.functions.map (·.slot))

def grouped (c : GroupedProgram snap src) : Option (Names c.assembly.bundle.header) :=
  ordered c.assembly

-- A candidate name is printable only in the actual source scope and
-- at a data constructor or source call slot.
structure Authorized {h : Header} (ns : Names h) (allowed : String → Prop)
    (first : Nat) (calls : List Nat) : Prop where
  object {i x} : ns.objectName i = some x →
    allowed x ∧ (i ∈ constructors h first ∨ i ∈ calls)
  atom {i x} : ns.atomName i = some x → allowed x

theorem Authorized.mono {h} {ns : Names h} {first calls} {P Q : String → Prop}
    (ok : Authorized ns P first calls) (f : ∀ x, LFReference.Valid x → P x → Q x) : Authorized ns Q first calls :=
  ⟨fun hit => ⟨f _ (ns.valid_object hit).1 (ok.object hit).1,(ok.object hit).2⟩,fun hit => f _ (ns.valid_atom hit).1 (ok.atom hit)⟩

theorem authorized {h visible first calls ns} (made : make h visible first calls = some ns) :
    Authorized ns (· ∈ visible) first calls := by
  unfold make at made
  split at made <;> try contradiction
  cases Option.some.inj made
  let seen := Std.HashSet.ofList visible
  let roles := Std.HashSet.ofList (constructors h first ++ calls)
  constructor
  · intro i x hit
    have name := (index (h.objects.map Prod.fst) seen roles.contains).exactName hit
    simpa [seen,roles,Std.HashSet.contains_ofList] using name.2.2
  · intro i x hit
    have name := (index h.atoms seen (fun _ => true)).exactName hit
    simpa [seen,Std.HashSet.contains_ofList] using name.2.2.1

theorem constructor_at {h first i} (hit : i ∈ constructors h first) :
    i < first ∧ ∃ d ∈ h.data, ∃ j, j < d.ctors.length ∧ i = d.first + j := by
  obtain ⟨d,mem,atSlot⟩ := List.mem_flatMap.mp hit
  obtain ⟨⟨ctor,j⟩,entry,ok⟩ := List.mem_filterMap.mp atSlot
  have original := List.mem_zipIdx_iff_getElem?.mp entry
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨by assumption,d,mem,j,(List.getElem?_eq_some_iff.mp original).choose,rfl⟩

#print axioms constructor_at
#print axioms authorized
#print axioms unary
#print axioms grouped
end No.ClassReadNames

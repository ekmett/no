import ModuleClassScope

/- A source-only class context. Every definition is indexed from its
   registered expression, with no caller or projected declarations. -/
namespace No.ModuleClassDeclarations
set_option autoImplicit false
open EventText EventText.Classes Index

structure Table (h : Header) (entries : List (Nat × Explicit.Raw)) where
  declarations : List Ty
  target : Ty
  profile : IndexEvents.profile h [] = some (declarations,target)
  bodies : ∀ e ∈ entries, ∃ b : RegisteredEntry h declarations e, h.extra b.graph = []

-- The graph used for an individual entry supplies only that entry's
-- term. It cannot extend the declaration context with projections.
private def entry (h : Header) {ds : List Ty} (read : Reader ds) (e : Nat × Explicit.Raw) :
    Option {b : RegisteredEntry h ds e // h.extra b.graph = []} := do
  let b ← registeredEntry h read e
  if ok : h.extra b.graph = [] then return ⟨b,ok⟩
  failure

def table (h : Header) (entries : List (Nat × Explicit.Raw)) : Option (Table h entries) := do
  let ⟨(ds,t),profile⟩ ← (IndexEvents.profile h []).attach
  let bodies ← each entries (entry h (reader ds))
  return ⟨ds,t,profile,fun e mem => by
    obtain ⟨b⟩ := bodies.down e mem
    exact ⟨b.val,b.property⟩⟩

structure Certificate (p : Probe) where
  registration : Registration
  registered : lower p = some registration
  declarations : List Ty
  target : Ty
  profile : IndexEvents.profile registration.header [] = some (declarations,target)
  unpack : validUnpack registration.header registration.block registration.unpack
  layout : Layout registration
  methods : registration.methods ≠ []
  bodies : ∀ e ∈ registration.entries, ∃ b : SourceEntry registration declarations e,
    registration.header.extra b.graph = []

def prepare (p : Probe) : Option (Certificate p) := do
  let ⟨r,registered⟩ ← (lower p).attach
  if ok : validUnpack r.header r.block r.unpack ∧ r.methods ≠ [] then
    let layout ← checkLayout r
    let t ← table r.header r.entries
    return ⟨r,registered,t.declarations,t.target,t.profile,ok.1,layout.down,ok.2,t.bodies⟩
  failure

variable {p : Probe}

theorem Certificate.ordered (c : Certificate p) :
    ∃ fields helpers dicts, Lowered p c.registration fields helpers dicts :=
  lowered c.registered

#print axioms prepare
#print axioms Certificate.ordered

namespace Grouped
open ModuleClassAssembly.Grouped (Assembly)

structure Certificate (a : Assembly) extends Table a.bundle.header a.bundle.entries where
  coverage : a.bundle.positions.mergeSort = List.range a.bundle.header.objects.length
  unpack : ∀ d ∈ a.bundle.classes, validUnpack a.bundle.header d.block d.unpack
  methods : a.bundle.methods ≠ []
  catalog : ClassDispatch.Catalog
  built : ClassDispatch.Catalog.make a.bundle.first a.bundle.calls a.bundle.providers = some catalog

-- Use the entire catalog, including methods and dictionaries that
-- cannot be named by this caller. Visibility is a separate obligation.
def prepare (a : Assembly) : Option (Certificate a) := do
  let b := a.bundle
  let ⟨coverage,unpack⟩ ← b.layout
  if methods : !b.methods.isEmpty then
    let ⟨catalog,built⟩ ← (ClassDispatch.Catalog.make b.first b.calls b.providers).attach
    return ⟨← table b.header b.entries,coverage,unpack,by simpa using methods,catalog,built⟩
  failure

#print axioms prepare

open ModuleClassClosed.Grouped (Direct)

-- Provider ordinals count instance declarations only. Slots also
-- include methods and helpers, so no constant slot offset suffices.
def Provided (a : Assembly) (slot : Nat) :=
  ∃ (i : Nat) (d : Classes.Grouped.Evidence) (p : ModuleClassAssembly.Grouped.Provider),
    a.bundle.instances[i]? = some d ∧ d.slot = slot ∧ a.providers[i]? = some p ∧
      Direct a.imports p

structure Supply (a : Assembly) where
  slots : Std.HashSet Nat
  checked : ∀ j, j ∈ slots ↔ Provided a j

def supply (a : Assembly) : Supply a :=
  let imports := Std.HashSet.ofList a.imports
  let pairs := a.bundle.instances.zip a.providers
  let slots := (pairs.filter fun x => x.2.unit.all imports.contains).map (·.1.slot)
  ⟨.ofList slots,by
    intro j
    have valid (p : ModuleClassAssembly.Grouped.Provider) :
        p.unit.all imports.contains = true ↔ Direct a.imports p := by
      unfold Direct
      cases p.unit <;> simp [imports,Std.HashSet.contains_ofList]
    simp only [slots,Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨⟨d,p⟩,⟨pair,ok⟩,rfl⟩
      obtain ⟨i,atPair⟩ := List.mem_iff_getElem?.mp pair
      obtain ⟨atSlot,atOwner⟩ := List.getElem?_zip_eq_some.mp atPair
      exact ⟨i,d,p,atSlot,rfl,atOwner,(valid p).mp ok⟩
    · rintro ⟨i,d,p,atSlot,rfl,atOwner,ok⟩
      exact ⟨(d,p),⟨List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr
        ⟨atSlot,atOwner⟩⟩,(valid p).mpr ok⟩,rfl⟩⟩

def Supply.allowed {a : Assembly} (s : Supply a) (n : Nat) (ds : List Nat) : Bool :=
  ds.all fun j => n ≤ j && s.slots.contains (j-n)

theorem Supply.allowed_iff {a : Assembly} (s : Supply a) {n ds} :
    s.allowed n ds = true ↔ ∀ j ∈ ds, n ≤ j ∧ Provided a (j-n) := by
  simp [allowed,List.all_eq_true,Std.HashSet.contains_iff_mem,s.checked]

#print axioms supply
#print axioms Supply.allowed_iff

-- There is no caller. A malformed helper or unused provider still
-- rejects the declarations even though source assembly succeeded.
#guard Id.run do
  let src := "%data hue : type where red : hue
%data flag : type where high : flag
%class action a where
  start : a
  step : a -o a
%class show a where display : a -o hue
next : [action A, show A]. A -o hue
next x = display (step x)
unused : [action A]. A -o A
unused x = x
%instance show hue where display x = x
%instance action hue where
  start = red
  step x = x
%instance action flag where
  start = high
  step x = x
%synth use : hue"
  let inspect := fun text => do
    let a ← ModuleClassAssembly.Grouped.assemble (ModuleClassAssembly.Grouped.isolated (LFSyntax.tokens text))
    return (prepare a).isSome
  return inspect src == some true &&
    inspect (src.replace "unused x = x" "unused x = start") == some false &&
    inspect (src.replace "start = high" "start = red") == some false
end Grouped
end No.ModuleClassDeclarations

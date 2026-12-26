import ClassEqualitySource

/- The source chooses one nominal enum and one branch for each
   constructor. Branch order is independent of declaration order. -/
namespace No.ClassLaw
set_option autoImplicit false
open EventText
open ClassEqualitySource (Request)

variable {src : ModuleSource.Source}

def lookup (q : Request src) := ModuleAssembly.resolve q.scope (ModuleAssembly.qualifier src.entry)

def select (q : Request src) (d : DataBlock) (arm : Arm) : Option (Nat × Foundation.Intro) := do
  let n ← lookup q arm.label
  let j ← (d.ctors.map Prod.fst).idxOf? n
  guard (n ∈ q.assembly.visible)
  return (objectKey (d.first+j),arm.intro)

structure Resolved (q : Request src) (law : Law) where
  data : DataBlock
  atom : Nat
  intro : Nat → Foundation.Intro
  declared : data ∈ q.assembly.probe.header.data
  head : data.head = .atom atom
  named : q.assembly.probe.header.atoms[atom]? = some data.name
  simple : data.params = []
  nullary : ∀ c ∈ data.family.ctors, c.2 = data.head.dataRaw
  written : lookup q law.carrier = some data.name
  visible : data.name ∈ q.assembly.visible
  rows : List (Nat × Foundation.Intro)
  branches : law.arms.mapM (select q data) = some rows
  unique : (rows.map Prod.fst).Nodup
  covered : (rows.map Prod.fst).Perm (data.family.ctors.map Prod.fst)
  placed : ∀ c ∈ data.family.ctors, rows.lookup c.1 = some (intro c.1)

def resolve (q : Request src) (law : Law) : Option (Resolved q law) := do
  let h := q.assembly.probe.header
  let name ← lookup q law.carrier
  let k ← h.atoms.idxOf? name
  let ⟨d,mem⟩ ← (h.data.find? (·.name == name)).attach
  if ok : d.head = .atom k ∧ h.atoms[k]? = some d.name ∧ d.params = [] ∧
      (∀ c ∈ d.family.ctors, c.2 = d.head.dataRaw) ∧
      lookup q law.carrier = some d.name ∧ d.name ∈ q.assembly.visible then
    let ⟨rows,branches⟩ ← (law.arms.mapM (select q d)).attach
    if exactRows : (rows.map Prod.fst).Nodup ∧ (rows.map Prod.fst).Perm (d.family.ctors.map Prod.fst) then
      let intro := fun key => (rows.lookup key).getD ⟨false,false⟩
      if placed : ∀ c ∈ d.family.ctors, rows.lookup c.1 = some (intro c.1) then
        return ⟨d,k,intro,List.mem_of_find?_eq_some mem,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,
          ok.2.2.2.2.1,ok.2.2.2.2.2,rows,branches,exactRows.1,exactRows.2,placed⟩
  failure


variable {q : Request src} {l : Law}

-- The only keys permitted in an arm are actual constructors of the
-- selected enum. Check the declaring module's import permissions too.
theorem select_origin {a : Arm} {d : DataBlock} {k i} (ok : select q d a = some (k,i)) :
    i = a.intro ∧ ∃ j label ty, d.ctors[j]? = some (label,ty) ∧
      k = objectKey (d.first+j) ∧ label ∈ q.assembly.visible ∧
      ModuleAssembly.Allowed q.state.exports src.entry a.label label := by
  simp [select,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨name,found,j,slot,visible,rfl,rfl⟩ := ok
  obtain ⟨lt,atLabel,_⟩ := List.findIdx?_eq_some_iff_getElem.mp slot
  have listed : (d.ctors.map Prod.fst)[j]? = some name := by
    rw [List.getElem?_eq_getElem lt,beq_iff_eq.mp atLabel]
  rw [List.getElem?_map] at listed
  obtain ⟨⟨_,ty⟩,atCtor,rfl⟩ := Option.map_eq_some_iff.mp listed
  exact ⟨rfl,j,_,ty,atCtor,rfl,visible,ModuleAssembly.resolved q.bound found⟩

-- Every constructor has a written branch at the exact key used by
-- the eliminator. No value of intro outside this set is needed.
theorem Resolved.origin (r : Resolved q l) {c} (ctor : c ∈ r.data.family.ctors) :
    ∃ a ∈ l.arms, select q r.data a = some (c.1,r.intro c.1) ∧ r.intro c.1 = a.intro := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp (r.placed c ctor)
  have inside : (c.1,r.intro c.1) ∈ r.rows := by simp [eq]
  obtain ⟨a,arm,hit⟩ := Classes.mapped_origin r.branches inside
  exact ⟨a,arm,hit,(select_origin hit).1⟩

-- Conversely each arm occupies its own actual key. Thus permuting
-- the list cannot add an ignored branch or alias a second spelling.
theorem Resolved.arm (r : Resolved q l) {i : Nat} {a} (slot : l.arms[i]? = some a) :
    ∃ c ∈ r.data.family.ctors, select q r.data a = some (c.1,r.intro c.1) ∧
      ∀ (j : Nat) b k, l.arms[j]? = some b → select q r.data b = some (c.1,k) → i = j := by
  obtain ⟨⟨key,y⟩,selected,here⟩ := mapped_slot r.branches slot
  have keyMem : key ∈ r.rows.map Prod.fst := List.mem_map_of_mem (List.mem_of_getElem? here)
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp (r.covered.mem_iff.mp keyMem)
  subst key
  have same : ∀ (j : Nat) b k, l.arms[j]? = some b → select q r.data b = some (c.1,k) → i = j := by
    intro j b k pos hit
    obtain ⟨pair,actual,other⟩ := mapped_slot r.branches pos
    cases Option.some.inj (actual.symm.trans hit)
    exact List.getElem?_inj
      (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp here).choose)
      r.unique (by simp [here,other])
  obtain ⟨item,inside,hit,_⟩ := r.origin mem
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp inside
  cases same j item _ pos hit
  cases Option.some.inj (slot.symm.trans pos)
  exact ⟨c,mem,hit,same⟩

#print axioms select_origin
#print axioms Resolved.origin
#print axioms Resolved.arm
#print axioms resolve
end No.ClassLaw

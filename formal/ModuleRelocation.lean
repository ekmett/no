import ModuleRevision

/- Moving a checked module past plain siblings. This stronger rule has a
   narrower interface than prefix reuse. A plain compiler receives its
   direct dependencies and ambient controls. It emits local offsets or
   references to the prior signature. Actual LF lowering to this interface
   is a separate obligation. -/
namespace No.Revision.Relocation

abbrev Sizes := Nat → Nat
abbrev Address := Nat × Nat

inductive Ref where
  | external (atSlot : Address)
  | offset (atSlot : Address)

def emit (start count : Sizes) : Ref → Option Address
  | .external (k,i) => if i < start k then some (k,i) else none
  | .offset (k,i) => if i < count k then some (k,start k + i) else none

-- Addresses in the changed gap never denote a stable global or a
-- local definition of this segment. An upper endpoint is exclusive.
def shift (shared old count next : Sizes) (a : Address) : Option Address :=
  let (k,i) := a
  if i < shared k then some a
  else if old k ≤ i ∧ i < old k + count k then some (k,next k + (i-old k))
  else none

def start (shared gap : Sizes) : Sizes := fun i => shared i + gap i

theorem shift_exact {shared left right count r a b}
    (issued : emit (start shared left) count r = some a)
    (moved : shift shared (start shared left) count (start shared right) a = some b) :
    emit (start shared right) count r = some b := by
  cases r with
  | external x | offset x =>
    obtain ⟨k,i⟩ := x
    simp [emit,start] at issued
    obtain ⟨bound,rfl⟩ := issued
    simp [emit,shift,start] at moved ⊢
    split at moved <;> simp_all <;> grind

theorem shift_injective {shared left right count a b y}
    (x : shift shared (start shared left) count (start shared right) a = some y)
    (z : shift shared (start shared left) count (start shared right) b = some y) :
    a = b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  obtain ⟨a,b⟩ := y
  simp only [shift,start] at x z
  split at x <;> split at z <;> simp at x z
  all_goals
    have eq : k = i := by omega
    subst k
    congr 1 <;> omega

private theorem all_refs {shared left right count xs old moved}
    (written : List.mapM (emit (start shared left) count) xs = some old)
    (copied : List.mapM (shift shared (start shared left) count (start shared right)) old =
      some moved) :
    List.mapM (emit (start shared right) count) xs = some moved := by
  induction xs generalizing old moved with
  | nil => cases written; exact copied
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at written
    obtain ⟨i,j,issued,tail,rest,rfl⟩ := written
    simp [List.mapM_cons,Option.bind_eq_some_iff] at copied
    obtain ⟨k,l,first,ys,done,rfl⟩ := copied
    simp [List.mapM_cons,shift_exact issued first,ih rest done]

structure Public (α : Type) where
  names : List Id
  meaning : α
  plain : Bool

abbrev Catalog (α : Type) := List (Id × Public α)

structure Ambient where
  signed : Bool
  implicit : Bool
  reserved : List Id
  deriving DecidableEq

structure Boundary (α : Type) where
  siblings : Catalog α
  extra : Sizes
  flags : Ambient
  left : Nat

-- The payload includes the syntax skeleton, de Bruijn indices, exact
-- integer values and final flags. All address-bearing fields are listed
-- in order, including binder names, declaration and object references.
structure Segment (δ ρ : Type) where
  count : Sizes
  code : δ
  refs : List ρ
  names : List Id
  plain : Bool

structure Plan (δ : Type) where
  segment : Segment δ Ref
  ticks : Nat

structure Receipt (δ : Type) where
  segment : Segment δ Address
  left : Nat

abbrev Compile (α δ : Type) :=
  Ambient → Scope → Catalog α → File → Option (Plan δ)

variable {α δ : Type}

private def imports (units : Catalog α) (ids : List Id) :=
  ids.mapM fun i => do return (i,← units.lookup i)

private theorem imports_stable {shared : Catalog α} {ids}
    (known : ∀ i ∈ ids, (shared.lookup i).isSome = true) (others : Catalog α) :
    imports (shared ++ others) ids = imports shared ids := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp known
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp ok
    simp only [imports] at ih ⊢
    rw [List.mapM_cons,List.mapM_cons,ih tail,List.lookup_append,hit]; rfl

private def build (compile : Compile α δ) (catalog : Catalog α) (flags : Ambient)
    (f : File) : Option (Plan δ) := do
  let deps ← imports catalog f.2.header.imports
  let scope ← bind (deps.map (fun e => (e.1,e.2.names))) flags.reserved f.2.header
  compile flags scope deps f

private theorem build_stable (compile : Compile α δ) (shared : Catalog α)
    (old next : Boundary α) (f : File)
    (known : ∀ i ∈ f.2.header.imports, (shared.lookup i).isSome = true)
    (flags : old.flags = next.flags) :
    build compile (shared ++ old.siblings) old.flags f =
      build compile (shared ++ next.siblings) next.flags f := by
  simp only [build,imports_stable known,flags]

private def available (catalog : Catalog α) (owner : Id) (names : List Id) :=
  names.all (fun n => !catalog.any (fun x => x.1 == owner && x.2.names.contains n))

private def mapRefs (s : Segment δ ρ) (f : ρ → Option Address) :
    Option (Segment δ Address) := do
  return ⟨s.count,s.code,← s.refs.mapM f,s.names,s.plain⟩

def assemble (compile : Compile α δ) (common : Catalog α) (sizes : Sizes)
    (here : Boundary α) (f : File) : Option (Receipt δ) := do
  let catalog := common ++ here.siblings
  let p ← build compile catalog here.flags f
  guard (p.ticks ≤ here.left ∧ available catalog f.1 p.segment.names)
  return ⟨← mapRefs p.segment (emit (start sizes here.extra) p.segment.count),
    here.left - p.ticks⟩

-- A tight budget falls back to the actual checker at its own limit.
def reuse (common : Catalog α) (sizes : Sizes) (old next : Boundary α)
    (original candidate : File) (cached : Receipt δ) : Option (Receipt δ) := do
  guard (original = candidate ∧ cached.segment.plain ∧ old.flags = next.flags)
  guard (old.siblings.all (·.2.plain) ∧ next.siblings.all (·.2.plain))
  guard (original.2.header.imports.all (fun i => (common.lookup i).isSome))
  guard (available (common ++ next.siblings) candidate.1 cached.segment.names)
  let cost := old.left - cached.left
  guard (cached.left ≤ old.left ∧ cost < next.left)
  let move := shift sizes (start sizes old.extra) cached.segment.count (start sizes next.extra)
  return ⟨← mapRefs cached.segment move,next.left-cost⟩

variable {compile : Compile α δ} {common : Catalog α} {sizes : Sizes}
  {old next : Boundary α} {original candidate : File} {saved moved : Receipt δ}

theorem reuse_exact (before : assemble compile common sizes old original = some saved)
    (checked : reuse common sizes old next original candidate saved = some moved) :
    assemble compile common sizes next candidate = some moved := by
  simp [assemble,mapRefs,guard,Option.bind_eq_some_iff] at before
  obtain ⟨plan,accepted,⟨enough,_⟩,_,⟨raw,wrote,rfl⟩,rfl⟩ := before
  simp [reuse,mapRefs,guard,List.all_eq_true,Option.bind_eq_some_iff] at checked
  obtain ⟨⟨rfl,_,flags⟩,_,known,free,cost,_,⟨newRefs,copy,rfl⟩,rfl⟩ := checked
  have direct : ∀ i ∈ original.2.header.imports, (common.lookup i).isSome = true := by
    simpa using known
  have now := (build_stable compile common old next _ direct flags).symm.trans accepted
  have good := all_refs wrote copy
  have paid : old.left - (old.left - plan.ticks) = plan.ticks := by omega
  rw [paid] at cost
  simp [assemble,mapRefs,guard,now,good,free,paid,Nat.le_of_lt cost]

#print axioms shift_exact
#print axioms shift_injective
#print axioms reuse_exact
-- If a guard fails, the cold operation sees the untouched destination.
def revise (compile : Compile α δ) (common : Catalog α) (sizes : Sizes)
    (old next : Boundary α) (original candidate : File) (cached : Receipt δ) :=
  match reuse common sizes old next original candidate cached with
  | some answer => some answer
  | none => assemble compile common sizes next candidate

theorem revise_eq (before : assemble compile common sizes old original = some saved)
    (next candidate) :
    revise compile common sizes old next original candidate saved =
      assemble compile common sizes next candidate := by
  unfold revise
  split
  · exact (reuse_exact before (by assumption)).symm
  · rfl

-- The address map commutes with reading any immutable payload, in
-- particular a binder name or a normalized syntax record.
def lengths (xs : Arenas α) : Sizes := fun k => (xs k).length

theorem read_shift {stable left right cells : Arenas α} {i j}
    (ok : shift (lengths stable) (start (lengths stable) (lengths left)) (lengths cells)
      (start (lengths stable) (lengths right)) i = some j) :
    (stable i.1 ++ left i.1 ++ cells i.1)[i.2]? =
      (stable j.1 ++ right j.1 ++ cells j.1)[j.2]? := by
  obtain ⟨k,pos⟩ := i
  simp only [shift,lengths,start] at ok
  split at ok
  · rename_i early
    cases ok
    simp only [List.append_assoc,List.getElem?_append_left early]
  · split at ok
    · rename_i inside
      cases ok
      rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp)]
      simp
    · contradiction

#print axioms revise_eq
#print axioms read_shift

-- Nodes and names use different shifts. Reject the changed gap, an
-- external pointer at the segment end and a now-shadowed declaration.
#guard Id.run do
  let size : Sizes := fun i => if i = 0 then 3 else 1
  let parent : Sizes := fun _ => 2
  let old : Boundary Unit := ⟨[],size,⟨false,false,[]⟩,20⟩
  let next : Boundary Unit := { old with extra := fun _ => 7 }
  let file : File := (4,⟨5,⟨[],[]⟩⟩)
  let compile : Compile Unit Nat := fun _ _ _ _ => some
    ⟨⟨size,7,[.external (0,1),.offset (0,2),.offset (1,0)],[2],true⟩,12⟩
  let some saved := assemble compile [] parent old file | return false
  let some moved := reuse [] parent old next file file saved | return false
  let conflict := {next with siblings := [(4,⟨[2],(),true⟩)]}
  let barrier := {next with siblings := [(3,⟨[],(),false⟩)]}
  let gap := {saved with segment := { saved.segment with refs := [(0,2)]}}
  let after := {saved with segment := { saved.segment with refs := [(0,8)]}}
  let eligible := fun n r => (reuse [] parent old n file file r).isSome
  return moved.segment.refs == [(0,1),(0,11),(1,9)] && moved.left == 8 &&
    !eligible next gap && !eligible next after && !eligible conflict saved &&
    !eligible barrier saved && !eligible {next with left := 12} saved &&
    (revise compile [] parent old {next with left := 12} file file saved).isSome

end No.Revision.Relocation

import ModuleRevision

/- Moving a checked module past plain siblings. This stronger rule has a
   narrower interface than prefix reuse. A plain compiler receives its
   direct dependencies and ambient controls. It emits local offsets or
   references to the prior signature. Actual LF lowering to this interface
   is a separate obligation. -/
namespace No.Revision.Relocation

abbrev Sizes := Nat → Nat
abbrev Address := Nat × Nat

-- A catalog entry supplies logical references. Only declarations of the
-- unchanged prefix have absolute addresses. Another stable module is
-- named by owner and offset, independently of traversal order.
inductive Ref where
  | external (atSlot : Address)
  | offset (atSlot : Address)
  | prior (owner : Id) (atSlot : Address)

structure Span where
  owner : Id
  old : Sizes
  dest : Sizes
  count : Sizes

def Span.point (m : Span) (target : Bool) := if target then m.dest else m.old

def emit (shared base count : Sizes) (spans : List Span) (target : Bool) :
    Ref → Option Address
  | .external (k,i) => if i < shared k then some (k,i) else none
  | .offset (k,i) => if i < count k then some (k,base k + i) else none
  | .prior owner (k,i) => do
    let m ← spans.find? (·.owner == owner)
    let j := m.point target k + i
    guard (i < m.count k ∧ shared k ≤ j ∧ j < base k)
    return (k,j)

-- Addresses in the changed gap never denote a stable global or a
-- local definition of this segment. An upper endpoint is exclusive.
def shift (shared old count next : Sizes) (a : Address) : Option Address :=
  let (k,i) := a
  if i < shared k then some a
  else if old k ≤ i ∧ i < old k + count k then some (k,next k + (i-old k))
  else none

def start (shared gap : Sizes) : Sizes := fun i => shared i + gap i

-- The old traversal may have placed a branch after this file. Only
-- references strictly before the old segment can use a committed span.
def transfer (spans : List Span) (shared old count next : Sizes) (a : Address) :
    Option Address :=
  let (k,i) := a
  if shared k ≤ i ∧ i < old k then do
    let m ← spans.find? fun s => decide (s.old k ≤ i ∧ i < s.old k + s.count k)
    return (k,m.dest k + (i - m.old k))
  else shift shared old count next a

-- Checked files have disjoint old ranges. Successful copies append
-- wholly before the current frontier, with a separate bound per arena.
structure Placed (shared frontier : Sizes) (spans : List Span) : Prop where
  sources : ∀ m ∈ spans, ∀ n ∈ spans, ∀ k,
    m = n ∨ m.old k + m.count k ≤ n.old k ∨ n.old k + n.count k ≤ m.old k
  bounds : ∀ m ∈ spans, ∀ k,
    shared k ≤ m.dest k ∧ m.dest k + m.count k ≤ frontier k
  targets : ∀ m ∈ spans, ∀ n ∈ spans, ∀ k,
    m = n ∨ m.dest k + m.count k ≤ n.dest k ∨ n.dest k + n.count k ≤ m.dest k

-- The old file can precede or follow an earlier copy. Its destination
-- always follows every previously committed segment.
theorem Placed.commit {shared gap spans}
    (ready : Placed shared (start shared gap) spans) (m : Span)
    (fresh : ∀ n ∈ spans, ∀ k,
      m.old k + m.count k ≤ n.old k ∨ n.old k + n.count k ≤ m.old k)
    (after : ∀ k, start shared gap k ≤ m.dest k) :
    Placed shared (start m.dest m.count) (m :: spans) := by
  constructor
  · intro x ix y iy k
    rcases List.mem_cons.mp ix with rfl|hx <;> rcases List.mem_cons.mp iy with rfl|hy
    · exact .inl rfl
    · exact .inr (fresh _ hy k)
    · exact .inr (or_comm.mp (fresh _ hx k))
    · exact ready.sources _ hx _ hy k
  · intro x hx k
    have endAt := after k
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [start] at *; omega
    · have before := ready.bounds _ hx k
      unfold start; omega
  · intro x ix y iy k
    rcases List.mem_cons.mp ix with rfl|hx <;> rcases List.mem_cons.mp iy with rfl|hy
    · exact .inl rfl
    · exact .inr (.inr (Nat.le_trans (ready.bounds _ hy k).2 (after k)))
    · exact .inr (.inl (Nat.le_trans (ready.bounds _ hx k).2 (after k)))
    · exact ready.targets _ hx _ hy k

theorem shift_exact {shared left right count r a b spans}
    (fit : Placed shared (start shared right) spans)
    (issued : emit shared (start shared left) count spans false r = some a)
    (moved : transfer spans shared (start shared left) count (start shared right) a = some b) :
    emit shared (start shared right) count spans true r = some b := by
  cases r with
  | external x | offset x =>
    obtain ⟨k,i⟩ := x
    simp [emit,start] at issued
    obtain ⟨bound,rfl⟩ := issued
    simp [emit,transfer,shift,start] at moved ⊢
    split at moved <;> simp_all <;> grind
  | prior owner x =>
    obtain ⟨k,i⟩ := x
    simp [emit,Span.point,guard,Option.bind_eq_some_iff] at issued
    obtain ⟨m,found,⟨inside,low,high⟩,rfl⟩ := issued
    simp [transfer,low,high,Option.bind_eq_some_iff] at moved
    obtain ⟨n,hit,rfl⟩ := moved
    have mem := List.mem_of_find?_eq_some found
    have same := fit.sources m mem n (List.mem_of_find?_eq_some hit) k
    have here := List.find?_some hit
    simp at here
    obtain rfl : m = n := by rcases same with eq|l|r <;> first | assumption | omega
    obtain ⟨lo,hi⟩ := fit.bounds m mem k
    simp [emit,found,Span.point,guard,inside,show shared k ≤ m.dest k+i by omega,
      show m.dest k+i < start shared right k by omega]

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

private theorem region {shared left right count k i j v spans}
    (fit : Placed shared (start shared right) spans)
    (hit : transfer spans shared (start shared left) count (start shared right) (k,i) =
      some (j,v)) :
    j = k ∧ ((v < shared k ∧ i = v) ∨
      (start shared right k ≤ v ∧ i = start shared left k + (v - start shared right k)) ∨
      (shared k ≤ v ∧ v < start shared right k ∧
        ∃ m ∈ spans, m.dest k ≤ v ∧ v < m.dest k + m.count k ∧
          i = m.old k + (v - m.dest k))) := by
  simp only [transfer] at hit
  split at hit
  · obtain ⟨m,found,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    have mem := List.mem_of_find?_eq_some found
    have bounds := fit.bounds _ mem k
    have here := List.find?_some found
    simp at here
    refine ⟨rfl,.inr (.inr ⟨by omega,by omega,m,mem,?_⟩)⟩
    omega
  · simp only [shift] at hit
    split at hit
    · cases hit; exact ⟨rfl,.inl ⟨by assumption,rfl⟩⟩
    · split at hit
      · cases hit; exact ⟨rfl,.inr (.inl ⟨by omega, by omega⟩)⟩
      · contradiction

theorem transfer_injective {shared left right count a b y spans}
    (fit : Placed shared (start shared right) spans)
    (x : transfer spans shared (start shared left) count (start shared right) a = some y)
    (z : transfer spans shared (start shared left) count (start shared right) b = some y) :
    a = b := by
  obtain ⟨k,i⟩ := a
  obtain ⟨l,j⟩ := b
  obtain ⟨h,v⟩ := y
  obtain ⟨rfl,first⟩ := region fit x
  obtain ⟨rfl,second⟩ := region fit z
  congr 1
  rcases first with early|localHit|⟨lo,hi,m,mem,inside⟩ <;>
    rcases second with early'|localHit'|⟨lo',hi',n,mem',inside'⟩ <;>
      try unfold start at * <;> omega
  rcases fit.targets _ mem _ mem' h with rfl|before|after <;> omega

private theorem all_refs {shared left right count xs old moved spans}
    (fit : Placed shared (start shared right) spans)
    (written : List.mapM (emit shared (start shared left) count spans false) xs = some old)
    (copied : List.mapM (transfer spans shared (start shared left) count (start shared right)) old =
      some moved) :
    List.mapM (emit shared (start shared right) count spans true) xs = some moved := by
  induction xs generalizing old moved with
  | nil => cases written; exact copied
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at written
    obtain ⟨i,j,issued,tail,rest,rfl⟩ := written
    simp [List.mapM_cons,Option.bind_eq_some_iff] at copied
    obtain ⟨k,l,first,ys,done,rfl⟩ := copied
    simp [List.mapM_cons,shift_exact fit issued first,ih rest done]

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

def mapRefs (s : Segment δ ρ) (f : ρ → Option Address) :
    Option (Segment δ Address) := do
  return ⟨s.count,s.code,← s.refs.mapM f,s.names,s.plain⟩

-- The current physical address determines the logical reference. A
-- committed interval may describe a transitive private dependency.
private def identify (shared base : Sizes) (spans : List Span) (a : Address) :
    Option Ref :=
  let (k,i) := a
  if i < shared k then some (.external a)
  else if base k ≤ i then some (.offset (k,i-base k))
  else do
    let m ← spans.find? fun s => decide (s.dest k ≤ i ∧ i < s.dest k + s.count k)
    return .prior m.owner (k,i-m.dest k)

private theorem identify_emit {shared gap count spans r a}
    (fit : Placed shared (start shared gap) spans)
    (written : emit shared (start shared gap) count spans true r = some a) :
    identify shared (start shared gap) spans a = some r := by
  cases r with
  | external x | offset x =>
    obtain ⟨k,i⟩ := x
    simp [emit] at written
    obtain ⟨bound,rfl⟩ := written
    simp [identify,bound,start] <;> omega
  | prior owner x =>
    obtain ⟨k,i⟩ := x
    simp [emit,Span.point,guard,Option.bind_eq_some_iff] at written
    obtain ⟨m,found,⟨inside,low,high⟩,rfl⟩ := written
    have mem := List.mem_of_find?_eq_some found
    have same := List.find?_some found
    simp at same
    let contains := fun s : Span =>
      decide (s.dest k ≤ m.dest k + i ∧ m.dest k + i < s.dest k + s.count k)
    have seek : (spans.find? contains).isSome :=
      List.find?_isSome.mpr ⟨m,mem,by simp [contains,inside]⟩
    obtain ⟨n,hit⟩ := Option.isSome_iff_exists.mp seek
    have valid := of_decide_eq_true (show contains n by exact List.find?_some hit)
    have eq : m = n := by
      rcases fit.targets m mem n (List.mem_of_find?_eq_some hit) k with h|h|h <;>
        first | assumption | omega
    subst n
    dsimp [contains] at hit
    simp only [identify,if_neg (Nat.not_lt.mpr low), if_neg (Nat.not_le.mpr high),hit,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,same,Nat.add_sub_cancel_left]

private theorem recover_refs {shared gap count spans} {xs : List Ref} {raw : List Address}
    (fit : Placed shared (start shared gap) spans)
    (written : xs.mapM (emit shared (start shared gap) count spans true) = some raw) :
    raw.mapM (identify shared (start shared gap) spans) = some xs := by
  induction xs generalizing raw with
  | nil => cases written; rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at written
    obtain ⟨i,j,one,tail,rest,rfl⟩ := written
    simp [List.mapM_cons,identify_emit fit one,ih rest]

-- The two compilers may have received different source, scope and
-- private inputs. Compare the export prefixes after translating all
-- addresses. The post-check suffix and the new charge are left alone.
theorem backdate {shared left right spans} {prior fresh : Segment δ Ref}
    {old now : Segment δ Address}
    (fit : Placed shared (start shared right) spans)
    (checked : mapRefs prior (emit shared (start shared left) prior.count spans false) =
      some old)
    (rechecked : mapRefs fresh (emit shared (start shared right) fresh.count spans true) =
      some now)
    (matched : mapRefs old (transfer spans shared (start shared left) old.count
      (start shared right)) = some now) :
    prior = fresh := by
  obtain ⟨c,d,x,n,p⟩ := prior
  obtain ⟨f,g,y,l,q⟩ := fresh
  simp [mapRefs,Option.bind_eq_some_iff] at checked rechecked
  obtain ⟨a,wrote,rfl⟩ := checked
  obtain ⟨b,actual,rfl⟩ := rechecked
  simp [mapRefs,Option.bind_eq_some_iff] at matched
  obtain ⟨_,moved,rfl,rfl,rfl,rfl,rfl⟩ := matched
  have agree := all_refs fit wrote moved
  have eq := Option.some.inj ((recover_refs fit agree).symm.trans (recover_refs fit actual))
  rw [eq]

#print axioms backdate

-- The common semantic catalog includes the prefix and successfully
-- relocated modules. The sizes still describe only the physical prefix.
-- The span list is an internal correspondence between the two layouts.
def assemble (compile : Compile α δ) (common : Catalog α) (sizes : Sizes)
    (here : Boundary α) (f : File) (spans : List Span := []) (target : Bool := false) :
    Option (Receipt δ) := do
  let catalog := common ++ here.siblings
  let p ← build compile catalog here.flags f
  guard (p.ticks ≤ here.left ∧ available catalog f.1 p.segment.names)
  return ⟨← mapRefs p.segment (emit sizes (start sizes here.extra) p.segment.count spans target),
    here.left - p.ticks⟩

-- A tight budget falls back to the actual checker at its own limit.
def reuse (common : Catalog α) (sizes : Sizes) (old next : Boundary α)
    (original candidate : File) (cached : Receipt δ) (spans : List Span := []) :
    Option (Receipt δ) := do
  guard (original = candidate ∧ cached.segment.plain ∧ old.flags = next.flags)
  guard (old.siblings.all (·.2.plain) ∧ next.siblings.all (·.2.plain))
  guard (original.2.header.imports.all (fun i => (common.lookup i).isSome))
  guard (available (common ++ next.siblings) candidate.1 cached.segment.names)
  let cost := old.left - cached.left
  guard (cached.left ≤ old.left ∧ cost < next.left)
  let move := transfer spans sizes (start sizes old.extra) cached.segment.count (start sizes next.extra)
  return ⟨← mapRefs cached.segment move,next.left-cost⟩

variable {compile : Compile α δ} {common : Catalog α} {sizes : Sizes}
  {old next : Boundary α} {original candidate : File} {saved moved : Receipt δ} {spans : List Span}

theorem reuse_exact (before : assemble compile common sizes old original spans false = some saved)
    (fit : Placed sizes (start sizes next.extra) spans)
    (checked : reuse common sizes old next original candidate saved spans = some moved) :
    assemble compile common sizes next candidate spans true = some moved := by
  simp [assemble,mapRefs,guard,Option.bind_eq_some_iff] at before
  obtain ⟨plan,accepted,⟨enough,_⟩,_,⟨raw,wrote,rfl⟩,rfl⟩ := before
  simp [reuse,mapRefs,guard,List.all_eq_true,Option.bind_eq_some_iff] at checked
  obtain ⟨⟨rfl,_,flags⟩,_,known,free,cost,_,⟨newRefs,copy,rfl⟩,rfl⟩ := checked
  have direct : ∀ i ∈ original.2.header.imports, (common.lookup i).isSome = true := by
    simpa using known
  have now := (build_stable compile common old next _ direct flags).symm.trans accepted
  have good := all_refs fit wrote copy
  have paid : old.left - (old.left - plan.ticks) = plan.ticks := by omega
  rw [paid] at cost
  simp [assemble,mapRefs,guard,now,good,free,paid,Nat.le_of_lt cost]

#print axioms Placed.commit
#print axioms transfer_injective
#print axioms shift_exact
#print axioms shift_injective
#print axioms reuse_exact
-- If a guard fails, the cold operation sees the untouched destination.
def revise (compile : Compile α δ) (common : Catalog α) (sizes : Sizes)
    (old next : Boundary α) (original candidate : File) (cached : Receipt δ) (spans : List Span := []) :=
  match reuse common sizes old next original candidate cached spans with
  | some answer => some answer
  | none => assemble compile common sizes next candidate spans true

-- A dependency without a verified correspondence forces a cold check even
-- when every raw address in the saved receipt happens to translate.
-- No correctness assumption on that receipt is needed in this case.
theorem recheck_dependency {dep} (used : dep ∈ original.2.header.imports)
    (missing : common.lookup dep = none) :
    revise compile common sizes old next original candidate saved spans =
      assemble compile common sizes next candidate spans true := by
  have absent : original.2.header.imports.all (fun i => (common.lookup i).isSome) = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have found := List.all_eq_true.mp ok dep used
    simp [missing] at found
  unfold revise
  split
  · next hit => simp [reuse,absent,guard,Option.bind_eq_some_iff] at hit
  · rfl

theorem revise_eq (before : assemble compile common sizes old original spans false = some saved)
    (next candidate) (fit : Placed sizes (start sizes next.extra) spans) :
    revise compile common sizes old next original candidate saved spans =
      assemble compile common sizes next candidate spans true := by
  unfold revise
  split
  · exact (reuse_exact before fit (by assumption)).symm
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

#print axioms recheck_dependency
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

-- Swapped owners, with a gap before them. Matching addresses alone
-- cannot promote an unverified dependency to the stable catalog.
#guard Id.run do
  let atN := fun (n : Nat) (_ : Nat) => n
  let old : Boundary Unit := ⟨[],atN 7,⟨false,false,[]⟩,20⟩
  let next := {old with extra := atN 9}
  let spans : List Span := [⟨1,atN 3,atN 8,atN 2⟩,⟨2,atN 6,atN 4,atN 2⟩]
  let stable : Catalog Unit := [(1,⟨[3],(),true⟩),(2,⟨[5],(),true⟩)]
  let file : File := (4,⟨7,⟨[1,2],[2]⟩⟩)
  let compile : Compile Unit Nat := fun _ _ _ _ => some
    ⟨⟨atN 2,7,[.prior 1 (0,1),.prior 2 (1,0),.offset (1,1)],[6],true⟩,4⟩
  let some saved := assemble compile stable (atN 2) old file spans | return false
  let some moved := reuse stable (atN 2) old next file file saved spans | return false
  let hole := {saved with segment := {saved.segment with refs := [(0,5)]}}
  return moved.segment.refs == [(0,9),(1,4),(1,12)] &&
    (reuse stable.tail (atN 2) old next file file saved spans).isNone &&
    (reuse stable (atN 2) old next file file hole spans).isNone

end No.Revision.Relocation

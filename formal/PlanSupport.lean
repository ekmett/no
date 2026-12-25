import PlanEquation
import PlanScope
import Permutation

/- A rigid premise has a local label as its only possible source.
   Project direct variables and closed arithmetic targets. Full
   specialization checks every term and type argument. -/
namespace No.Pattern.Rigid
open Index

structure Premise where
  key : Nat
  offset : Nat
  args : Args

-- Slots in the final result count binders introduced after this
-- premise. Its own variables begin at the stored offset.
private def slots (offset : Nat) : Args → List Nat
  | .nil => []
  | .nat x xs => Equation.variables offset x ++ slots offset xs
  | .ty _ xs => slots offset xs

def Premise.slots (p : Premise) := (Rigid.slots p.offset p.args).eraseDups

inductive Observation where
  | direct (slot : Nat) (x : Ix)
  | equation (e : Equation)

abbrev Row := List Observation
abbrev Table := List Row

-- Equations are conjunctive within a row. Separate labels provide
-- alternative rows. An unconstrained row retains all possibilities.
def Observation.Holds (σ : Nat → Ix) : Observation → Prop
  | .direct i x => (σ i).normal = x
  | .equation e => e.Holds σ

def Fits (σ : Nat → Ix) (r : Row) := ∀ t ∈ r, t.Holds σ

def Witness (σ : Nat → Ix) (t : Table) := ∃ r ∈ t, Fits σ r

private def compareClosed (offset : Nat) (a : Ix) : Ix → Row
  | .lit y => [.equation ⟨offset,a,y⟩]
  | _ => []

private def project (offset : Nat) : Args → Args → Option Row
  | .nil,.nil => some []
  | .nat (.var i) xs,.nat y ys => return .direct (offset+i) y :: (← project offset xs ys)
  | .nat (.lit n) xs,.nat y ys => do
    guard (y = .lit n)
    project offset xs ys
  | .nat x xs,.nat y ys => return compareClosed offset x y ++ (← project offset xs ys)
  | .ty _ xs,.ty _ ys => project offset xs ys
  | _,_ => none

def Premise.table (p : Premise) (available : List Ty) : Table :=
  available.filterMap fun
    | .family k ys => if k = p.key then project p.offset p.args ys else none
    | _ => none

private theorem closed_fits (σ : Nat → Ix) (off : Nat) (x : Ix) :
    Fits σ (compareClosed off x (replace (fun i => σ (off+i)) x).normal) := by
  cases h : (replace (fun i => σ (off+i)) x).normal <;>
    simp [compareClosed,Fits,Observation.Holds,Equation.Holds,h]

private theorem projected (σ : Nat → Ix) (τ : Nat → Ty) (offset : Nat) (xs : Args) :
    ∃ r, project offset xs (xs.mixed (fun i => σ (offset+i)) τ).normal = some r ∧ Fits σ r := by
  cases xs with
  | nil => exact ⟨[],rfl,by simp [Fits]⟩
  | ty a xs =>
    obtain ⟨r,h,ok⟩ := projected σ τ offset xs
    exact ⟨r,h,ok⟩
  | nat x xs =>
    obtain ⟨r,h,ok⟩ := projected σ τ offset xs
    have support := List.forall_mem_append.mpr (show
      Fits σ (compareClosed offset x (replace (fun i => σ (offset+i)) x).normal) ∧ Fits σ r from
      ⟨closed_fits σ offset x,ok⟩)
    cases x with
    | var i =>
      refine ⟨.direct (offset+i) (σ (offset+i)).normal::r,?_,?_⟩
      · simp [project,Args.mixed,Args.normal,replace,h]
      · exact List.forall_mem_cons.mpr ⟨rfl,ok⟩
    | lit n => exact ⟨r,by simp [project,Args.mixed,Args.normal,replace,Ix.normal,h,guard],ok⟩
    | add | mul =>
      exact ⟨_,by simp [project,Args.mixed,Args.normal,h],support⟩
termination_by structural xs

-- A selected local of the required specialized type always contributes
-- a surviving row, even when normalization erased arithmetic structure.
def Premise.result (p : Premise) (σ : Nat → Ix) (τ : Nat → Ty) :=
  normal (mixed (fun i => σ (p.offset+i)) τ (.family p.key p.args))

theorem leaf {p : Premise} {σ : Nat → Ix} {τ : Nat → Ty} {available : List Ty}
    (hit : p.result σ τ ∈ available) : Witness σ (p.table available) := by
  obtain ⟨r,h,ok⟩ := projected σ τ p.offset p.args
  exact ⟨r,List.mem_filterMap.mpr ⟨_,hit,by simp [Premise.result,mixed,normal,h]⟩,ok⟩

-- The planner stores distinct labels, but keeps the selected address
-- in the permutation. Dropping duplicate labels cannot remove a match.
theorem selected {s : PlanTree.Scope} {p : Premise} {σ : Nat → Ix} {τ : Nat → Ty}
    {demand js label} {i : Nat}
    (reads : Permutation.Matches s.supply demand js)
    (pos : demand[i]? = some label) (exact : label.ty = p.result σ τ) :
    Witness σ (p.table (s.supply.eraseDups.map PlanTree.Label.ty)) := by
  apply leaf (τ:=τ)
  rw [← exact]
  exact List.mem_map_of_mem (Permutation.mem_eraseDups.mpr (List.mem_of_getElem? (reads.hit pos)))

def work (t : Table) :=
  t.foldl (fun n r => r.foldl (fun m obs =>
    match obs with
    | .direct .. => m
    | .equation e => m + e.work) (n+1)) 0

private def resolve (known : Known) (slot : Nat) : Observation → Limit
  | .direct i x =>
    if (known[i]?.join).all (fun y => y.normal == x) then
      if i = slot then .exactly x else .any
    else .impossible
  | .equation e => e.solve known slot

private def narrow (known : Known) (slot : Nat) : Row → Limit
  | [] => .any
  | obs::rest => (resolve known slot obs).meet (narrow known slot rest)

private theorem narrow_keeps {σ : Nat → Ix} {known : Known} {r : Row}
    (ext : Extends σ known) (fits : Fits σ r) (i : Nat) :
    Limit.Allows (σ i).normal (narrow known i r) := by
  induction r with
  | nil => trivial
  | cons obs rest ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp fits
    apply Limit.meet_keeps _ (ih tail)
    cases obs with
    | equation e => exact Equation.keeps ext first i
    | direct j x =>
      change (σ j).normal = x at first
      have good : (known[j]?.join).all (fun y => y.normal == x) = true := by
        cases eq : known[j]?.join with
        | none => rfl
        | some y => exact beq_iff_eq.mpr ((ext _ _ eq).symm.trans first)
      by_cases eq : j = i <;> simp_all [resolve,Limit.Allows]

-- none means unrestricted. A single omitted occurrence in a viable
-- row suffices to leave this table silent about the slot.
private def possible (known : Known) (i : Nat) : Table → Option (List Ix)
  | [] => some []
  | r::rs =>
    match narrow known i r with
    | .any => none
    | .impossible => possible known i rs
    | .exactly y => return y :: (← possible known i rs)

private def meet : Option (List Ix) → Option (List Ix) → Option (List Ix)
  | none,ys => ys
  | xs,none => xs
  | some xs,some ys => some (xs.filter ys.contains)

def domain (known : Known) (i : Nat) : List Table → Option (List Ix)
  | [] => none
  | t::ts => meet (possible known i t) (domain known i ts)

def Allows (x : Ix) : Option (List Ix) → Prop
  | none => True
  | some xs => x ∈ xs

private theorem possible_keeps {σ : Nat → Ix} {known : Known} {t : Table}
    (ext : Extends σ known) (w : Witness σ t) (i : Nat) :
    Allows (σ i).normal (possible known i t) := by
  induction t with
  | nil => simp [Witness] at w
  | cons r rs ih =>
    obtain ⟨u,mem,fits⟩ := w
    rw [possible]
    rcases List.mem_cons.mp mem with rfl | rest
    · have ok := narrow_keeps ext fits i
      cases e : narrow known i u <;> cases possible known i rs <;>
        simp_all [Limit.Allows,Allows]
    · have tail := ih ⟨u,rest,fits⟩
      cases narrow known i r <;> cases eq : possible known i rs <;> simp_all [Allows]

private theorem meet_keeps {x : Ix} {xs ys}
    (a : Allows x xs) (b : Allows x ys) : Allows x (meet xs ys) := by
  cases xs <;> cases ys <;> simp_all [Allows,meet]

theorem domain_keeps {σ : Nat → Ix} {known : Known} {ts : List Table}
    (ext : Extends σ known) (all : ∀ t ∈ ts, Witness σ t) (i : Nat) :
    Allows (σ i).normal (domain known i ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    exact meet_keeps (possible_keeps ext first i) (ih rest)

-- A literal can enter the search only when every remaining support
-- agrees on that literal. Ambiguous constants are never enumerated.
def forced : Option (List Ix) → Option Ix
  | some (.lit n :: xs) => if xs.all (· == .lit n) then some (.lit n) else none
  | _ => none

-- Keep the lexical position and its possible linear charge together.
-- Absence of a charge can mean a reusable variable or a forced numeral.
abbrev Variables := List (Nat × Option Nat)

def eligible (q : Kernel.Grade) (vs : Variables) : Variables :=
  match q with
  | .one => vs
  | .many => vs.filter (·.2.isNone)
  | .zero => []

def reserve (vs : Variables) (levels : List Nat) : Variables :=
  vs.filter fun p => p.2.all fun l => !levels.contains l

theorem reserve_iff {vs : Variables} {j l levels} :
    (j,l) ∈ reserve vs levels ↔ (j,l) ∈ vs ∧ ∀ k, l = some k → k ∉ levels := by
  cases l <;> simp [reserve]

def consume (vs : Variables) : Option Nat → Variables
  | none => vs
  | some level => reserve vs [level]

-- An unrestricted variable survives every prior choice. Linear
-- slots must be paid exactly once and never enter a reusable site.
theorem remaining_iff {vs : Variables} {j l paid q} :
    (j,l) ∈ eligible q (consume vs paid) ↔
      (j,l) ∈ vs ∧ (q = .one ∨ q = .many ∧ l = none) ∧ (l = none ∨ l ≠ paid) := by
  cases q <;> cases paid <;> cases l <;> simp [eligible,consume,reserve] <;> grind

def choices (sources : Variables) (d : Option (List Ix)) :=
  let vars := sources.filterMap fun (i,l) =>
    if d.all (·.contains (.var i)) then some (Ix.var i,l) else none
  vars ++ (forced d).toList.map fun x => (x,none)

private theorem forced_lit {d x} (hit : forced d = some x) : ∃ n, x = .lit n := by
  unfold forced at hit
  split at hit <;> try contradiction
  split at hit <;> cases hit
  exact ⟨_,rfl⟩

theorem variable_iff {sources d j l} :
    (.var j,l) ∈ choices sources d ↔ (j,l) ∈ sources ∧ Allows (.var j) d := by
  constructor
  · intro hit
    rcases List.mem_append.mp hit with live | literal
    · obtain ⟨⟨k,r⟩,mem,yes⟩ := List.mem_filterMap.mp live
      dsimp only at yes
      split at yes <;> try contradiction
      rename_i ok
      cases yes
      exact ⟨mem,by cases d <;> simp_all [Allows]⟩
    · obtain ⟨x,h,eq⟩ := List.mem_map.mp literal
      obtain ⟨n,rfl⟩ := forced_lit (Option.mem_toList.mp h)
      cases eq
  · rintro ⟨inside,ok⟩
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨(j,l),inside,by cases d <;> simp_all [Allows]⟩

theorem keeps_level {σ : Nat → Ix} {known : Known} {ts : List Table} {i j l sources}
    (ext : Extends σ known) (all : ∀ t ∈ ts, Witness σ t)
    (live : (j,l) ∈ sources) (selected : (σ i).normal = .var j) :
    (.var j,l) ∈ choices sources (domain known i ts) := by
  have keep := domain_keeps ext all i
  rw [selected] at keep
  exact variable_iff.mpr ⟨live,keep⟩

theorem forced_eq {σ : Nat → Ix} {known : Known} {ts : List Table} {i x}
    (ext : Extends σ known) (all : ∀ t ∈ ts, Witness σ t)
    (fo : forced (domain known i ts) = some x) : (σ i).normal = x := by
  have keep := domain_keeps ext all i
  unfold forced at fo
  split at fo
  next n xs dom =>
    split at fo
    next same =>
      cases fo
      rw [dom] at keep
      rcases List.mem_cons.mp keep with eq | inside
      · exact eq
      · exact eq_of_beq (List.all_eq_true.mp same _ inside)
    · contradiction
  · contradiction

theorem literal_forced {σ : Nat → Ix} {known : Known} {ts : List Table} {i n l sources}
    (ext : Extends σ known) (all : ∀ t ∈ ts, Witness σ t)
    (hit : (.lit n,l) ∈ choices sources (domain known i ts)) :
    (σ i).normal = .lit n ∧ l = none := by
  rcases List.mem_append.mp hit with vars | literal
  · obtain ⟨⟨j,k⟩,_,eq⟩ := List.mem_filterMap.mp vars
    dsimp only at eq
    split at eq <;> cases eq
  obtain ⟨y,p,eq⟩ := List.mem_map.mp literal
  cases eq
  exact ⟨forced_eq ext all (Option.mem_toList.mp p),rfl⟩

#print axioms reserve_iff
#print axioms remaining_iff
#print axioms variable_iff
#print axioms forced_eq
#print axioms leaf
#print axioms selected
#print axioms Extends.set
#print axioms domain_keeps
#print axioms keeps_level
#print axioms literal_forced
end No.Pattern.Rigid

import PlanPrefix
import PlanNeutral
import PlanCapacity
import CompareText

/- The public source fixes the family of applications. An opening
   selects one derivation and the original linear input addresses.
   Every selected derivation in turn recovers those exact words. -/
namespace No.PlanTree
open Index Record Pattern

def Pinned (v : Values) (i : Nat) (slots : Slots) :=
  ∀ j k, slots[j]? = some (some k) → v (i+j) = k

structure Block (s : Scope) (goal : Ty) (i : Nat) where
  slots : Slots
  gates : List Gate
  term : Values → Proof
  inputs : Proof → Option (List Nat)
  sound : ∀ {v}, Pinned v i slots → Accept gates v →
    Complete s goal (term v) ∧ inputs (term v) = some (PermutationTape.payload v i slots)

private def pair {s : Scope} {a b i} (l : Block s a i)
    (r : Block s b (i+l.slots.length)) : Block s (.both a b) i :=
  ⟨l.slots ++ r.slots,l.gates ++ r.gates,
    fun v => .pair (l.term v) (r.term v),
    fun e => do
      let .pair x y := e | failure
      return (← l.inputs x) ++ (← r.inputs y), by
    intro v fixed ok
    obtain ⟨left,right⟩ := (independent v).mp ok
    obtain ⟨ls,rs⟩ := PermutationTape.split_fixed fixed
    obtain ⟨a,ea⟩ := l.sound ls left
    obtain ⟨b,eb⟩ := r.sound rs right
    exact ⟨closePair a b,by simp [ea,eb,PermutationTape.payload_append]⟩⟩

-- Site ordinals and linear addresses use different laws. Adjacent
-- blocks make the readback order explicit and let all candidate heads
-- share their arguments, including those containing further choices.
def assemble {s : Scope} {goal i} {h : ChoiceTape.Block} {b}
    (t : Route s goal)
    (heads : ChoiceTape.build t.bases i = some h)
    (ports : PermutationTape.build s.supply t.demand (i+h.slots.length) = some b) :
    Block s goal i :=
  ⟨h.slots ++ b.slots,h.gates ++ b.gates,
    fun v => t.fill (b.order v) (h.choices v),
    fun e => do
      let (js,es) ← t.positions e
      return (← h.inputs es) ++ (← b.inputs js),by
      intro v fixed pass
      obtain ⟨ls,rs⟩ := PermutationTape.split_fixed fixed
      obtain ⟨left,right⟩ := (independent v).mp pass
      have picks := ChoiceTape.sound heads ls left
      have assigned := PermutationTape.sound ports rs right
      obtain ⟨use,origin⟩ := t.filled assigned.1
        (assigned.2.symm.nodup List.nodup_range) picks
      unfold Permutation.powerSum at use
      rw [Permutation.weight assigned, assigned.2.length_eq,List.length_range,s.supply_length] at use
      refine ⟨use,?_⟩
      simp [origin,ChoiceTape.canonical heads ls left,
        PermutationTape.canonical ports rs right,PermutationTape.payload_append]⟩

-- Every legal filling of one planned tree has bounded words. These
-- cells work in any larger plan at the declared absolute offset.
theorem complete {s : Scope} {goal i js es} {h : ChoiceTape.Block} {b}
    (t : Route s goal)
    (heads : ChoiceTape.build t.bases i = some h)
    (ports : PermutationTape.build s.supply t.demand (i+h.slots.length) = some b)
    (reads : Permutation.Assigned s.supply t.demand js)
    (picks : ChoiceTape.Within t.bases es) :
    let r := assemble t heads ports
    ∃ full xs, r.inputs (t.fill js es) = some full ∧ Binds r.slots full xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept r.gates v ∧ r.term v = t.fill js es := by
  obtain ⟨lh,xh,eh,bh,rh,ph⟩ := ChoiceTape.complete heads picks
  obtain ⟨lp,xp,ep,bp,rp,pp⟩ := PermutationTape.complete ports reads
  refine ⟨lh ++ lp,xh ++ xp,?_,PermutationTape.bind_append bh bp,
    List.forall_mem_append.mpr ⟨rh,rp⟩,?_⟩
  · simp [assemble,(t.filled reads.1 (reads.2.symm.nodup List.nodup_range) picks).2,eh,ep]
  · intro v store
    obtain ⟨first,second⟩ := (Compare.stores_append ..).mp store
    rw [bh.width] at second
    obtain ⟨left,choices⟩ := ph v first
    obtain ⟨right,order⟩ := pp v second
    exact ⟨(independent v).mpr ⟨left,right⟩,by simp [assemble,choices,order]⟩

-- A table stores one row per feasible vector of type multiplicities.
-- The rows close over shared subplans. Their constructors prove the
-- forward and inverse laws once, without traversing the DAG on reuse.
private abbrev Table (α : Type) := Std.TreeMap (List Nat) α
private abbrev Offers (s : Scope) (goal : Ty) := Table (Route s goal)

private def insert {α β : Type} [DecidableEq β] {s : Scope}
    {Good : α → UseCount.Pair → Prop} {key : α → β}
    (t : Table (Tagged s Good key)) (profile : List Nat) (x : Tagged s Good key) :
    Work (Table (Tagged s Good key)) := do
  match t.get? profile with
  | none => return t.insert profile x
  | some old =>
    let some both := old.union x | failure
    return t.insert profile both

private def rows {α β : Type} {s : Scope} {Good : α → UseCount.Pair → Prop} {key : α → β}
    (t : Table (Tagged s Good key)) : Table (Row s Good) :=
  t.map (fun _ x => x.toRow)

-- Collect declaration offsets and the type classes once per lexical
-- scope. An exact constant only competes with a local of its own type.
private structure Inventory where
  labels : List Label
  variables : Rigid.Variables
  visible : List Label
  reserved : List Label
  hidden : Nat
  types : List Ty
  sources : Sources
  zero : List Nat
  limit : List Nat
  globals : List Declaration
  fixed : Array (List Declaration)
  generic : List Declaration
  projected : List Declaration

-- Keep the complete scope for readback. A reservation removes
-- multiplicities from the search, never a guessed physical address.
private def Inventory.withhold (inv : Inventory) (taken : List Label) : Inventory :=
  if taken.isEmpty then inv else
    let visible := Capacity.remove inv.visible taken
    let supply := visible.map Label.ty
    let levels := taken.filterMap fun | .index i => some i | _ => none
    { inv with
      variables := Rigid.reserve inv.variables levels
      reserved := taken ++ inv.reserved
      visible
      sources := {inv.sources with
        supply
        localTypes := supply.eraseDups
        capacity := Capacity.remove inv.sources.capacity taken}
      limit := counts inv.labels visible }

private def Inventory.reserve (inv : Inventory) (slots : List Nat) : Inventory :=
  inv.withhold (slots.map Label.index)

private def Inventory.closed (inv : Inventory) (s : Scope) : Inventory :=
  {inv with
    hidden := s.locals.length
    variables := Rigid.eligible .many inv.variables
    reserved := s.liveLevels.map Label.index
    visible := []
    sources := {inv.sources with supply := [], localTypes := [], capacity := []}, limit := inv.zero}

private def Inventory.localClass (inv : Inventory) (a : Ty) : Option Nat := do
  let first ← inv.types.idxOf? a
  guard ((inv.hidden == 0 && inv.reserved.isEmpty) || (inv.types.zip inv.limit).any fun (b,n) => a == b && n > 0)
  return first

-- Inspect the actual classes after reserving dependent arguments.
-- Multiplicities and addresses are still checked by the operand rows.
private def Inventory.capture (inv : Inventory) (a : Ty) : Option Ty := do
  if (inv.localClass a).isSome then return a
  let .both l r := a | failure
  let left ← inv.capture l
  guard (left = (← inv.capture r))
  return left
termination_by structural a

private def Inventory.exposed (inv : Inventory) (pins : List Nat) (ds : List Ty) : Bool :=
  let available := inv.reserve pins
  let missing := ds.filter fun a => (available.capture a).isNone
  missing.isEmpty || (missing.all polymorphic && ds.any fun a => !polymorphic a)

-- A single matching input cannot consume the rest of a full context.
-- In that case try a complete application of exactly those inputs.
private def Inventory.covers (inv : Inventory) (h : Heads) : Bool := Id.run do
  let ds := Port.demand h.inputs
  let some labels := ds.mapM (inv.reserve h.levels).capture | return inv.exposed h.levels ds
  let supply := (inv.labels.zip inv.limit).flatMap fun (a,n) => List.replicate n a.ty
  let need := List.replicate h.levels.length (Ty.base .nat) ++ labels
  return (Exchange.align supply need).isSome

-- A reusable operand keeps the lexical context and hides only the
-- outer linear addresses. New binders are pushed in front of that
-- suffix. An unrestricted lexical object can itself be an applied head.
private def inventory (s : Scope) (reserved : List Label := []) (hidden := 0) : Inventory := Id.run do
  let supply := s.supply
  let labels := supply.eraseDups
  let active := s.locals.length-hidden
  let types := labels.map Label.ty
  let localRoles := s.grades.take (s.objects.length+s.indices+s.types+s.motives)
  let grades := localRoles.filterMap fun | (.proof,q) => some q | _ => none
  let ns := localRoles.filterMap fun | (.index,q) => some q | _ => none
  -- A lexical index stays fixed when another operand pays a level.
  let reusable := ns.zipIdx.filterMap fun | (.many,i) => some (i,none) | _ => none
  let vars := s.liveLevels.map (fun l => (s.indices-l-1,some l)) ++ reusable
  let globals := assumptions s.objects grades ++ declarations s.globals s.objects.length s.ordinary
  let mut fixed := Array.replicate labels.length []
  let mut generic := []
  let mut projected := []
  for d in globals.reverse do
    match d.type with
    | .base .. | .family .. =>
      if let some j := types.idxOf? d.type then
        fixed := fixed.modify j (d::·)
    | .allTy .. | .pi .. =>
      if d.leaf then generic := d::generic
    | .both .. => if d.ordinary then projected := d::projected
    | _ => continue
  let inv : Inventory :=
    ⟨labels,vars,supply.take active,[],hidden,types,sources (supply.take active) globals,counts labels [],
      counts labels (supply.take active),
      globals,fixed,generic,projected⟩
  return inv.withhold reserved

private def within (xs ys : List Nat) :=
  (List.zipWith (fun x y => decide (x ≤ y)) xs ys).all id

private structure Child (s : Scope) where
  domain : Port
  ready : Ready s domain.ty
  offers : Offers s domain.ty
  height : Nat
  lo : List Nat
  hi : List Nat

-- Each operand chooses one row. Intersect all possible demands
-- before reserving anything for a sibling. This preserves the exact
-- multiplicities even if a declaration or grade changes the row.
structure Alternatives (s : Scope) where
  domain : Port
  routes : List (Route s domain.ty)

private def Child.alternatives {s : Scope} (c : Child s) : Alternatives s :=
  ⟨c.domain,c.offers.toList.map Prod.snd⟩

namespace Alternatives
variable {s : Scope}

def mandatory (supply : List Label) (xs : List (Alternatives s)) : List Label :=
  xs.flatMap fun x => x.routes.foldr (fun t rest => Capacity.meet t.demand rest) supply

-- Distinct addresses with the same type are intentionally treated
-- alike here. Their final owners are determined by the permutation.
inductive Filled : List (Alternatives s) → List Label → Prop
  | nil : Filled [] []
  | cons {x : Alternatives s} {t : Route s x.domain.ty} {e js xs labels} :
      t ∈ x.routes → t.Captures e js → Filled xs labels →
      Filled (x::xs) (js.filterMap (fun j => s.supply[j]?) ++ labels)

private theorem minimum {a : Ty} (supply : List Label) {t : Route s a}
    {ts : List (Route s a)} (selected : t ∈ ts) (l : Label) :
    (ts.foldr (fun r rest => Capacity.meet r.demand rest) supply).count l ≤ t.demand.count l := by
  induction ts with
  | nil => contradiction
  | cons u us ih =>
    rw [List.foldr_cons,Capacity.meet_count]
    rcases List.mem_cons.mp selected with rfl | later
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih later)

theorem forced {xs : List (Alternatives s)} {actual}
    (fill : Filled xs actual) (supply : List Label) (l : Label) :
    (mandatory supply xs).count l ≤ actual.count l := by
  induction fill with
  | nil => simp [mandatory]
  | @cons x t e js xs labels member used rest ih =>
    have labelsEq : js.filterMap (fun j => s.supply[j]?) = t.demand := by
      have each := congrArg (List.filterMap id) (Permutation.matches_iff.mp used.1)
      simpa [List.filterMap_map,Function.comp_def] using each
    simp only [mandatory,List.flatMap_cons,List.count_append,labelsEq]
    exact Nat.add_le_add (minimum supply member l) ih

-- The inventory can already carry tighter counts from an enclosing
-- application. Successive reservations compose without renumbering
-- the original addresses.
theorem retained {xs : List (Alternatives s)} {actual prior supply : List Label}
    (visible : List Label) (fill : Filled xs actual)
    (fits : ∀ l, prior.count l ≤ (Capacity.remove supply actual).count l) :
    ∀ l, prior.count l ≤ (Capacity.remainder supply (mandatory visible xs)).count l := by
  intro l
  have enough := fits l
  have bound := forced fill visible l
  rw [Capacity.remove_count] at enough
  rw [Capacity.remainder_count]
  omega

theorem remaining {xs : List (Alternatives s)} {actual prior supply ks js}
    (fill : Filled xs actual) (chosen : Permutation.Matches supply actual ks)
    (other : Permutation.Matches supply prior js) (disjoint : (js ++ ks).Nodup) :
    ∀ l, prior.count l ≤ (Capacity.remainder supply (mandatory supply xs)).count l :=
  retained supply fill (Capacity.fits_placement other chosen disjoint)

private theorem typed (keys : List Nat) (r : Nat × Nat) (xs : List Label) :
    (Markers.split keys (xs.map Label.ty)).1.count r =
      if r.1 ∈ keys then xs.count (.plain (Markers.render r)) else 0 := by
  induction xs with
  | nil => simp [Markers.split]
  | cons x xs ih =>
    have found : Markers.get keys x.ty = some r ↔
        r.1 ∈ keys ∧ x = .plain (Markers.render r) := by
      rw [Markers.get_iff]
      cases x <;> simp [Label.ty,Markers.render]
    cases h : Markers.get keys x.ty with
    | none =>
      by_cases key : r.1 ∈ keys
      · have diff : x ≠ .plain (Markers.render r) := fun eq =>
          Option.noConfusion (h.symm.trans (found.mpr ⟨key,eq⟩))
        simp [Markers.split,h,ih,key,diff]
      · simp [Markers.split,h,ih,key]
    | some v =>
      rw [h,Option.some.injEq] at found
      by_cases key : r.1 ∈ keys <;> simp [Markers.split,h,ih,List.count_cons,found,key]

-- Erasing address roles cannot discard any legal marker choice.
-- The bound applies to each family and lexical index separately.
theorem markers {xs : List (Alternatives s)} {actual prior supply : List Label}
    (visible : List Label) (fill : Filled xs actual)
    (fits : ∀ l, actual.count l + prior.count l ≤ supply.count l)
    (keys : List Nat) (r : Nat × Nat) :
    let capacity := Capacity.remainder supply (mandatory visible xs)
    (Markers.split keys (prior.map Label.ty)).1.count r ≤
      (Markers.split keys (capacity.map Label.ty)).1.count r := by
  dsimp only
  rw [typed,typed]
  split
  · exact retained visible fill (Capacity.fits fits) _
  · exact Nat.le_refl 0

end Alternatives

-- Convolve the child profiles. The first operand's live counts fix
-- the remaining counts at each total. Project both bounds into the
-- suffix before expanding it, including all forced reads.
private def arguments {s : Scope} (inv : Inventory) :
    List Nat → List Nat → (xs : List (Child s)) →
      Work (Table (Inputs s (xs.map Child.domain)))
  | lo,_,[] =>
    pure (if lo = inv.zero then ({} : Table _).insert inv.zero (noInputs s) else {})
  | lo,hi,x::xs => do
    unless within x.lo hi do return {}
    let rest ← arguments inv (List.zipWith (·-·) lo x.hi) (List.zipWith (·-·) hi x.lo) xs
    let mut table := {}
    for (left,y) in x.offers.toList do
      for (right,ys) in rest.toList do
        spend
        let total := List.zipWith (·+·) left right
        if within lo total && within total hi then
          if valid : x.domain.grade = .many → y.demand = [] then
            table ← insert table total (prepend inv.labels x.ready y valid ys)
    return rows table

-- Coordinates where an operand has genuine choice. At most one bit
-- per distinct local type, regardless of the number of occurrences.
private def varying {s : Scope} (x : Child s) : Nat :=
  (List.zip x.lo x.hi).foldr (fun (a,b) m => 2*m + if a = b then 0 else 1) 0

-- Connect operands only through variable multiplicities. Fixed uses
-- consume part of the supply but impose no coupling on other choices.
private def components {s : Scope} (xs : List (Child s)) :
    List (Nat × List (Child s)) :=
  xs.foldr (fun x groups =>
    let bits := varying x
    let (adjacent,rest) := groups.partition fun (mask,_) =>
      if bits = 0 then mask == 0 else (bits &&& mask) != 0
    let mask := adjacent.foldl (fun m p => m ||| p.1) bits
    (mask,x :: adjacent.flatMap Prod.snd)::rest) []

private def sumCounts {s : Scope} (inv : Inventory) (xs : List (Child s))
    (f : Child s → List Nat) :=
  xs.foldl (fun total x => List.zipWith (·+·) total (f x)) inv.zero

private structure Bundle (s : Scope) where
  domains : List Port
  heights : List Nat
  inputs : Inputs s domains

-- Under a fixed total every connected component has its own required
-- profile. Solve them separately, preserving independent ordinals and
-- avoiding a Cartesian table when unrelated types are interleaved.
private def factor {s : Scope} (inv : Inventory) (xs : List (Child s)) :
    Work (Option (Bundle s)) := do
  let low := sumCounts inv xs Child.lo
  let high := sumCounts inv xs Child.hi
  unless within low inv.limit && within inv.limit high do return none
  let free := (List.zipWith (·-·) inv.limit low).zipIdx
  let mut result : Bundle s := ⟨[],[],noInputs s⟩
  for (mask,group) in (components xs).reverse do
    let extra := free.map fun (n,i) => if mask.testBit i then n else 0
    let need := List.zipWith (·+·) (sumCounts inv group Child.lo) extra
    let some args := (← arguments inv need need group).get? need | return none
    result := ⟨group.map Child.domain ++ result.domains,group.map Child.height ++ result.heights,
      appendInputs args result.inputs⟩
  return some result

-- After factoring, the solver's order may differ from the first
-- declaration. The head checker verifies the composite exchange.
private def reorder (head : Heads) (ds : List Port) : Work Orders := do
  if ds = head.inputs then return head.orders
  let mut orders := {}
  for f in head.terms do
    spend
    let id := f.id
    let declared := Exchange.move (head.orders.getD id []) head.inputs
    if ds != declared then
      let some order := Exchange.align ds declared | failure
      orders := orders.insert id order
  return orders

private structure Family (s : Scope) where
  domains : List Port
  heights : List Nat
  rows : Table (Inputs s domains)

private def schedule {s : Scope} (inv : Inventory) (xs : List (Child s)) (full : Bool) :
    Work (Option (Family s)) := do
  if full then
    let some group ← factor inv xs | return none
    return some ⟨group.domains,group.heights,({} : Table _).insert inv.limit group.inputs⟩
  return some ⟨xs.map Child.domain,xs.map Child.height,← arguments inv inv.zero inv.limit xs⟩

-- Reusable index variables occupy the natural namespace. They have
-- neither a proof-variable number nor a linear permutation address.
private def indexVar (s : Scope) (i : Nat) (inside : i < s.indices)
    (allowed : Index.use .index s.grades i 0 = .skip) :
    Tagged s (Result s (.base .nat)) Telescope.stamp :=
  let e := Proof.natural (.var i)
  ⟨⟨[],[],fun _ _ => e,fun x => if x = e then some ([],[]) else none,by
    intro js es reads _ choices
    cases reads
    cases choices
    refine ⟨⟨by simp [e,Proof.fitsIn,Ix.fits,inside],rfl,?_⟩,by simp⟩
    simp only [e,Proof.flow,Ix.flow,allowed]
    exact .skip⟩,[Telescope.stamp e],by intros; exact List.mem_cons_self⟩

-- Recover the entire graded telescope from one immutable result
-- per distinct port. Every occurrence of a port sees the same table.
def expand {α : Type} (key : α → Port) (solved : List α) (ds : List Port) :=
  ds.mapM fun d => solved.find? fun x => key x == d

theorem expanded {α : Type} {key : α → Port} {solved xs : List α} {ds}
    (ok : expand key solved ds = some xs) :
    xs.map key = ds ∧ xs ⊆ solved ∧ ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → x = y := by
  have spec : xs.map key = ds ∧
      ∀ x ∈ xs, solved.find? (fun y => key y == key x) = some x := by
    induction ds generalizing xs with
    | nil => cases ok; simp
    | cons d ds ih =>
      simp [expand,List.mapM_cons,Option.bind_eq_some_iff] at ok
      obtain ⟨x,found,ys,rest,rfl⟩ := ok
      have same : key x = d := by simpa using List.find?_some found
      obtain ⟨rfl,all⟩ := ih rest
      simp [same,found]
      exact all
  obtain ⟨eq,pick⟩ := spec
  refine ⟨eq,fun _ h => List.mem_of_find?_eq_some (pick _ h),?_⟩
  intro x hx y hy same
  have first := pick x hx
  rw [same,pick y hy] at first
  exact (Option.some.inj first).symm

-- First solve ordinary inputs. A method can use only the remaining
-- capacity. Share a search within each group but count each occurrence
-- separately, even when the head has repeated domains.
private def operands {s : Scope} (inv : Inventory) (ports : List Port) (exhaust : Bool)
    (solve : Inventory → Bool → ∀ a, Work (Offers s a × Nat)) : Work (List (Child s)) := do
  let mut solved : List (Child s) := []
  for a in ports.eraseDups do
    if ready : Ready s a.ty then
      let (xs,h) ← if a.grade = .many then
          solve (inv.closed s) true a.ty <|> pure ({},1)
        else if polymorphic a.ty then
          solve inv exhaust a.ty <|> pure ({},1)
        else solve inv exhaust a.ty
      let lo := xs.keys.foldl (List.zipWith min) inv.limit
      let hi := xs.keys.foldl (List.zipWith max) inv.zero
      solved := ⟨a,ready,xs,h,lo,hi⟩::solved
    else failure
  return solved

-- Each repeated occurrence contributes its own mandatory reads,
-- even though its search is shared.
private def obligations {s : Scope} (inv : Inventory) (ports : List Port)
    (solved : List (Child s)) : Work (Option (List Label)) := do
  let some siblings := expand Child.domain solved ports | failure
  let options := siblings.map Child.alternatives
  for x in options do spend x.routes.length
  let held := Alternatives.mandatory inv.visible options
  unless within (counts inv.labels held) inv.limit do return none
  return some held

private def Inventory.afterDirect (inv : Inventory) (held : List Label) : Inventory :=
  let capacity := Capacity.remainder inv.sources.capacity held
  {inv with sources := {inv.sources with capacity}}

-- Direct siblings can constrain the multiplicities available to
-- another head. They leave all original lexical observations intact
-- and neither the search nor the bound fixes a physical address.
private def ordinaryInputs {s : Scope} (inv : Inventory) (ports : List Port) (exhaust : Bool)
    (solve : Inventory → Bool → ∀ a, Work (Offers s a × Nat)) :
    Work (Option (List (Child s))) := do
  let (direct,later) := if inv.sources.canReserve then
      ports.partition fun p => p.grade == .one && (inv.localClass p.ty).isSome
    else (ports,[])
  if direct.isEmpty || !later.any (·.grade == .one) then
    return some (← operands inv ports exhaust solve)
  let solved ← operands inv direct exhaust solve
  if solved.any (·.offers.isEmpty) then return none
  let some held ← obligations inv direct solved | return none
  let more ← operands (inv.afterDirect held) later exhaust solve
  return some (more ++ solved)

-- Do the scheduling and route construction after operand search.
-- Keeping this work out of the recursive descent bounds the stack
-- retained by each pending application, also in unoptimized builds.
private def addHead {s : Scope} {goal : Ty} {selections : Symbolic.Selections}
    (head : Heads) (residual : Inventory) (used : List Nat) (solved : List (Child s))
    (full : Bool) (table : Table (Symbolic.Alternative selections s goal)) (height : Nat) :
    Work (Table (Symbolic.Alternative selections s goal) × Nat) := do
  let mut table := table
  let mut height := height
  spend head.inputs.length
  let some children := expand Child.domain solved head.inputs | failure
  let some group ← schedule residual children full | return (table,height)
  let orders ← reorder head group.domains
  let h : Heads := ⟨head.levels,group.domains,head.terms.reverse,orders,none⟩
  if ok : accepted s goal h then
    if !group.rows.isEmpty && h.terms.any (fun term => s.objects.length+s.ordinary ≤ term.id) then
      modify fun st => {st with observed := true}
    for term in h.terms do
      let hs := Exchange.move (h.orders.getD term.id []) group.heights
      -- Markers can exchange across every fixed family occurrence.
      let hs := match head.symbolic with
        | none => hs
        | some o =>
          let fields := o.premises.zip hs
          let peak := fields.foldl (fun n (f,h) => if f.reference.isSome then max n h else n) 1
          fields.map fun (f,h) => if f.reference.isSome then peak else h
      height := max height (term.height hs)
    guard (height ≤ 256)
    for (profile,r) in group.rows.toList do
      let route ← match head.symbolic with
        | none => pure (Symbolic.ordinary selections (invoke ok r))
        | some o =>
          if law : selections.lookup o.id = some o.selection ∧ Symbolic.Legal s goal o group.domains then
            pure (Symbolic.route law.1 law.2 r)
          else failure
      table ← insert table (List.zipWith (·+·) used profile) route
  else failure
  return (table,height)

private def applications {s : Scope} (inv : Inventory) (goal : Ty) (heads : List Heads)
    (solve : Inventory → Bool → ∀ a, Work (Offers s a × Nat)) (full : Bool) : Work (Offers s goal × Nat) := do
  -- Split the natural class only at levels that a selected head
  -- actually mentions. A declaration outside this search has no effect.
  let requested := heads.foldl
    (fun m h => h.levels.foldl (fun m j => m ||| (1 <<< j)) m) s.precise
  if requested != s.precise then throwThe Refine ⟨requested⟩
  let selections := heads.filterMap fun h => h.symbolic.map fun o => (o.id,o.selection)
  let mut table : Table (Symbolic.Alternative selections s goal) := {}
  let mut height := 1
  if nat : goal = .base .nat then
    for (i,_) in Rigid.eligible .many inv.variables do
      if inside : i < s.indices then
        match valid : Index.use .index s.grades i 0 with
        | .skip =>
          spend
          table ← insert table inv.zero (Symbolic.ordinary selections (nat ▸ indexVar s i inside valid))
        | _ => failure
      else failure
  for head in heads do
    -- Specialization has already spent these exact index variables.
    -- Reserve their singleton classes before distributing the rest.
    let used := counts inv.labels (head.levels.map Label.index)
    unless within used inv.limit do continue
    let residual := inv.reserve head.levels
    let exhaust := full && (Port.demand head.inputs).length == 1
    let (methods,ordinary) := head.inputs.partition fun a =>
      a.grade == .one && polymorphic a.ty
    let some initial ← ordinaryInputs residual ordinary exhaust solve | continue
    let mut solved := initial
    if solved.any (·.offers.isEmpty) then continue
    if !methods.isEmpty then
      let some held ← obligations residual ordinary solved | continue
      let more ← operands (residual.withhold held) methods exhaust solve
      if more.any (·.offers.isEmpty) then continue
      solved := more ++ solved
    let (more,h) ← addHead head residual used solved full table height
    table := more
    height := h
  return (rows table,height)

-- A neutral starts at one actual binding. Projections
-- do not allocate slots. Specialization retains the typed eliminations
-- selected for that projected type and charges any fixed index reads.
private structure Candidate (s : Scope) (goal : Ty) where
  steps : List Step
  head : Neutral.Head s (Telescope.required goal steps)
  valid : coherent s goal steps

private def candidates {s : Scope} (inv : Inventory) (id : Nat) (goal : Ty) :
    (a : Ty) → Neutral.Head s a → List (Candidate s goal) → Work (List (Candidate s goal))
  | .both a b,h,out => do
    spend (dimensions (.both a b)).1
    if ready : Ready s (.both a b) then
      let left ← candidates inv id goal a (Neutral.project true h ready) out
      candidates inv id goal b (Neutral.project false h ready) left
    else failure
  | a,h,out => do
    spend (dimensions a).1
    let residual := inv.withhold h.demand
    let declarations := Pattern.declarations [a] id 1
    let groups ← select residual.sources declarations goal residual.variables residual.exposed
    let mut found := out
    for group in groups do
      if group.symbolic.isSome then continue
      for t in group.terms do
        spend (1 + t.steps.length)
        if valid : coherent s goal t.steps then
          if same : a = Telescope.required goal t.steps then
            found := ⟨t.steps,same ▸ h,valid⟩ :: found
    return found

private def liveHead (l : Label) : Bool :=
  match l.ty with
  | .arr .. | .both .. | .pi .. | .allTy .. => true
  | _ => false

-- Equal-typed live heads share a demand, never an address. The
-- permutation selects the actual position. Reusable positions instead
-- contribute one ordinary choice in their original lexical order.
private def localHeads (s : Scope) (inv : Inventory) (goal : Ty) :
    Work (List (Candidate s goal)) := do
  spend (inv.labels.length + inv.projected.length)
  let mut found := []
  for (t,n) in inv.labels.zip inv.limit do
    if n == 0 || !liveHead t then continue
    spend s.locals.length
    let some j := s.locals.idxOf? t.ty | failure
    let .localVar id := s.read j | failure
    found ← candidates inv id goal t.ty (Neutral.linear s t.ty) found
  let mut seen := []
  for d in inv.projected do
    if seen.contains d.type then continue
    spend inv.projected.length
    seen := d.type :: seen
    let ids := inv.projected.filterMap fun x => if x.type == d.type then some x.id else none
    let some h := Neutral.reusable s d.type ids | failure
    found ← candidates inv d.id goal d.type h found
  return found.reverse

private def addNeutral {s : Scope} {goal : Ty} (c : Candidate s goal)
    (inv : Inventory) (used : List Nat) (solved : List (Child s)) (full : Bool)
    (table : Table (Neutral.Alternative s goal)) (height : Nat) :
    Work (Table (Neutral.Alternative s goal) × Nat) := do
  let ports := Telescope.inputs c.steps
  spend (ports.length + c.steps.length)
  let some children := expand Child.domain solved ports | failure
  let some group ← schedule inv children full | return (table,height)
  let some ⟨order,eq⟩ := (Exchange.align group.domains ports).attach | failure
  let mut table := table
  for (profile,args) in group.rows.toList do
    spend
    let row := Neutral.invoke c.valid c.head (args.exchange order (Exchange.aligned eq))
    table ← insert table (List.zipWith (·+·) used profile) row
  let h := heightFrom c.steps (1 + c.head.path.length) (children.map Child.height)
  guard (h ≤ 256)
  return (table,max h height)

-- This group is opened only during completion of a missing plan.
-- Existing rows keep priority for their particular live profile.
private def extend {s : Scope} (inv : Inventory) (full : Bool) (goal : Ty)
    (child : Inventory → Bool → ∀ a, Work (Offers s a × Nat))
    (prior : Work (Offers s goal × Nat)) : Work (Offers s goal × Nat) := do
  let (old,h) ← prior
  if full && old.contains inv.limit then return (old,h)
  let choices ← localHeads s inv goal
  let requested := choices.foldl (fun ns c =>
    (Telescope.levels c.steps).foldl (fun m j => m ||| (1 <<< j)) ns) s.precise
  if requested != s.precise then throwThe Refine ⟨requested⟩
  let mut table := {}
  let mut height := h
  for c in choices do
    let used := c.head.demand ++ (Telescope.levels c.steps).map Label.index
    let counts := counts inv.labels used
    unless within counts inv.limit do continue
    let residual := inv.withhold used
    let inputs := Telescope.inputs c.steps
    let exhaust := full && (Port.demand inputs).length == 1
    let some solved ← ordinaryInputs residual inputs exhaust child | continue
    if solved.any (·.offers.isEmpty) then continue
    let (more,depth) ← addNeutral c residual counts solved full table height
    table := more
    height := depth
  if table.isEmpty then return (old,h)
  spend old.size
  let mut result := rows table
  for (d,r) in old.toList do result := result.insert d r
  return (result,height)

private def lower (down : Ty → Option Ty) : Label → Option Label
  | .plain a => return .plain (← down a)
  | .index i => some (.index i)

-- A new erased binder adds no address. Every demand must lower
-- through it and then lift back to exactly the same label.
private def discharge {s inner : Scope} {goal b : Ty} (inv : Inventory)
    (up : Ty → Ty) (down : Ty → Option Ty)
    (wrap : ∀ t : Route inner b, ∀ prior : List Label, prior.map (Label.map up) = t.demand → Formed s goal)
    (search : Work (Offers inner b × Nat)) : Work (Table (Formed s goal) × Nat) := do
  let (bodies,h) ← search
  guard (h < 256)
  let mut table := {}
  for t in bodies.values do
    spend
    let some prior := t.demand.mapM (lower down) | failure
    if order : prior.map (Label.map up) = t.demand then
      table := table.insert (counts inv.labels prior) (wrap t prior order)
    else failure
  return (table,h+1)

-- Both a reusable value and an introduction may inhabit a functional
-- premise. The empty profile handles the collision by proof syntax,
-- leaving nonempty captures and their original addresses untouched.
private def introductions {s : Scope} (inv : Inventory) (full : Bool) (goal : Ty)
    (build : Work (Table (Formed s goal) × Nat)) : Work (Offers s goal × Nat) := do
  let mut ids := []
  if !full || inv.limit == inv.zero then
    spend inv.globals.length
    ids := inv.globals.filterMap fun d =>
      if d.ordinary && d.type == goal then some d.id else none
  if ids.isEmpty then
    let (table,h) ← build
    return (rows table,h)
  let some refs := variables s goal ids | failure
  let (table,h) ← build <|> pure ({},1)
  return (rows (← insert table inv.zero refs),h)

private def addLocals {s : Scope} {goal} (inv : Inventory) (full : Bool)
    (table : Offers s goal) : Offers s goal := Id.run do
  let mut rows := table
  for a in inv.labels do
    if eq : a.ty = goal then
      let reads := counts inv.labels [a]
      if within reads inv.limit && (!full || reads == inv.limit) then
        rows := rows.insert reads (eq ▸ direct s a)
  return rows

-- Terminal values have no ordinary operands. They need no recursive
-- search, and still pass the usual grade and specialization checks.
private def terminal (s : Scope) (inv : Inventory) (full : Bool) (goal : Ty) :
    Work (Offers s goal × Nat) := do
  let heads ← select inv.sources inv.globals goal inv.variables inv.exposed true
  let (rows,h) ← applications inv goal heads (fun _ _ _ => failure) full
  return (addLocals inv full rows,h)

-- On a repeated goal only the original resources still available
-- count towards progress. A fresh method binder cannot replenish this
-- multiset. Renaming moves the goal and its labels together.
private abbrev Path := List (Ty × List Label)

private def liftPath (f : Ty → Ty) (path : Path) : Path :=
  path.map fun (a,xs) => (f a,xs.map (Label.map f))

private def enter (path : Path) (goal : Ty) (available : List Label) : Option Path := do
  let some earlier := path.lookup goal | return (goal,available)::path
  let kept := Capacity.meet earlier available
  guard (kept.length < earlier.length)
  return (goal,kept)::path

-- Record an actual lexical opportunity during formation. Neither
-- erased variables nor the hidden suffix of a reusable argument can
-- make a linear head available. Reserved inputs have already left
-- visible. Generated operators require their usual motive argument.
private def Inventory.opportunity (inv : Inventory) : Bool :=
  !inv.projected.isEmpty || inv.visible.any liveHead

private def withHeads {s : Scope} (fresh : Bool) (inv : Inventory) (full : Bool) (goal : Ty)
    (child : Inventory → Bool → ∀ a, Work (Offers s a × Nat))
    (prior : Work (Offers s goal × Nat)) : Work (Offers s goal × Nat) := do
  let st ← get
  if fresh then
    match st.completion with
    | .idle => if inv.opportunity then set {st with completion := .requested}
    | .active => if inv.opportunity then return ← extend inv full goal child prior
    | _ => pure ()
  prior

private def solve : Nat → (s : Scope) → Inventory → Path → Bool →
    (goal : Ty) → Work (Offers s goal × Nat)
  | 0,_,_,_,_,_ => failure
  | depth+1,s,inv,path,full,goal => do
    let (size,height) := dimensions goal
    guard (height ≤ 256)
    spend size
    let next := enter path goal inv.visible
    let inside := next.getD path
    let child := fun available => solve depth s available inside
    withHeads next.isSome inv full goal child <| do
    if let some j := inv.localClass goal then
      -- A direct input can compete with a fully specialized head.
      -- The latter may already have consumed dependent indices.
      let mut table : Offers s goal := {}
      let mut height := 1
      if !full then
        let exact := inv.fixed[j]?.getD []
        let candidates := exact.merge inv.generic (fun x y => x.id ≤ y.id)
        let found ← select inv.sources candidates goal inv.variables inv.exposed true
        let (alternatives,h) ← applications inv goal found child false
        table := alternatives
        height := h
      table := addLocals inv full table
      if full && table.isEmpty && next.isSome then
        let found ← select inv.sources inv.globals goal inv.variables inv.exposed
        return ← applications inv goal (found.filter inv.covers) child true
      return (table,height)
    let leaves (goal : Ty) : Work (Offers s goal × Nat) := do
      let found ← select inv.sources inv.globals goal inv.variables inv.exposed true
      applications inv goal found child full
    if next.isNone then
      -- A sibling can have zero minimum when it can also use a
      -- constant. Fresh inputs still enable a direct application,
      -- with no reopening of any recursive premise search.
      let finish : Work (Offers s goal × Nat) := do
        let some earlier := path.lookup goal | failure
        guard ((Capacity.meet inv.visible earlier).length < inv.visible.length)
        let found ← select inv.sources inv.globals goal inv.variables inv.exposed
        let result ← applications inv goal found (terminal s) full
        guard (!result.1.isEmpty)
        return result
      let result ← finish <|> leaves goal
      guard (!result.1.isEmpty)
      return result
    match goal with
    | .arr .one a b => introductions inv full (.arr .one a b) do
      guard (s.locals.length < 256)
      let (bodies,h) ← solve depth (s.obj a) (inventory (s.obj a) inv.reserved inv.hidden) inside full b
      guard (h < 256)
      let mut table : Table (Formed s (.arr .one a b)) := {}
      for t in bodies.values do
        spend
        let some c := abstractInput (.plain a) t.demand | continue
        if dom : c.domain = .plain a then
          if order : Exchange.move c.order (c.domain::c.captures) = t.demand then
            table := table.insert (counts inv.labels c.captures) (introduced (bindObject c t dom order) (by intros; rfl))
          else failure
        else failure
      return (table,h+1)
    | .arr q a b => introductions inv full (.arr q a b) do
      if hq : q ≠ .one then
        let inner := s.underObject q a hq
        let (bodies,h) ← solve depth inner (inventory inner inv.reserved inv.hidden) inside full b
        guard (h < 256)
        let mut table : Table (Formed s (.arr q a b)) := {}
        for t in bodies.values do
          spend
          table := table.insert (counts inv.labels t.demand) (introduced (bindUntracked hq t) (by intros; rfl))
        return (table,h+1)
      else failure
    | .pi .one b => introductions inv full (.pi .one b) do
      guard (s.locals.length < 256)
      let (bodies,h) ← solve depth (s.underIndex .one) (inventory (s.underIndex .one)
        (inv.reserved.map (Label.map weaken)) inv.hidden)
        (liftPath weaken inside) full b
      guard (h < 256)
      let mut table : Table (Formed s (.pi .one b)) := {}
      for t in bodies.values do
        spend
        let some prior := t.demand.mapM (lower IndexEvents.strengthen?) | failure
        let some c := abstractInput s.fresh prior | continue
        if dom : c.domain = s.fresh then
          if order : (Exchange.move c.order (c.domain::c.captures)).map (Label.map weaken) = t.demand then
            table := table.insert (counts inv.labels c.captures) (introduced (bindIndex c t dom order) (by intros; rfl))
          else failure
        else failure
      return (table,h+1)
    | .pi q b => introductions inv full (.pi q b) do
      if hq : q ≠ .one then
        let inner := s.underIndex q
        let available := inventory inner (inv.reserved.map (Label.map weaken)) inv.hidden
        discharge inv weaken IndexEvents.strengthen?
          (fun t xs eq => introduced (introUntracked hq t xs eq) (by intros; rfl))
          (solve depth inner available (liftPath weaken inside) full b)
      else failure
    | .allTy b => introductions inv full (.allTy b) do
      let inner := s.underType
      let available := inventory inner (inv.reserved.map (Label.map weakenTy)) inv.hidden
      discharge inv weakenTy (lowerType 0 1 0)
        (fun t xs eq => introduced (introType t xs eq) (by intros; rfl))
        (solve depth inner available (liftPath weakenTy inside) full b)
    | .allMotive k b => introductions inv full (.allMotive k b) do
      let inner := s.underMotive
      let available := inventory inner (inv.reserved.map (Label.map weakenMotive)) inv.hidden
      discharge inv weakenMotive (lowerType 1 0 0)
        (fun t xs eq => introduced (introMotive k t xs eq) (by intros; rfl))
        (solve depth inner available (liftPath weakenMotive inside) full b)
    | .both a b => introductions inv full (.both a b) do
      let (l,hl) ← child inv full a
      let (r,hr) ← child inv full b
      let h := max hl hr
      guard (h < 256)
      let mut table : Table (Formed s (.both a b)) := {}
      for (profile,x) in l.toList do
        spend
        let some y := r.get? profile | continue
        match eq : Exchange.align x.demand y.demand with
        | none => failure
        | some order =>
          table := table.insert profile (introduced (share x y order (Exchange.aligned eq)) (by intros; rfl))
      return (table,h+1)
    | target =>
      let allHeads := do
        let found ← select inv.sources inv.globals target inv.variables inv.exposed
        applications inv target found child full
      -- An unresolved producer need not invalidate a known closed
      -- constant. Prefer the combined alternatives when available.
      if full && inv.limit == inv.zero then allHeads <|> leaves target else allHeads

-- Retain the chosen route's address problem, not its solutions. A
-- private request supplies a tail so pair concatenation visits each
-- emitted word only once. The verifier never needs to run this function.
abbrev Draft := List Nat → Option (List Nat)

def firstLeaf (supply demand : List Label) (heads : ChoiceTape.Block)
    (ports : PermutationTape.Block) (tail : List Nat) : Option (List Nat) := do
  let digits ← Exchange.align supply demand
  let js := Exchange.move digits (List.range supply.length)
  let inputs ← ports.inputs js
  return ChoiceTape.first heads.slots ++ (inputs ++ tail)

def firstPair (l r : Draft) (tail : List Nat) := (r tail).bind l

inductive Introduction : (Proof → Proof) → Prop where
  | lam (q) : Introduction (.lam q)
  | index (q) : Introduction (.intro q)
  | typeVar : Introduction .introTy
  | motive : Introduction .introMotive

-- This trace is proof-only. Every leaf refers to the original Route,
-- including its pinned reads, coupled ordinals and lexical labels.
inductive Placement : Nat → Slots → List Gate → (Values → Proof) → Draft → Prop where
  | leaf {s a i h b} (r : Route s a)
      (heads : ChoiceTape.build r.bases i = some h)
      (ports : PermutationTape.build s.supply r.demand (i+h.slots.length) = some b) :
      Placement i (h.slots ++ b.slots) (h.gates ++ b.gates)
        (fun v => r.fill (b.order v) (h.choices v)) (firstLeaf s.supply r.demand h b)
  | both {i sl gl fl l sr gr fr r} :
      Placement i sl gl fl l → Placement (i+sl.length) sr gr fr r →
      Placement i (sl ++ sr) (gl ++ gr) (fun v => .pair (fl v) (fr v)) (firstPair l r)
  | bind {i slots gates term d f} : Introduction f → Placement i slots gates term d →
      Placement i slots gates (fun v => f (term v)) d

-- All occurrences of a proof are fixed by one private opening, even
-- if the enclosing plan supplies additional slots outside this block.
def Block.Realizes {s : Scope} {a i} (b : Block s a i) (e : Proof) :=
  ∃ ws xs, Binds b.slots ws xs ∧ (∀ x ∈ xs, x < 2^256) ∧
    ∀ v, Compare.Stores v i xs → Accept b.gates v ∧ b.term v = e

private structure PlacedBlock (s : Scope) (goal : Ty) (i : Nat) extends Block s goal i where
  draft : Draft
  valid : Placement i slots gates term draft
  packed : Unit → Packed s goal
  realizes : ∀ {e}, (packed ()).Member e → toBlock.Realizes e
  covers : ∀ {v}, Pinned v i slots → Accept gates v → (packed ()).Member (term v)

private def placed {s : Scope} {goal i} {h : ChoiceTape.Block} {b}
    (t : Route s goal)
    (heads : ChoiceTape.build t.bases i = some h)
    (ports : PermutationTape.build s.supply t.demand (i+h.slots.length) = some b) :
    PlacedBlock s goal i :=
  ⟨assemble t heads ports,firstLeaf s.supply t.demand h b,.leaf t heads ports,
    fun _ => Packed.leaf t (PermutationTape.build_perm ports),by
      intro e mem
      obtain ⟨js,es,reads,picks,rfl⟩ := Packed.leaf_iff.mp mem
      obtain ⟨ws,xs,_,ok⟩ := complete t heads ports reads picks
      exact ⟨ws,xs,ok⟩,by
      intro v pins ok
      obtain ⟨ls,rs⟩ := PermutationTape.split_fixed pins
      obtain ⟨l,r⟩ := (independent v).mp ok
      exact Packed.leaf_iff.mpr ⟨_,_,PermutationTape.sound ports rs r,
        ChoiceTape.sound heads ls l,rfl⟩⟩

-- Each introduction acts identically on the arithmetic decoder and
-- on the optional ordinal view. Keep the sort, grade and lexical order.
private def lifted {s inner : Scope} {a b i} (child : PlacedBlock inner b i)
    (wrap : Proof → Proof) (unwrap : Proof → Option Proof)
    (back : ∀ x, unwrap (wrap x) = some x)
    (deeper : ∀ x, introCount (wrap x) = introCount x + 1)
    (tag : Introduction wrap)
    (close : ∀ {x}, Complete inner b x → Complete s a (wrap x)) :
    PlacedBlock s a i :=
  ⟨⟨child.slots,child.gates,fun v => wrap (child.term v),
    fun e => (unwrap e).bind child.inputs,by
      intro v pins ok
      have cert := child.sound pins ok
      exact ⟨close cert.1,by simp [back,cert.2]⟩⟩,
    child.draft,.bind tag child.valid,
    fun _ => Packed.bind (child.packed ()) wrap unwrap back deeper close,by
      intro e mem
      obtain ⟨x,next,rfl⟩ := Packed.bind_iff.mp mem
      obtain ⟨ws,xs,inside,range,ok⟩ := child.realizes next
      exact ⟨ws,xs,inside,range,fun v atV => ⟨(ok v atV).1,congrArg wrap (ok v atV).2⟩⟩,by
      intro v pins ok
      exact Packed.bind_iff.mpr ⟨_,child.covers pins ok,rfl⟩⟩

private def together {s : Scope} {a b i} (l : PlacedBlock s a i)
    (r : PlacedBlock s b (i+l.slots.length)) : PlacedBlock s (.both a b) i :=
  ⟨pair l.toBlock r.toBlock,firstPair l.draft r.draft,.both l.valid r.valid,
    fun _ => Packed.pair (l.packed ()) (r.packed ()),by
      intro e mem
      obtain ⟨x,y,u,w,rfl⟩ := Packed.pair_iff.mp mem
      obtain ⟨a,xs,bx,rx,lx⟩ := l.realizes u
      obtain ⟨b,ys,by',ry,ly⟩ := r.realizes w
      refine ⟨a++b,xs++ys,PermutationTape.bind_append bx by',
        List.forall_mem_append.mpr ⟨rx,ry⟩,?_⟩
      intro v held
      obtain ⟨left,right⟩ := (Compare.stores_append ..).mp held
      rw [bx.width] at right
      exact ⟨(independent v).mpr ⟨(lx v left).1,(ly v right).1⟩,
        by simp [pair,(lx v left).2,(ly v right).2]⟩,by
      intro v pins ok
      obtain ⟨ls,rs⟩ := PermutationTape.split_fixed pins
      obtain ⟨x,y⟩ := (independent v).mp ok
      exact Packed.pair_iff.mpr ⟨_,_,l.covers ls x,r.covers rs y,rfl⟩⟩

private def precision {s : Scope} {a i mask} (b : PlacedBlock {s with precise := mask} a i) :
    PlacedBlock s a i :=
  ⟨⟨b.slots,b.gates,b.term,b.inputs,b.sound⟩,b.draft,b.valid,fun _ =>
    let c := b.packed ()
    ⟨c.depth,c.bases,c.fill,c.read,c.valid⟩,b.realizes,b.covers⟩

private def planBody (s : Scope) (goal : Ty) (i : Nat) : Work (PlacedBlock s goal i) := do
  guard (s.locals.length ≤ 256)
  guard (inBounds goal && s.locals.all inBounds && s.globals.all inBounds)
  let inv := inventory s
  let (table,_) ← solve 256 s inv [] true goal
  let some t := table.get? inv.limit | failure
  match heads : ChoiceTape.build t.bases i with
  | none => failure
  | some h =>
    let supply := s.supply
    match ports : PermutationTape.build supply t.demand (i+h.slots.length) with
    | none => failure
    | some b => return placed (b:=b) t heads ports

-- A more precise label changes the permutation supply, but neither
-- the lexical context nor the meaning of a complete proof. Each retry
-- adds levels and spends from the same budget as the previous pass.
private def body (s : Scope) (goal : Ty) (i : Nat) : Work (PlacedBlock s goal i) := do
  let rec attempt : Nat → Nat → Work (PlacedBlock s goal i)
    | 0,_ => failure
    | fuel+1,precise =>
      tryCatchThe Refine (do
        let b ← planBody {s with precise} goal i
        return precision b) (fun more => do
        guard (precise < more.levels)
        attempt fuel more.levels)
  attempt ((← get).remaining+1) s.precise

-- Each alternative must consume the entire scope. Build the two
-- blocks independently; in particular, neither can borrow a read from
-- its sibling. The binder wrappers require no arithmetic slots.
private def build : Nat → (s : Scope) → (goal : Ty) → (i : Nat) → Work (PlacedBlock s goal i)
  | 0,_,_,_ => failure
  | n+1,s,.arr .one a b,i => do
    return lifted (← build n (s.obj a) b i) (.lam .one)
      (fun | .lam .one t => some t | _ => none)
      (fun _ => rfl) (fun _ => rfl) (.lam .one) closeObject
  | n+1,s,.arr q a b,i => do
    if hq : q ≠ .one then
      return lifted (← build n (s.underObject q a hq) b i) (.lam q)
        (fun | .lam r t => if r = q then some t else none | _ => none)
        (by simp) (fun _ => rfl) (.lam q) (closeUntracked hq)
    else failure
  | n+1,s,.allTy b,i => do
    return lifted (← build n s.underType b i) .introTy
      (fun | .introTy t => some t | _ => none)
      (fun _ => rfl) (fun _ => rfl) .typeVar closeType
  | n+1,s,.allMotive k b,i => do
    return lifted (← build n s.underMotive b i) .introMotive
      (fun | .introMotive t => some t | _ => none)
      (fun _ => rfl) (fun _ => rfl) .motive (closeMotive (k:=k))
  | n+1,s,.pi q b,i => do
    return lifted (← build n (s.underIndex q) b i) (.intro q)
      (fun | .intro r t => if r = q then some t else none | _ => none)
      (by simp) (fun _ => rfl) (.index q) closeIndex
  | n+1,s,.both a b,i => do
    let l ← build n s a i
    return together l (← build n s b (i+l.slots.length))
  | _+1,s,a,i => body s a i

structure Program (h : EventText.Header) where
  declarations : List Ty
  target : Ty
  expanded : Bool
  source : IndexEvents.profile h (if expanded then h.projections else []) = some (declarations,target)
  fits : (declarations.map normal).all (Ty.fits 0) && (normal target).fits 0
  tree : Block (outer (declarations.map normal) h.objects.length) (normal target) 0

abbrev Picker := Unit → Option (List Nat)

def Origin {h : EventText.Header} (p : Program h) (pick : Picker) : Prop :=
  ∃ d, Placement 0 p.tree.slots p.tree.gates p.tree.term d ∧ pick = (fun _ => d [])

private structure Offered (h : EventText.Header) where
  program : Program h
  pick : Picker
  origin : Origin program pick

-- Readback of a successful old block and realization of a code go
-- in opposite directions. Neither implication needs to enumerate the
-- orders, or to evaluate the source-only picker.
private theorem PlacedBlock.exact {s : Scope} {a i} {e : Proof} (t : PlacedBlock s a i) :
    (t.packed ()).Member e ↔ t.toBlock.Realizes e := by
  refine ⟨t.realizes,?_⟩
  rintro ⟨ws,xs,bind,_,ok⟩
  let v := fun j => xs[j-i]?.getD 0
  have stored : Compare.Stores v i xs := by
    rw [Compare.stores_values]
    intro j lt
    simp [v,List.getElem?_eq_getElem lt]
  have fixed : Pinned v i t.slots := by
    intro j k hit
    have actual := Scalar.constant bind hit
    simpa [v,values] using actual
  obtain ⟨accept,rfl⟩ := ok v stored
  exact t.covers fixed accept

private structure Extension {s : Scope} {a} (old : PlacedBlock s a 0)
    (short : List Proof) where
  next : PlacedBlock s a 0
  exact : ∀ e, next.toBlock.Realizes e ↔ old.toBlock.Realizes e ∨ e ∈ short

private def augment {h : EventText.Header} {Γ : List Ty} {a}
    (t : PlacedBlock (outer (Γ.map normal) h.objects.length) (normal a) 0) :
    Option (Extension t (Prefix.options h Γ a (t.packed ()).depth)) := do
  let b := t.packed ()
  guard (Pattern.boundedProduct b.bases 1).isSome
  let ⟨xs,found⟩ ← (Prefix.collect h Γ a b.depth).attach
  let ⟨both,joined⟩ ← ((Prefix.original b).union (Prefix.forwarded xs)).attach
  let ⟨c,heads⟩ ← (ChoiceTape.build both.bases 0).attach
  let ⟨d,ports⟩ ← (PermutationTape.build (outer (Γ.map normal) h.objects.length).supply
    both.demand (0+c.slots.length)).attach
  let next := placed (b:=d) both.toRow heads ports
  return ⟨next,by
    intro e
    rw [← next.exact,← t.exact]
    change (Packed.leaf both.toRow (PermutationTape.build_perm ports)).Member e ↔ b.Member e ∨ _
    rw [Packed.leaf_iff,Prefix.union_iff joined,Prefix.collected found]⟩

-- Public description of the representation change. Both programs
-- expose exactly the same declaration slots and target. The only new
-- inhabitants of the second block are explicitly annotated prefixes.
structure Program.Extension {h : EventText.Header} (old next : Program h) : Prop where
  same : old.declarations = next.declarations ∧ old.target = next.target ∧
    old.expanded = false ∧ next.expanded = false
  oldOrigin : ∃ pick, Origin old pick
  newOrigin : ∃ pick, Origin next pick
  previous : ∀ {v}, Pinned v 0 old.tree.slots → Accept old.tree.gates v →
    old.tree.Realizes (old.tree.term v)
  current : ∀ {v}, Pinned v 0 next.tree.slots → Accept next.tree.gates v →
    next.tree.Realizes (next.tree.term v)
  exact : ∃ n, ∀ e, next.tree.Realizes e ↔ old.tree.Realizes e ∨
    e ∈ Prefix.options h old.declarations old.target n

private structure Found (h : EventText.Header) where
  original : Offered h
  more : Unit → Option {next : Offered h // original.program.Extension next.program}

private def offer {h : EventText.Header} {Γ : List Ty} {a} {expanded : Bool}
    (source : IndexEvents.profile h (if expanded then h.projections else []) = some (Γ,a))
    (ok : (Γ.map normal).all (Ty.fits 0) && (normal a).fits 0)
    (t : PlacedBlock (outer (Γ.map normal) h.objects.length) (normal a) 0) : Offered h :=
  ⟨⟨Γ,a,expanded,source,ok,t.toBlock⟩,fun _ => t.draft [],t.draft,t.valid,rfl⟩

private def forwardable : Ty → Bool
  | .arr .. | .allTy .. | .pi .. => true
  | _ => false

private def formals : Args → Option (List Nat)
  | .nil => some []
  | .nat (.var i) xs => return i :: (← formals xs)
  | _ => none

-- A data subject must be an exposed local, with distinct natural
-- variables as indices. Avoid generating projected signatures for
-- unrelated inputs, even in the presence of many data blocks.
private def watch (h : EventText.Header) : List Ty → Bool := Id.run do
  if h.data.isEmpty then return fun _ => false
  let mut atoms : Std.HashSet Nat := {}
  let mut families : Std.HashSet Nat := {}
  for d in h.data do
    if !d.params.all (· == .nat) then continue
    match d.head with
    | .atom i => atoms := atoms.insert i
    | .head i => families := families.insert i
    | _ => continue
  return fun xs => xs.any fun
    | .base (.atom i) => atoms.contains i
    | .family i args => families.contains i && (formals args).any fun js => decide js.Nodup
    | _ => false

private def attempt (h : EventText.Header) (expanded : Bool) (budget : Budget) :
    Option (Found h) × Budget :=
  match source : IndexEvents.profile h (if expanded then h.projections else []) with
  | none => (none,budget)
  | some (Γ,a) =>
    if ok : (Γ.map normal).all (Ty.fits 0) && (normal a).fits 0 then
      let job := build 256 (outer (Γ.map normal) h.objects.length) (normal a) 0
      let (tree,done) := Pattern.run job budget
      (tree.map (fun t => ⟨offer (expanded:=expanded) source ok t,fun _ => do
        if ordinary : expanded = false then
          guard h.data.isEmpty
          guard (forwardable a)
          guard ((Γ.map normal).contains (normal a))
          let enlarged ← augment (h:=h) (Γ:=Γ) (a:=a) t
          let next := offer (expanded:=expanded) source ok enlarged.next
          return ⟨next,⟨⟨rfl,rfl,ordinary,ordinary⟩,⟨_,t.draft,t.valid,rfl⟩,
            ⟨_,next.origin⟩,fun pins pass => t.realizes (t.covers pins pass),
            fun pins pass => enlarged.next.realizes (enlarged.next.covers pins pass),
            ⟨_,enlarged.exact⟩⟩⟩
        failure⟩),done)
    else (none,budget)

-- Form both subject policies in their existing order. Carry all
-- unused work and any live expression request to the end of the pass.
private def form (h : EventText.Header) (remaining : Nat) (mode : Computed)
    (completion : Completion := .idle) :
    Option (Found h) × Option (Found h) × Budget :=
  let (ordinary,first) := attempt h false ⟨remaining,watch h,false,mode,completion⟩
  if first.observed && first.remaining > 0 then
    let (combined,last) := attempt h true {first with watch := fun _ => false, observed := false}
    (if last.observed then combined else none,ordinary,last)
  else (none,ordinary,first)

-- Enable live arithmetic only when no previous program was formed.
-- This decision precedes serialization and cannot observe an opening.
private def previous (h : EventText.Header) :
    Option (Found h) × Option (Found h) × Budget :=
  let (combined,ordinary,last) := form h 16384 .scan
  match combined,ordinary,last.computed with
  | none,none,.needed =>
    if last.remaining > 0 then form h last.remaining .active last.completion
    else (none,none,last)
  | _,_,_ => (combined,ordinary,last)

-- Complete a missing ordinary plan once, retaining the residual
-- budget and computed-index support. No emission or opening failure
-- can activate this rule group.
private def priorOffers (h : EventText.Header) : Option (Found h) × Option (Found h) :=
  let (combined,ordinary,last) := previous h
  match combined,ordinary,last.completion with
  | none,none,.requested =>
    if last.remaining > 0 then
      let (result,done) := attempt h false
        {last with completion := .active,computed := .active,watch := fun _ => false}
      match done.completion with
      | .blocked => (none,none)
      | _ => (none,result)
    else (none,none)
  | _,_,_ => (combined,ordinary)

private theorem formed {h : EventText.Header} {combined ordinary last}
    (old : previous h = (combined,ordinary,last))
    (available : combined.isSome ∨ ordinary.isSome) :
    priorOffers h = (combined,ordinary) := by
  rw [priorOffers,old]
  cases combined <;> cases ordinary <;> first | rfl | simp at available

-- An available combined program keeps its original priority. Only
-- an ordinary placement can add a prefix family. If the enlarged
-- family cannot be emitted, the original plan is still available at
-- this same source-only boundary, before any opening is supplied.
private def offers (h : EventText.Header) : Option (Offered h) × Option (Offered h) :=
  match priorOffers h with
  | (none,some t) => ((t.more ()).map Subtype.val,some t.original)
  | (both,prior) => (both.map Found.original,prior.map Found.original)

def compileWith {α : Type} (h : EventText.Header)
    (finish : (p : Program h) → (pick : Picker) → Origin p pick → Option α) : Option α := do
  let emit := fun c : Offered h => finish c.program c.pick c.origin
  let (combined,ordinary) := offers h
  if let some result := combined.bind emit then return result
  ordinary.bind emit

def compile {α : Type} (h : EventText.Header) (finish : Program h → Option α) : Option α :=
  compileWith h (fun p _ _ => finish p)

-- Forgetting a dormant producer preserves both selection attempts,
-- including rejection of a combined layout at serialization.
theorem compile_map {α β : Type} {h : EventText.Header}
    {finish : (p : Program h) → (pick : Picker) → Origin p pick → Option α}
    {f : α → β} {g : Program h → Option β}
    (same : ∀ p pick ok, (finish p pick ok).map f = g p) :
    (compileWith h finish).map f = compile h g := by
  have atOffer (o : Option (Offered h)) :
      o.bind (fun c => g c.program) =
        (o.bind (fun c => finish c.program c.pick c.origin)).map f := by
    cases o with
    | none => rfl
    | some c => exact (same _ _ _).symm
  unfold compile compileWith
  simp only [atOffer]
  split
  · rename_i h; rw [h]; rfl
  · rename_i fail
    have no := Option.eq_none_iff_forall_not_mem.mpr fail
    rw [no]
    rfl

-- Compare selection at the same publication boundary. In particular
-- the original second offer still wins if the first fails to emit.
def prior (h : EventText.Header) (finish : Program h → Option (Program h)) : Option (Program h) := do
  let (combined,ordinary) := priorOffers h
  if let some p := combined.bind (fun o => finish o.original.program) then return p
  ordinary.bind (fun o => finish o.original.program)

theorem retained {h : EventText.Header} {finish : Program h → Option (Program h)}
    (identity : ∀ p q, finish p = some q → p = q) {p}
    (hit : prior h finish = some p) :
    ∃ q, compile h finish = some q ∧ (p = q ∨ p.Extension q) := by
  unfold prior at hit
  unfold compile compileWith offers
  cases eq : priorOffers h with
  | mk l r =>
    rw [eq] at hit
    cases l with
    | some left =>
      refine ⟨p,?_,.inl rfl⟩
      cases k : finish left.original.program <;> cases r <;> simp [k] at hit ⊢ <;> exact hit
    | none =>
      cases r with
      | none => contradiction
      | some right =>
        change finish right.original.program = some p at hit
        have same := identity _ _ hit
        subst p
        cases new : right.more () with
        | none => exact ⟨_,by simp [new,hit],.inl rfl⟩
        | some enriched =>
          cases found : finish enriched.val.program with
          | none => exact ⟨_,by simp [new,found,hit],.inl rfl⟩
          | some q =>
            cases identity _ _ found
            exact ⟨_,by simp [new,found],.inr enriched.property⟩

#print axioms retained

#print axioms formed
#print axioms compile_map

variable {h : EventText.Header}

def Program.plan (p : Program h) (source : String) : Plan :=
  ⟨256,p.tree.slots ++ Compare.publicWords source,p.tree.gates⟩

def Program.evidence (p : Program h) (v : Values) := p.tree.term v

-- Ordinary eliminators occupy checked source slots. Planning reads
-- exactly the type derived from the registered data declaration.
theorem Program.case_slot (p : Program h) {d : EventText.DataBlock} (member : d ∈ h.data) :
    d.caseType.dataRaw = Eliminators.generated d.family .simple ∧
    ∃ a, IndexEvents.readTy [] d.caseType = some a ∧ p.declarations[d.caseSlot]? = some a ∧
      (p.declarations.map normal)[d.caseSlot]? = some (normal a) := by
  have source := p.source
  simp [IndexEvents.profile,Option.bind_eq_some_iff,-List.mapM_append] at source
  obtain ⟨done,_⟩ := source
  have slot := (h.history.slots d member).caseAt
  have before := List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose
    (l₂:=if p.expanded then h.projections else [])
  obtain ⟨a,read,hit⟩ := EventText.mapped_slot done (before.trans slot)
  exact ⟨d.exactCase,a,read,hit,by simp [hit]⟩

private theorem original_slot {xs : List α} {ys : List β} {f : α → Option β} {i : Nat} {y}
    (ok : xs.mapM f = some ys) (hit : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = some y := by
  induction xs generalizing ys i with
  | nil => cases ok; simp at hit
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨a,first,_,rest,rfl⟩ := ok
    cases i with
    | zero => exact ⟨x,rfl,first.trans hit⟩
    | succ j => exact ih rest hit

-- Invert a lookup into the checked suffix, without assuming an
-- operator name or its slot. The projection must come from the exact
-- generated product of a registered source declaration.
theorem Program.projection_slot (p : Program h) {j a}
    (slot : (p.declarations.map normal)[h.objects.length+j]? = some a) :
    p.expanded ∧ ∃ d ∈ h.data, ∃ m ∈ EventText.indexedModes, ∃ form b,
      h.projections[j]? = some (d.operatorName m,form) ∧ d.projected m = some form ∧
      EventText.eraseSubject (Eliminators.generated d.family m) = some form.dataRaw ∧
      IndexEvents.readTy [] form = some b ∧
      p.declarations[h.objects.length+j]? = some b ∧ normal b = a := by
  have source := p.source
  simp [IndexEvents.profile,Option.bind_eq_some_iff,-List.mapM_append] at source
  obtain ⟨done,_⟩ := source
  rw [List.getElem?_map] at slot
  obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp slot
  obtain ⟨entry,location,read⟩ := original_slot done hit
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at location
  split at location
  · rename_i active
    obtain ⟨d,mem,m,mode,t,actual,rfl⟩ :=
      EventText.Header.projection_owner (List.mem_of_getElem? location)
    exact ⟨active,d,mem,m,mode,t,b,location,actual,EventText.DataBlock.projected_raw actual,read,hit,rfl⟩
  · simp at location

-- A graph using any projected operator activates exactly this same
-- suffix. The producer still checks that graph's own declarations.
theorem Program.model (p : Program h) (active : p.expanded)
    {dag g j op} (graph : EventText.readGraph h dag = some g) (hit : g.projection j = some op) :
    IndexEvents.model h g = some ⟨g,p.declarations,p.target⟩ := by
  have ⟨code,_,large,_⟩ := EventText.read_projection graph hit
  have seen : g.objects.any (fun i => decide (h.objects.length ≤ i)) = true :=
    List.any_eq_true.mpr ⟨_,EventText.read_global graph code,decide_eq_true large⟩
  have source := p.source
  simp only [active,↓reduceIte] at source
  simp [IndexEvents.model,EventText.Header.extra,seen,source]

theorem replay {source inputs xs} (p : Program h)
    (ready : prepare (p.plan source) inputs = some xs)
    (ok : Record.check (p.plan source) inputs = true) :
    verify (p.declarations.map normal) (normal p.target) (p.evidence (values xs)) = true ∧
    p.tree.inputs (p.evidence (values xs)) = some inputs := by
  have bind := (prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := check_iff.mp ok
  obtain rfl := also.unique bind
  have pinned : Pinned (values ys) 0 p.tree.slots := by
    intro j k hit
    rw [Nat.zero_add]
    apply Scalar.constant bind
    change (p.tree.slots ++ Compare.publicWords source)[j]? = some (some k)
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  obtain ⟨⟨fits,typed,cert⟩,encoded⟩ := p.tree.sound pinned pass
  have words : PermutationTape.payload (values ys) 0 (p.plan source).slots = inputs :=
    PermutationTape.bound_words bind (fun j x hit => by simp [values,hit])
  simp only [Program.plan,Compare.publicWords,PermutationTape.payload_append,
    PermutationTape.public_payload,List.append_nil] at words
  refine ⟨?_,words ▸ encoded⟩
  have used := UseCount.sound cert
  have run := congrFun (used.run_eq .skip) []
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨p.fits,fits⟩,typed⟩,decide_eq_true run⟩

theorem transfer {source inputs xs} (p : Program h)
    (ready : prepare (p.plan source) inputs = some xs)
    (ok : Record.check (p.plan source) inputs = true) :
    verify (p.declarations.map normal) (normal p.target) (p.evidence (values xs)) = true :=
  (replay p ready ok).1

-- One compiled program fixes the decoder and branch table. Within
-- that program, equality of reconstructed proofs is exactly equality
-- of private words. Equal rendered tapes need not share a decoder.
-- Boundary.unique_payload also fixes each accepted compact opening.
theorem unique {source left right xs ys} (p : Program h)
    (first : prepare (p.plan source) left = some xs)
    (second : prepare (p.plan source) right = some ys)
    (okLeft : Record.check (p.plan source) left = true)
    (okRight : Record.check (p.plan source) right = true) :
    p.evidence (values xs) = p.evidence (values ys) ↔ left = right := by
  constructor
  · intro same
    have a := (replay p first okLeft).2
    rw [same,(replay p second okRight).2] at a
    exact (Option.some.inj a).symm
  · rintro rfl
    rw [Option.some.inj (first.symm.trans second)]

#print axioms Alternatives.forced
#print axioms Alternatives.retained
#print axioms Alternatives.remaining
#print axioms Alternatives.markers
#print axioms expanded
#print axioms complete
#print axioms Program.case_slot
#print axioms Program.projection_slot
#print axioms Program.model
#print axioms replay
#print axioms unique
#print axioms transfer
end No.PlanTree

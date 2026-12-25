import PlanApplication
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
  reserved : List Nat
  hidden : Nat
  types : List Ty
  sources : Sources
  zero : List Nat
  limit : List Nat
  globals : List Declaration
  fixed : Array (List Declaration)
  generic : List Declaration

-- The original scope is still required for lexical readback. Remove a
-- chosen level from the available resources, including under binders,
-- so a sibling can still look for a computed operand of the same type.
private def Inventory.reserve (inv : Inventory) (slots : List Nat) : Inventory :=
  if slots.isEmpty then inv else
    let used := counts inv.labels (slots.map Label.index)
    { inv with
      variables := Rigid.reserve inv.variables slots
      reserved := slots ++ inv.reserved
      limit := List.zipWith (·-·) inv.limit used }

-- Keep the reusable declarations. Mark every live outer index
-- reserved so no later weakening can make it available again.
private def Inventory.closed (inv : Inventory) (s : Scope) : Inventory :=
  {inv with
    hidden := s.locals.length
    variables := Rigid.eligible .many inv.variables
    reserved := s.liveLevels
    sources := {inv.sources with supply := [], localTypes := []}, limit := inv.zero}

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

private def Inventory.exposed (inv : Inventory) (pins : List Nat) (ds : List Ty) :=
  (ds.mapM (inv.reserve pins).capture).isSome

-- A single matching input cannot consume the rest of a full context.
-- In that case try a complete application of exactly those inputs.
private def Inventory.covers (inv : Inventory) (h : Heads) : Bool := Id.run do
  let some labels := (Port.demand h.inputs).mapM (inv.reserve h.levels).capture | return false
  let supply := (inv.labels.zip inv.limit).flatMap fun (a,n) => List.replicate n a.ty
  let need := List.replicate h.levels.length (Ty.base .nat) ++ labels
  return (Exchange.align supply need).isSome

-- A reusable operand keeps the lexical context and hides only the
-- outer linear addresses. New binders are pushed in front of that
-- suffix. An unrestricted lexical object can itself be an applied head.
private def inventory (s : Scope) (reserved : List Nat := []) (hidden := 0) : Inventory := Id.run do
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
  for d in globals.reverse do
    match d.type with
    | .base .. | .family .. =>
      if let some j := types.idxOf? d.type then
        fixed := fixed.modify j (d::·)
    | .allTy .. | .pi .. =>
      if d.leaf then generic := d::generic
    | _ => continue
  let inv : Inventory :=
    ⟨labels,vars,[],hidden,types,sources (s.locals.take active) globals,counts labels [],
      counts labels (supply.take active),
      globals,fixed,generic⟩
  return inv.reserve reserved

private def within (xs ys : List Nat) :=
  (List.zipWith (fun x y => decide (x ≤ y)) xs ys).all id

private structure Child (s : Scope) where
  domain : Port
  ready : Ready s domain.ty
  offers : Offers s domain.ty
  height : Nat
  lo : List Nat
  hi : List Nat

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

private def applications {s : Scope} (inv : Inventory) (goal : Ty) (heads : List Heads)
    (solve : Inventory → Bool → ∀ a, Work (Offers s a × Nat)) (full : Bool) : Work (Offers s goal × Nat) := do
  -- Split the natural class only at levels that a selected head
  -- actually mentions. A declaration outside this search has no effect.
  let requested := heads.foldl
    (fun m h => h.levels.foldl (fun m j => m ||| (1 <<< j)) m) s.precise
  if requested != s.precise then throwThe Refine ⟨requested⟩
  let mut table : Table (Tagged s (Result s goal) Telescope.stamp) := {}
  let mut height := 1
  if nat : goal = .base .nat then
    for (i,_) in Rigid.eligible .many inv.variables do
      if inside : i < s.indices then
        match valid : Index.use .index s.grades i 0 with
        | .skip =>
          spend
          table ← insert table inv.zero (nat ▸ indexVar s i inside valid)
        | _ => failure
      else failure
  for head in heads do
    -- Specialization has already spent these exact index variables.
    -- Reserve their singleton classes before distributing the rest.
    let used := counts inv.labels (head.levels.map Label.index)
    unless within used inv.limit do continue
    let residual := inv.reserve head.levels
    let exhaust := full && (Port.demand head.inputs).length == 1
    -- The scope, residual resources and recursion path are fixed for
    -- this head. Share only the search result, before choosing a row
    -- or assigning addresses. Only a sole linear occurrence can be
    -- required to exhaust the entire residual.
    let mut solved : List (Child s) := []
    for a in head.inputs.eraseDups do
      if ready : Ready s a.ty then
        let (xs,h) ← if a.grade = .many then
            -- This independent closed search can be unsupported
            -- without excluding another head. Its work stays spent.
            solve (inv.closed s) true a.ty <|> pure ({},1)
          else solve residual exhaust a.ty
        let lo := xs.keys.foldl (List.zipWith min) inv.limit
        let hi := xs.keys.foldl (List.zipWith max) inv.zero
        solved := ⟨a,ready,xs,h,lo,hi⟩::solved
      else failure
    if solved.any (·.offers.isEmpty) then continue
    spend head.inputs.length
    let some children := expand Child.domain solved head.inputs | failure
    let some group ← schedule residual children full | continue
    let orders ← reorder head group.domains
    let h : Heads := ⟨head.levels,group.domains,head.terms.reverse,orders⟩
    if ok : accepted s goal h then
      if !group.rows.isEmpty && h.terms.any (fun term => s.objects.length+s.ordinary ≤ term.id) then
        modify fun st => {st with observed := true}
      for term in h.terms do
        let hs := Exchange.move (h.orders.getD term.id []) group.heights
        height := max height (term.height hs)
      guard (height ≤ 256)
      for (profile,r) in group.rows.toList do
        table ← insert table (List.zipWith (·+·) used profile) (invoke ok r)
    else failure
  return (rows table,height)

private def strengthen : Label → Option Label
  | .plain a => return .plain (← IndexEvents.strengthen? a)
  | .index i => some (.index i)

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

private def solve : Nat → (s : Scope) → Inventory → List Ty → Bool →
    (goal : Ty) → Work (Offers s goal × Nat)
  | 0,_,_,_,_,_ => failure
  | depth+1,s,inv,path,full,goal => do
    spend (dimensions goal).1
    let child := fun available => solve depth s available (goal::path)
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
      for a in inv.labels do
        if eq : a.ty = goal then
          let reads := counts inv.labels [a]
          if within reads inv.limit && (!full || reads == inv.limit) then
            table := table.insert reads (eq ▸ direct s a)
      if full && table.isEmpty then
        let found ← select inv.sources inv.globals goal inv.variables inv.exposed
        return ← applications inv goal (found.filter inv.covers) child true
      return (table,height)
    let leaves (goal : Ty) : Work (Offers s goal × Nat) := do
      let found ← select inv.sources inv.globals goal inv.variables inv.exposed true
      applications inv goal found child full
    if path.contains goal then
      let result ← leaves goal
      guard (!result.1.isEmpty)
      return result
    match goal with
    | .arr .one a b => introductions inv full (.arr .one a b) do
      guard (s.locals.length < 256)
      let (bodies,h) ← solve depth (s.obj a) (inventory (s.obj a) inv.reserved inv.hidden) (goal::path) full b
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
        let (bodies,h) ← solve depth inner (inventory inner inv.reserved inv.hidden) (goal::path) full b
        guard (h < 256)
        let mut table : Table (Formed s (.arr q a b)) := {}
        for t in bodies.values do
          spend
          table := table.insert (counts inv.labels t.demand) (introduced (bindUntracked hq t) (by intros; rfl))
        return (table,h+1)
      else failure
    | .pi .one b => introductions inv full (.pi .one b) do
      guard (s.locals.length < 256)
      let (bodies,h) ← solve depth (s.underIndex .one) (inventory (s.underIndex .one) inv.reserved inv.hidden)
        ((goal::path).map weaken) full b
      guard (h < 256)
      let mut table : Table (Formed s (.pi .one b)) := {}
      for t in bodies.values do
        spend
        let some prior := t.demand.mapM strengthen | failure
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
        let (bodies,h) ← solve depth inner (inventory inner inv.reserved inv.hidden)
          ((goal::path).map weaken) full b
        guard (h < 256)
        let mut table : Table (Formed s (.pi q b)) := {}
        for t in bodies.values do
          spend
          let some prior := t.demand.mapM strengthen | failure
          if order : prior.map (Label.map weaken) = t.demand then
            table := table.insert (counts inv.labels prior) (introduced (introUntracked hq t prior order) (by intros; rfl))
          else failure
        return (table,h+1)
      else failure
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

private def planBody (s : Scope) (goal : Ty) (i : Nat) : Work (Block s goal i) := do
  guard (s.locals.length ≤ 256)
  guard (inBounds goal && s.locals.all inBounds && s.globals.all inBounds)
  let inv := inventory s
  let (table,_) ← solve 256 s inv [] true goal
  let some t := table.get? inv.limit | failure
  match heads : ChoiceTape.build t.bases i with
  | none => failure
  | some h =>
    match ports : PermutationTape.build s.supply t.demand (i+h.slots.length) with
    | none => failure
    | some _ => return assemble t heads ports

-- A more precise label changes the permutation supply, but neither
-- the lexical context nor the meaning of a complete proof. Each retry
-- adds levels and spends from the same budget as the previous pass.
private def body (s : Scope) (goal : Ty) (i : Nat) : Work (Block s goal i) := do
  let rec attempt : Nat → Nat → Work (Block s goal i)
    | 0,_ => failure
    | fuel+1,precise =>
      tryCatchThe Refine (do
        let b ← planBody {s with precise} goal i
        return ⟨b.slots,b.gates,b.term,b.inputs,b.sound⟩) (fun more => do
        guard (precise < more.levels)
        attempt fuel more.levels)
  attempt ((← get).remaining+1) s.precise

-- Each alternative must consume the entire scope. Build the two
-- blocks independently; in particular, neither can borrow a read from
-- its sibling. The binder wrappers require no arithmetic slots.
private def build : Nat → (s : Scope) → (goal : Ty) → (i : Nat) → Work (Block s goal i)
  | 0,_,_,_ => failure
  | n+1,s,.arr .one a b,i => do
    let child ← build n (s.obj a) b i
    return ⟨child.slots,child.gates,fun v => .lam .one (child.term v),
      fun e => match e with
        | .lam .one t => child.inputs t
        | _ => none,
      fun pins ok =>
        let cert := child.sound pins ok
        ⟨closeObject cert.1,cert.2⟩⟩
  | n+1,s,.arr q a b,i => do
    if hq : q ≠ .one then
      let child ← build n (s.underObject q a hq) b i
      return ⟨child.slots,child.gates,fun v => .lam q (child.term v),
        fun e => match e with
          | .lam r t => if r = q then child.inputs t else none
          | _ => none,
        fun pins ok =>
          let cert := child.sound pins ok
          ⟨closeUntracked hq cert.1,by simp [cert.2]⟩⟩
    else failure
  | n+1,s,.allTy b,i => do
    let child ← build n s.underType b i
    return ⟨child.slots,child.gates,fun v => .introTy (child.term v),
      fun e => match e with
        | .introTy t => child.inputs t
        | _ => none,
      fun pins ok =>
        let cert := child.sound pins ok
        ⟨closeType cert.1,cert.2⟩⟩
  | n+1,s,.allMotive k b,i => do
    let child ← build n s.underMotive b i
    return ⟨child.slots,child.gates,fun v => .introMotive (child.term v),
      fun e => match e with
        | .introMotive t => child.inputs t
        | _ => none,
      fun pins ok =>
        let cert := child.sound pins ok
        ⟨closeMotive (k:=k) cert.1,cert.2⟩⟩
  | n+1,s,.pi q b,i => do
    let child ← build n (s.underIndex q) b i
    return ⟨child.slots,child.gates,fun v => .intro q (child.term v),
      fun e => match e with
        | .intro r t => if r = q then child.inputs t else none
        | _ => none,
      fun pins ok =>
        let cert := child.sound pins ok
        ⟨closeIndex cert.1,by simp [cert.2]⟩⟩
  | n+1,s,.both a b,i => do
    let l ← build n s a i
    return pair l (← build n s b (i+l.slots.length))
  | _+1,s,a,i => body s a i

structure Program (h : EventText.Header) where
  declarations : List Ty
  target : Ty
  expanded : Bool
  source : IndexEvents.profile h (if expanded then h.projections else []) = some (declarations,target)
  fits : (declarations.map normal).all (Ty.fits 0) && (normal target).fits 0
  tree : Block (outer (declarations.map normal) h.objects.length) (normal target) 0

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
    Option (Program h) × Budget :=
  match source : IndexEvents.profile h (if expanded then h.projections else []) with
  | none => (none,budget)
  | some (Γ,a) =>
    if ok : (Γ.map normal).all (Ty.fits 0) && (normal a).fits 0 then
      let job := build 256 (outer (Γ.map normal) h.objects.length) (normal a) 0
      let (tree,done) := Pattern.run job budget
      (tree.map (fun t => ⟨Γ,a,expanded,source,ok,t⟩),done)
    else (none,budget)

-- The first pass observes possible subjects. If one was in scope,
-- spend the remaining budget on a combined plan and look for actual
-- uses of the suffix. Keep the ordinary solution available through
-- final serialization, since extra choices can exceed the text bound.
def compile {α : Type} (h : EventText.Header) (finish : Program h → Option α) : Option α := do
  let (ordinary,first) := attempt h false ⟨16384,watch h,false⟩
  if first.observed && first.remaining > 0 then
    let (combined,last) := attempt h true ⟨first.remaining,fun _ => false,false⟩
    if last.observed then
      if let some result := combined.bind finish then return result
  ordinary.bind finish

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

-- Under one public plan, equality of the complete reconstructed
-- proofs is exactly equality of their private words. Boundary.unique_payload
-- also fixes the compact opening of each accepted full record.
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

#print axioms expanded
#print axioms complete
#print axioms Program.case_slot
#print axioms Program.projection_slot
#print axioms Program.model
#print axioms replay
#print axioms unique
#print axioms transfer
end No.PlanTree

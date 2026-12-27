import LFSequenceIndex
import LFSequenceCallbacks

/- Construct a public candidate menu under the declaration and work
   bounds. Search and graph replay begin only after compilation. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)
open Explicit (Raw)
open LFRelative.Sequence (Schedule Query)

-- Keep the occurrence as written in the declaration and the
-- first occurrence of its variable. These are two simultaneous
-- readings of the full spine, never a product of substitutions.
private abbrev Captures := Array (Option Raw)

private def fill (mixed : Bool) : Raw → Raw → Captures → Option (Raw × Raw × Captures)
  | .atom i, .atom _,b => some (.atom i,.atom i,b)
  | .atom i,.num _,b => if mixed then some (.atom i,.atom i,b) else none
  | .num i,.atom _,b => if mixed then some (.num i,.num i,b) else none
  | .num i, .num j,b =>
    if i = j ∧ i < 2^256 then some (.num i,.num i,b) else none
  | .app f x, .app g y,b => do
    let (head,left,b) ← fill mixed f g b
    let (arg,right,b) ← fill mixed x y b
    return (.app head arg,.app left right,b)
  | .var i,t,b => do
    guard (LFRelative.Sequence.named t)
    match ← b[i]? with
    | none => return (t,t,b.setIfInBounds i (some t))
    | some u => return (t,u,b)
  | _,_,_ => none

private def sameHead : Raw → Raw → Bool
  | .atom i,.atom j => i == j
  | .app f _,.app g _ => sameHead f g
  | _,_ => false

private def instanceOf (g : Site) (q : Query) (ty : Raw) (mixed := false) : Option (Site × Site) := do
  guard (sameHead q.goal ty)
  let (a,b,_) ← fill mixed q.goal ty (Array.replicate q.arity none)
  return ({g with ty := a},{g with ty := b})

private def price (t : Raw) : Nat := let n := weight t; n * (n+1)

-- A closed arrow with a matching result can offer a named operand.
-- More general spines check each substitution below.
private def unary (ds : Array Entry) (start : Nat) (g : Site) (dom cod : Raw) : Bool :=
  terminal g.ty && terminal cod && (matchType start g.stop g.ty cod).isSome &&
    Schema.object ds g.stop dom && Schema.object ds g.stop cod

-- Build the shared index on the first eligible call. A later
-- optional expansion cannot consume a mandatory row's allowance.
private def catalog (rows : Array Entry) (start count : Nat) (cached : Option Applications.Index) :
    Applications.Work Applications.Index :=
  match cached with
  | some m => pure m
  | none => Applications.index rows start count

-- Charge only visible operands in the relevant type buckets. Always
-- fund forward matches before deciding whether to allow conversions.
private def reserve (rows : Array Entry) (start count : Nat) (goals : List Site) (pins : Schema.Pins) :
    Applications.Work (Option Applications.Index × Bool) := do
  let mut idx := none
  let mut extra := 0
  for g in goals, pos in [:goals.length] do
    if let some q := g.pattern then guard (q.arity ≤ weight q.goal)
    let stop := g.stop
    let cost := price g.ty
    Applications.pay cost
    if let some j := pins[pos]?.join then
      let some a := Schema.prior rows stop j | failure
      Applications.pay (weight a)
      continue
    for i in [:stop] do
      let some d := rows[i]? | failure
      let ty := d.ty
      let cost := cost + weight ty
      Applications.pay cost
      if let some q := g.pattern then
        if sameHead q.goal ty then
          let n := weight q.goal + weight ty
          -- Reserve the inverse scan and independent registration
          -- of each computed fact at its original source occurrence.
          Applications.pay (n*(n+1))
          if q.arity = 0 then Applications.pay (3*n*(n+1))
      else if let .pi _ a b := ty then
        unless unary rows start g a b do continue
        let m ← catalog rows start count idx
        idx := some m
        let direct := forwardOnly start g.ty b
        -- Visiting a reverse match costs one now. Only its remaining
        -- work can be deferred until the expanded table is affordable.
        let additional := price a + if direct then 0 else cost-1
        for bucket in Applications.options m start count a do
          for j in bucket do
            if j ≥ stop+3 || (!direct && extra > (← get)) then break
            Applications.pay (if direct then cost else 1)
            extra := extra + additional
  let expanded := decide (extra ≤ (← get))
  if expanded then Applications.pay extra
  return (idx,expanded)

private structure Batch where
  direct : Nat := 0
  count : Nat := 0
  aliases : Nat := 0
  current : Row := []
  earlier : List Row := []

-- Keep at most one extra table's worth of optional terms. Once
-- that table overflows, continue collecting all direct alternatives.
private def Batch.add (b : Batch) (choice : Option Candidate) : Option Batch := do
  let some c := choice | return b
  if !c.direct && b.count > 4095 then return b
  let direct := b.direct + c.direct.toNat
  guard (direct ≤ 4095)
  return { b with direct, count := b.count + 1, current := c::b.current }

-- Test the literal operands before walking the first-occurrence
-- form, which can refer to one captured subtree many times.
private def flat : Raw → Bool
  | .atom _ => true
  | .app f (.atom _) | .app f (.num _) => flat f
  | _ => false

-- A different repeated spelling is eligible only with a checked
-- nominal schema. Reserve the direct table's entire capacity even
-- when optional terms arrive first. An overflowing wider table
-- carries one extra occurrence to force a public size refusal.
private def Batch.conditional (b : Batch) (rows : Array Entry) (start count : Nat)
    (q : Query) (g : Site) (head : Raw) : Option Batch := do
  if b.aliases > 4095 then return b
  let some c := g.candidate rows start count head | return b
  let some keys := aliasNeeds rows start count q c.actual | return b
  unless keys.literals.isEmpty do return b
  return {b with current := {c with captures := some keys}::b.current, aliases := b.aliases+1}

private def propose (rows : Array Entry) (start count : Nat) (idx : Option Applications.Index)
    (goals : List Site) (expanded : Bool) (pins : Schema.Pins) :
    Option (List Row) := do
  let mut acc := ({} : Batch)
  for g in goals, i in [:goals.length] do
    if let some j := pins[i]?.join then
      acc ← acc.add (g.candidate rows start count (.atom j))
    else
      let stop := g.stop
      for i in [:stop] do
        let head := Raw.atom (i+3)
        let ty := (← rows[i]?).ty
        if let some q := g.pattern then
          if q.arity = 0 then
            unless sameHead q.goal ty do continue
            let some req := Preimage.claim rows start count q.goal ty head | continue
            let some c := ({g with ty} : Site).candidate rows start count head | continue
            acc ← acc.add (some {c with captures := some req})
          else if let some (literal,first) := instanceOf g q ty then
            if literal.ty = first.ty then
              acc ← acc.add (literal.candidate rows start count head)
            else if expanded && flat literal.ty then
              acc ← acc.conditional rows start count q first head
              acc ← acc.conditional rows start count q literal head
          continue
        acc ← acc.add (g.candidate rows start count head)
        if let .pi _ a b := ty then
          if !terminal g.ty then
            acc ← acc.add (g.candidate rows start count (.lam (.app head (.var 0))))
          else if unary rows start g a b && (expanded || forwardOnly start g.ty b) then
            let some idx := idx | failure
            for j in Applications.arguments idx start count stop a do
              if !expanded && Schema.prior rows stop j != some a then continue
              acc ← acc.add (g.candidate rows start count (.app head (.atom j)))
    -- A later application step can supply a currently empty site.
    acc := {acc with current := [], earlier := acc.current.reverse :: acc.earlier}
  return acc.earlier.reverse

private structure Layout (start : Nat) where
  tier : Tier
  rows : List Row
  reduced : ChoiceRelation.Partial.Reduction
  lowered : tier.lower (Label.base start) (factors rows) = some reduced
  active : tier.checks = demands rows
  sampled : tier.observers ≠ [] → tier.observers = observations rows

private theorem forget_index {α : Type} (xs : List α) (f : α → Prop) :
    (∀ x i, (x,i) ∈ xs.zipIdx → f x) ↔ ∀ x ∈ xs, f x := by
  simp only [List.mk_mem_zipIdx_iff_getElem?]
  simp only [List.mem_iff_getElem?,forall_exists_index]

private theorem direct_checks (rs : List Row) : demands (directRows rs) = [] := by
  simp [demands,directRows,List.flatMap_eq_nil_iff,forget_index,Candidate.direct]
  grind

private theorem no_observations (rs : List Row) :
    observations rs = [] ↔ ∀ r ∈ rs, ∀ c ∈ r, c.samples = [] := by
  simp [observations,List.flatMap_eq_nil_iff,forget_index]

-- A nonempty observer list was built from these exact rows. When
-- no such list was installed, check that no candidate asks for one.
private def covered (tier : Tier) (rs : List Row) :=
  !tier.observers.isEmpty || rs.all fun r => r.all (·.samples.isEmpty)

private theorem covered_iff {tier : Tier} {rs : List Row}
    (exactChecks : tier.checks = demands rs)
    (exactSamples : tier.observers ≠ [] → tier.observers = observations rs) :
    covered tier rs ↔ tier.checks = demands rs ∧ tier.observers = observations rs := by
  by_cases empty : tier.observers = []
  · simp [covered,empty,exactChecks,eq_comm (a:=[]),no_observations]
  · simpa [covered,empty,exactChecks] using exactSamples empty

#print axioms covered_iff

-- Placement depends only on public dimensions. Keep the complete
-- table if possible, otherwise retain the entire direct sublanguage.
-- No choice of inputs, proof search or graph replay enters here.
private def wide (frame start : Nat) (rs : List Row)
    (slots : List ChoiceRelation.Port.Slot := []) : Option (Layout start) := do
  match active : demands rs with
  | [] =>
    let ⟨p,h⟩ ← (Tier.resolved.lower (Label.base start) (factors rs)).attach
    guard (Tier.fits frame slots p)
    return ⟨.resolved,rs,p,h,active.symm,by simp [Tier.observers]⟩
  | cs =>
    let tier := Tier.guarded cs frame slots
    let ⟨p,h⟩ ← (tier.lower (Label.base start) (factors rs)).attach
    return ⟨tier,rs,p,h,active.symm,by simp [tier,Tier.observers]⟩

private def place (frame start : Nat) (expanded : Bool) (all : List Row) : Option (Layout start) := do
  if expanded then
    if let some p := wide frame start all then return p
    if all.any (fun row => row.any (fun c => !c.captures.isNone)) then
      let exactRows := all.map (List.filter (·.captures.isNone))
      if let some p := wide frame start exactRows then return p
  let direct := directRows all
  let ⟨p,h⟩ ← (Tier.immediate.lower (Label.base start) (factors direct)).attach
  return ⟨.immediate,direct,p,h,(direct_checks all).symm,by simp [Tier.observers]⟩

namespace Applications

-- Build each concrete goal and its capture obligations once per
-- head. Both spellings of a repeated capture keep their own key.
private def extra (ds : Array Entry) (start count : Nat) (m : Index)
    (g : Site) (q : Query) (room : Nat) : Work Row := do
  let mut left := room
  let mut rev : Row := []
  let step := 1 + weight g.ty
  for d in ds, i in [:ds.size] do
    pay step
    let .pi _ a b := d.ty | continue
    if !sameHead g.ty b then continue
    pay (price a + price b + price g.ty)
    unless Schema.object ds g.stop a && Schema.object ds g.stop b do continue
    let some (literal,first) := instanceOf g q b | continue
    let choices := if literal.ty = first.ty then [literal] else [first,literal]
    let args := options m start count a
    for actual in choices do
      let some needs := aliasNeeds ds start count q actual.ty | continue
      unless needs.literals.isEmpty do continue
      -- Allow both construction and the final registration check.
      let cost := 2*(price a + price b + price actual.ty + 1)
      for bucket in args do
        for j in bucket do
          pay cost
          let term := Raw.app (.atom (i+3)) (.atom j)
          let some c := actual.candidate ds start count term | continue
          guard (left > 0)
          left := left-1
          rev := {c with captures := some needs} :: rev
  return rev.reverse

private def rows (ds : Array Entry) (start count : Nat) (m : Index) (sites : List Site)
    (old : List Row) : Work (Option (List Row)) := do
  pay (sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095 - used
  let mut out := []
  for g in sites do
    match g.pattern with
    | none => out := []::out
    | some q =>
      if q.arity = 0 then
        out := []::out
        continue
      let more ← extra ds start count m g q room
      room := room - more.length
      out := more::out
  if room = 4095 - used then return none
  return some (append old out.reverse)

-- Each frame owns a checked prefix, its instantiated residual type and
-- the cost of replaying its argument steps. Never rebuild the prefix
-- when advancing to its next domain.
-- Widen the same traversal only after funding earlier alternatives.
-- A later domain may mention earlier binders. Schedule the head
-- before substitution, but offer decide only on the actual domain.
private def decisionDomain : Raw → Bool
  | .app (.app .lt _) _ | .app (.app .ne _) _ => true
  | _ => false

private def paired : Raw → Bool
  | .app (.app .lt x) y | .app (.app .ne x) y =>
    (x matches .atom _ | .var _) && (y matches .atom _ | .var _)
  | _ => false

private structure Closed where
  pairs : Bool := false
  ranges : Option (Array (List Raw)) := none
  literals : Option (List Raw) := none
  types : List Nat := []
  hypotheses : Std.HashMap Raw (List Nat) := {}
  producers : Std.HashMap Raw Nat := {}

private def Closed.available (m : Closed) (stop : Nat) (a : Raw) : Bool :=
  m.producers[a]?.any (· < stop)

private inductive Supplies where
  | names
  | numbers (values : List Raw)
  | functions (types : List Nat)
  | closed (m : Closed) (compose : Bool)

private def Supplies.literals : Supplies → Option (List Raw)
  | .numbers ns => some ns
  | .closed m _ => m.literals
  | _ => none

private def Supplies.mixed (s : Supplies) := s.literals.isSome

private def Supplies.higher : Supplies → Bool
  | .functions _ | .closed .. => true
  | _ => false

private def Supplies.domain (supply : Supplies) (a : Raw) : Bool :=
  keyable a || (supply.higher && (a matches .pi .. | .universe)) ||
    ((supply matches .closed ..) && LFRelative.comparison a)

private def Supplies.buckets (supply : Supplies) (idx : Index) (start count : Nat) (a : Raw) :=
  match supply,a with
  | .functions types,.universe => [types]
  | .closed m _,.universe => [m.types]
  | .closed m _,_ => if LFRelative.comparison a then [m.hypotheses.getD a []]
    else options idx start count a
  | _,_ => options idx start count a

-- Keep the earlier menu exact. Each extension adds only the
-- applications that use one of its new operand forms.
private def higherTerm (ds : Array Entry) (stop : Nat) (s : Supplies) : Raw → Bool
  | .app h x =>
    let fresh := match s,x with
      | .functions _,.lam _ | .closed _ true,.app .. | .closed _ false,.decide => true
      | .functions _,.atom i => Schema.prior ds stop i == some .universe
      | .closed _ false,.atom i => (Schema.prior ds stop i).any LFRelative.comparison
      | _,_ => false
    fresh || higherTerm ds stop s h
  | _ => false

private def Supplies.dynamic (s : Supplies) (stop : Nat) (a : Raw) : Bool :=
  match s with
  | .closed m true => m.available stop a || !keyable a
  | .closed _ false => decisionDomain a
  | .functions _ => (a matches .pi .. | .universe)
  | _ => false

private abbrev Pending := List (Spine × Nat × Eliminators.Telescope × Supplies)

private def supplied : Raw → Bool
  | .app _ (.num _) => true
  | .app f _ => supplied f
  | _ => false

private def numeric (start count : Nat) : Raw → Bool
  | .pi _ .nat _ => true
  | .pi _ a b => numeric start count a || numeric start count b
  | .app f x => numeric start count f || numeric start count x
  | .num _ => count > 0
  | .atom i => decide (start+3 ≤ i ∧ i < start+3+count)
  | _ => false

private structure Menu where
  room : Nat
  rev : Row := []
  deferred : Pending := []
  -- A menu has one visible prefix. The same domain can have
  -- different proposals in erased and live positions. Recheck
  -- every proposal at the actual grade of the current binder.
  cache : Std.HashMap (Bool × Raw) (List Raw) := {}

private def generate (f : Nat → Option (List Raw × Nat)) : Work (List Raw) := do
  let fuel ← get
  let some (terms,left) := f fuel | failure
  guard (left < fuel)
  set left
  return terms

-- Only a later direct comparison on this particular binder can
-- tighten its interval. Its index counts intervening binders.
private def lower (inputs : Eliminators.Telescope) (slot : Nat) : Nat := Id.run do
  let mut first := 0
  for (_,a) in inputs, j in [:inputs.length] do
    if let .app (.app .lt (.num lo)) (.var i) := a then
      if j = slot+1+i then first := max first (lo+1)
  return first

-- Inspect just the applied prefix of this declaration. Reserve the
-- entire list before materializing any range, including the support
-- checks that avoid a second copy of an already available numeral.
private def intervals (inputs : Eliminators.Telescope) (old : List Raw) :
    Work (Option (Array (List Raw))) := do
  let n := inputs.length
  pay (1 + 6*n*(n+1))
  let mut bounds := #[]
  let mut extent := 0
  for i in [:n] do
    let (first,width) := match Numerals.upper inputs i with
      | none => (0,0)
      | some hi => let lo := lower inputs i; (lo,hi-lo)
    extent := extent + width
    bounds := bounds.push (first,width)
  if extent = 0 || extent > 4095 then return none
  pay (2*n + extent*(4 + old.length))
  let mut rows := #[]
  let mut fresh := false
  for (first,width) in bounds do
    let mut row := old
    for j in [:width] do
      let x := Raw.num (first+width-1-j)
      unless old.contains x do
        fresh := true
        row := x::row
    rows := rows.push row
  return if fresh then some rows else none

private def fixedOperands (ds : Array Entry) (stop : Nat) (supply : Supplies)
    (slot : Nat) (q : Kernel.Grade) (a : Raw) (m : Menu) : Work (List Raw × Menu) := do
  if let (.nat,.closed extra false) := (a,supply) then
    if let some rows := extra.ranges then return (rows[slot]?.getD [],m)
  let literals := if a == .nat then supply.literals.getD [] else []
  unless supply.higher do return (literals,m)
  let lambda := a matches .pi ..
  unless lambda || supply.dynamic stop a do return (literals,m)
  pay (weight a)
  let key := (decide (q = .zero),a)
  if let some terms := m.cache[key]? then return (terms,m)
  let mut terms := literals
  if lambda then terms ← generate (callbacks ds stop q a)
  if let .closed extra compose := supply then
    -- The ordinary operand check tests the decision. The comparison
    -- remains a domain for visible names even when that test fails.
    if LFRelative.comparison a && (extra.pairs || !paired a) then terms := .decide :: terms
    if compose && extra.available stop a then
      let more ← generate (nested ds stop q a)
      pay terms.length
      terms := terms ++ more
  return (terms,{m with cache := m.cache.insert key terms})

-- Measure the whole term when an operand can include binders.
private def traversal (s : Spine) (supply : Supplies) : Work Nat := do
  unless supply.higher do return 2*(2*s.depth-1)
  let fuel ← get
  let some paid := LFRelative.Meter.reserve s.term fuel | failure
  set paid.val
  return fuel-paid.val

private def Menu.emit (m : Menu) (g : Site) (s : Spine) (start count replayFuel : Nat)
    (captures : Option Alias.Claims) (mixed : Bool) : Work Menu := do
  -- Pay for assembling this candidate and replaying it at registration.
  pay (replayFuel + 2*(price g.ty + weight s.ty + s.needs.length + s.guards.length + s.depth))
  if mixed then pay (2*(price g.ty + s.literals.length + weight s.term*(1 + weight g.ty)))
  let some c := assemble start g.stop g.ty s.term g.binding s.ty s.needs (some replayFuel)
    s.literals mixed (guards := s.guards) | return m
  if mixed && c.literals.isEmpty && (captures.getD {}).literals.isEmpty &&
      !supplied s.term then return m
  unless admissible start count g c do return m
  guard (0 < m.room)
  return {m with room := m.room-1,rev := {c with captures} :: m.rev}

private def finish (ds : Array Entry) (start count : Nat) (g : Site)
    (s : Spine) (spent : Nat) (m : Menu) (supply : Supplies) : Work Menu := do
  let mixed := supply.mixed
  let charge ← traversal s supply
  if supply.higher then
    if let .closed extra _ := supply then
      if extra.ranges.isSome then
        -- Only genuinely new operands belong to this last widening.
        -- Reserve both potential captures' independent registration,
        -- including reinspection of the applied telescope per numeral.
        let old := extra.literals.getD []
        pay (charge*(1 + old.length))
        if Numerals.everyLiteral (fun n => old.contains (.num n)) s.term then return m
        pay (2*s.depth*(charge + 8*s.depth*s.depth))
      else if extra.pairs && !s.guards.any (· matches .binary _) then return m
    unless higherTerm ds g.stop supply s.term do return m
    -- Cover inspection of bound references at both boundaries.
    pay (charge * charge)
  let replayFuel := spent + charge
  pay (1 + weight s.ty + weight g.ty)
  if let .pi .. := g.ty then
    let some d := ds[g.stop]? | return m
    let some target := LFRelative.Readback.shape g.ty d.binders | return m
    unless LFRelative.Readback.shape s.ty s.binders == some target do return m
  let some q := g.pattern | return ← m.emit g s start count replayFuel none mixed
  if q.arity = 0 then return m
  unless flat s.ty do return m
  pay (price s.ty + price g.ty)
  let some (literal,first) := instanceOf g q s.ty mixed | return m
  let choices := if literal.ty = first.ty then [literal] else [first,literal]
  let mut out := m
  for actual in choices do
    let some needs := aliasNeeds ds start count q actual.ty | continue
    if !mixed && !needs.literals.isEmpty then continue
    out ← out.emit actual s start count replayFuel (some needs) mixed
  return out

-- Charge every edge, including a completed mismatch. Outer failure
-- suspends the entire optional extension without choosing a prefix.
private def advance (ds : Array Entry) (start stop : Nat) (s : Spine) (arg : Raw)
    (mixed : Bool) :
    Work (Option Spine × Nat) := do
  let fuel ← get
  let some (trial,left) := s.step ds start stop arg mixed fuel | failure
  guard (left < fuel)
  set left
  return (trial,fuel-left)

-- Check which of the next n binders still occur in the residual.
-- A referenced operand can change the residual on every choice.
-- The actual sharing test also compares the conversion requests.
private def referenced (ty : Raw) (n : Nat) : Work (Array Bool) := do
  let mut body := ty
  for _ in [:n] do
    let .pi _ _ b := body | failure
    body := b
  pay (n + price body)
  let mut used := Array.replicate n false
  for r in Eliminators.refs 0 body do
    if let .bound i := r then used := used.setIfInBounds i true
  return used

private def progress (ds : Array Entry) (start count : Nat) (idx : Index)
    (g : Site) (delay : Bool) (supply : Supplies) : Nat → Spine → Nat → Menu → Work Menu
  | 0,s,spent,m => finish ds start count g s spent m supply
  | n+1,s,spent,m => do
    let .pi q a _ := s.ty | return m
    if delay && !g.binding && n > 0 then
      pay (1 + weight s.ty)
      let shared ← if keyable s.ty then pure true
        else (referenced s.ty 1).map (·.contains false)
      if shared then
        let inputs := (Eliminators.telescope s.ty).1
        return {m with deferred := (s,spent,inputs,supply)::m.deferred}
    pay (1 + 3*weight a)
    unless supply.domain a do return m
    let mut out := m
    for bucket in supply.buckets idx start count a do
      for j in bucket do
        pay 1
        if g.stop+3 ≤ j then break
        let (trial,cost) ← advance ds start g.stop s (.atom j) supply.mixed
        if let some next := trial then
          out ← progress ds start count idx g delay supply n next (spent+cost) out
    let (fixed,next) ← fixedOperands ds g.stop supply (s.depth-1) q a out
    out := next
    for x in fixed do
      let (trial,cost) ← advance ds start g.stop s x supply.mixed
      if let some next := trial then
        out ← progress ds start count idx g delay supply n next (spent+cost) out
    return out

-- A later dependent domain can restrict earlier choices. Keep
-- independent products pending until those indexed rows are safe.
private def independent (inputs : Eliminators.Telescope) : Work Bool := do
  for (_,a) in inputs do
    pay (1 + weight a)
    unless keyable a do return false
  return true

private def dimensions (idx : Index) (start count stop : Nat)
    (inputs : Eliminators.Telescope) (supply : Supplies) : Work (Option (Nat × Nat × List Nat)) := do
  if let .closed extra _ := supply then
    if extra.ranges.isSome then return none
  let mut widths := []
  let mut fan := 1
  let mut mass := 1
  for (_,a) in inputs do
    pay (1 + 3*weight a)
    -- A domain depending on a prior argument has no static count.
    if supply.dynamic stop a || (supply.higher && (a matches .pi .. | .universe)) then return none
    unless keyable a do return none
    let mut size := 0
    if let (some ns,.nat) := (supply.literals,a) then
      size := ns.length
      pay size
    for bucket in options idx start count a do
      for j in bucket do
        pay 1
        if stop+3 ≤ j then break
        size := size+1
    if size = 0 then return some (0,0,[])
    fan := min 4096 (fan * size)
    mass := mass + size
    widths := size::widths
  return some (fan,mass,widths)

-- The count list and the de Bruijn references both start at the
-- innermost binder. A referenced input can split a continuation.
-- An unused one adds a column. This estimate limits the menu only.
-- For a ground query, treat result arguments as already fixed.
-- The subsequent grouping and placement checks are authoritative.
private def smaller (openGoal : Bool) (ty : Raw) (fan mass : Nat) (widths : List Nat) : Work Bool := do
  if fan ≤ mass then return false
  if keyable ty then return true
  let used ← referenced ty widths.length
  let mut branches := 1
  let mut columns := 1
  for size in widths, split in used do
    if split then
      if openGoal then branches := min fan (branches * size)
    else columns := columns + size
  return columns > 1 && branches * columns < fan

-- Aim at the residual telescope of the actual goal, including a
-- possible product. The result head must already be rigid.
private def visit (ds : Array Entry) (start count : Nat) (idx : Index)
    (g : Site) (room : Nat) (supply : Supplies) : Work (Row × Pending) := do
  pay (weight g.ty)
  let mut out := Menu.mk room [] [] {}
  if let .closed extra false := supply then
    if !supply.mixed && g.pattern.isNone && LFRelative.comparison g.ty && paired g.ty == extra.pairs then
      pay (2*price g.ty)
      if let some c := g.numeral ds start count .decide then
        guard (room > 0)
        out := {out with room := room-1,rev := [c]}
  let (target,goal) := Eliminators.telescope g.ty
  let scan := 1 + weight g.ty
  for i in [:g.stop] do
    pay scan
    let some s := beginAt ds g.stop (i+3) | continue
    let .pi _ dom cod := s.ty | continue
    let (args,res) := Eliminators.telescope s.ty
    pay args.length
    unless sameHead goal res || (goal == .nat && res == .nat) do continue
    let n := args.length - target.length
    if n == 0 || n ≥ 256 then continue
    -- The preceding pass already considered a terminal, nominal
    -- one-step application. Do not add a second copy of its key.
    if supply.higher then
      if supply matches .closed .. then pay (weight s.ty)
      let relevant := if supply.mixed then decisionDomain else supply.dynamic g.stop
      unless (args.take n).any (fun d => relevant d.2) do continue
    else if supply.mixed then
      pay (weight s.ty)
      unless numeric start count s.ty do continue
    else if n == 1 && terminal cod then
      pay (weight dom + weight cod)
      if Schema.object ds g.stop dom && Schema.object ds g.stop cod then continue
    let inputs := args.take n
    let mut supply := supply
    if let .closed extra false := supply then
      if extra.ranges.isSome then
        let some rows ← intervals inputs (extra.literals.getD []) | continue
        supply := .closed {extra with ranges := some rows} false
    if n > 1 && (← independent inputs) then
      out := {out with deferred := (s,0,inputs,supply)::out.deferred}
    else
      out ← progress ds start count idx g true supply n s 0 out
  return (out.rev.reverse,out.deferred.reverse)

-- A group is provisional until validateGroup replays every operand.
-- The key separates distinct obligations even at the same result type.
private def alternatives (ds : Array Entry) (start count : Nat) (idx : Index)
    (s : Spine) (q : Kernel.Grade) (a : Raw) (supply : Supplies) (m : Menu) :
    Work (List (List Raw) × Menu) := do
  let mut table : Std.HashMap (Raw × Requests × Requests) (List Raw) := {}
  let mut order := []
  for bucket in supply.buckets idx start count a do
    for j in bucket do
      pay 1
      let (trial,_) ← advance ds start ds.size s (.atom j) supply.mixed
      let some next := trial | continue
      let key := (next.ty,next.needs,next.literals)
      pay (2*(1 + weight next.ty + next.needs.length + next.literals.length))
      let old := table.getD key []
      if old.isEmpty then order := key::order
      table := table.insert key (.atom j::old)
  let names := order.reverse.map fun key => (table.getD key []).reverse
  let (fixed,m) ← fixedOperands ds ds.size supply (s.depth-1) q a m
  if fixed.isEmpty then return (names,m)
  pay (names.length + fixed.length)
  return (names ++ fixed.map fun t => [t],m)

-- Keep only a representative on the shared continuation, charging
-- every sibling now and reserving the same checks for registration.
private def factor (ds : Array Entry) (start count : Nat) (idx : Index)
    (g : Site) (root : Spine) (headCost : Nat) (supply : Supplies) :
    Nat → Spine → Nat → List (List Raw) → Menu → Work Menu
  | 0,s,spent,rev,m => do
    if rev.isEmpty then return ← finish ds start count g s headCost m supply
    let t : Template := ⟨root.term,rev.reverse⟩
    let fuel := headCost + spent + (← traversal root supply)
    let found ← finish ds start count g s (headCost+spent) ⟨m.room,[],[],{}⟩ supply
    let mut out := m
    for c in found.rev.reverse do
      pay (fuel + t.args.length)
      let next := {c with template := some t, templateFuel := fuel}
      out := {out with rev := next::out.rev}
    return {out with room := found.room}
  | n+1,s,spent,rev,m => do
    let .pi q a _ := s.ty | return m
    pay (1 + 3*weight a)
    unless supply.domain a do return m
    let (choices,next) ← alternatives ds start count idx s q a supply m
    let mut out := next
    for ids in choices do
      let fuel ← get
      let some (trial,left) := validateGroup ds start ds.size s ids fuel | failure
      guard (left < fuel)
      set left
      let some rep := trial | continue
      -- Leading singletons stay in the fixed head.
      if rev.isEmpty && ids.tail.isEmpty then
        out ← factor ds start count idx g rep (headCost+(fuel-left)) supply n rep 0 [] out
      else
        out ← factor ds start count idx g root headCost supply n rep (spent+(fuel-left)) (ids::rev) out
    return out

private def consume (ds : Array Entry) (start count : Nat) (idx : Index)
    (g : Site) (jobs : Pending) (room : Nat) (pack : Bool) : Work Row := do
  let mut out := Menu.mk room [] [] {}
  for (s,spent,inputs,supply) in jobs do
    pay (1 + inputs.length)
    let estimate ← dimensions idx start count g.stop inputs supply
    -- A dependent domain has no static count. Share choices exactly
    -- when their checked residual types and requests agree.
    let mut group := pack && !g.binding
    if group then
      if let some (fan,mass,widths) := estimate then group ← smaller g.pattern.isSome s.ty fan mass widths
    if group then
      out ← factor ds start count idx g s spent supply inputs.length s 0 [] out
    else
      if let some (fan,_,_) := estimate then
        if fan == 0 || fan > 4095 then continue
        pay fan
      out ← progress ds start count idx g false supply inputs.length s spent out
  return out.rev.reverse

private def deeper (ds : Array Entry) (start count : Nat) (idx : Index)
    (sites : List Site) (pins : Schema.Pins) (old : List Row)
    (supply : Array Supplies := #[]) :
    Work (Option (List Row) × List (Site × Pending)) := do
  pay (sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095 - used
  let mut rev := []
  let mut todo := []
  for g in sites, i in [:sites.length] do
    let (indexed,jobs) ← if pins[i]?.join.isSome then pure ([],[])
      else visit ds start count idx g room (supply[i]?.getD .names)
    room := room - indexed.length
    rev := indexed::rev
    todo := (g,jobs)::todo
  let rows := if room < 4095 - used then some (append old rev.reverse) else none
  return (rows,todo.reverse)

private def products (ds : Array Entry) (start count : Nat) (idx : Index)
    (todo : List (Site × Pending)) (initial old : List Row)
    (required pack : Bool) : Work (Option (List Row)) := do
  let used := old.foldl (fun n row => n + row.length) 0
  pay (todo.length + old.length + used)
  guard (used < 4095)
  let mut room := 4095 - used
  let mut rev := []
  for (g,jobs) in todo, row in initial do
    if row.isEmpty == required then
      let more ← consume ds start count idx g jobs room pack
      room := room - more.length
      rev := more::rev
    else
      rev := []::rev
  return if room < 4095 - used then some (append old rev.reverse) else none

end Applications

-- Lambda bodies are part of the exact template key.
private def proofSize : Raw → Nat
  | .app f x => 1 + proofSize f + proofSize x
  | .lam b => 1 + proofSize b
  | _ => 1

-- Only a candidate with ports needs pairwise overlap checks.
private def checkCost (rows : List Row) : Nat := Id.run do
  let mut cost := 0
  for row in rows do
    let mut mass := 0
    let mut active := 0
    let mut partialMass := 0
    for c in row do
      let form := c.form
      let n := 1 + weight c.actual + proofSize c.term + form.args.length + form.sizes.sum
      mass := mass + n
      unless form.args.isEmpty do
        active := active + 1
        partialMass := partialMass + n
    cost := cost + 4*(mass + active*mass + row.length*partialMass)
  return cost

private def portWide (frame start : Nat) (rows : List Row) : Option (Layout start) := do
  let slots ← ChoiceRelation.Port.checkedLayout (dimensions rows)
  let p ← wide frame start rows slots
  guard (compatible rows p.reduced)
  return p

namespace Numerals
open Applications (Work pay)

private def scan (ds : Array Entry) : Work (List (Nat × Nat)) := do
  pay (2*ds.size)
  for d in ds do
    if d.ty matches .app .. then
      let some left := LFRelative.Meter.reserve d.ty (← get) | failure
      set left.val
      pay (5 * weight d.ty)
  return inventory ds

private def collect (ds : Array Entry) (start count : Nat) (sites : List Site)
    (pins : Schema.Pins) (old : List Row) (entries : List (Nat × Nat)) : Work (Option (List Row)) := do
  pay (sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095 - used
  let mut rev := []
  for g in sites, i in [:sites.length] do
    let mut row := []
    if g.pattern.isNone && pins[i]?.join.isNone then
      if g.binding && g.ty == .nat then
        pay entries.length
        for n in before g.stop entries do
          pay 2
          let some c := g.numeral ds start count (.num n) | failure
          guard (0 < room)
          room := room-1
          row := c::row
      else if g.ty matches .app .. then
        let scanCost := 1 + weight g.ty
        for j in [:g.stop] do
          pay scanCost
          let some d := ds[j]? | failure
          unless sameHead g.ty d.ty do continue
          pay (2*(price g.ty + weight d.ty))
          let some c := g.numeral ds start count (.atom (j+3)) | continue
          guard (0 < room)
          room := room-1
          row := c::row
    rev := row.reverse::rev
  if room = 4095 - used then return none
  pay (2*(4095-room))
  return some (Applications.append old rev.reverse)

-- More variable occurrences than slots imply a repeat. It can link
-- an earlier name to a literal even when neither was fixed in the query.
private def demand (ds : Array Entry) (start count : Nat) : Nat → Raw → Bool
  | left,.app f (.atom i) =>
    (decide (start+3 ≤ i ∧ i < start+3+count) && Schema.prior ds ds.size i == some .nat) ||
      demand ds start count left f
  | _,.app _ (.num _) | 0,.app _ (.var _) => true
  | left+1,.app f (.var _) => demand ds start count left f
  | _,_ => false

private def patterns (ds : Array Entry) (start count : Nat) (sites : List Site)
    (old : List Row) : Work (Option (List Row)) := do
  pay (sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095 - used
  let mut rev := []
  for g in sites do
    let mut row := []
    if let some q := g.pattern then
      if q.arity = 0 then
        rev := []::rev
        continue
      pay (weight q.goal)
      if demand ds start count q.arity q.goal then
        let scanCost := 1 + weight q.goal
        for d in ds, i in [:ds.size] do
          pay scanCost
          unless sameHead q.goal d.ty do continue
          let n := weight q.goal + weight d.ty
          pay (n*(n+1))
          let some (literal,first) := instanceOf g q d.ty true | continue
          unless flat literal.ty do continue
          let choices := if literal.ty = first.ty then [literal] else [first,literal]
          for a in choices do
            -- Pay for both local checks and their registration.
            pay (2*(price a.ty + weight d.ty))
            let some captures := aliasNeeds ds start count q a.ty | continue
            let term := Raw.atom (i+3)
            -- A mixed capture can also require an ordinary result check.
            unless captures.literals.isEmpty do pay (2*(price a.ty + weight d.ty))
            let some c := if captures.literals.isEmpty then a.numeral ds start count term
              else a.registeredCandidate ds start count term none | continue
            guard (room > 0)
            room := room - 1
            row := {c with captures := some captures} :: row
    rev := row.reverse::rev
  if room = 4095 - used then return none
  return some (Applications.append old rev.reverse)

-- Direct public comparison goals can suggest missing whole naturals.
-- The exact row index, never a resolved value or an alias, is the key.
-- This table only appends proposals. Every query still needs evidence.
private def comparisons (ds : Array Entry) (start count : Nat)
    (sites : List Site) (queries : List Query) (pins : Schema.Pins) (old : List Row)
    (transitive := false) : Work (Option (List Row)) := do
  -- Index the ground endpoints once and reserve another scan for
  -- independent registration. Account for all old and new cells before
  -- enumerating any interval, including values already in the row.
  pay (2*(sites.length + old.length) + 12*queries.length)
  if transitive then
    unless queries.any (fun q => q.arity == 0 && (q.goal matches .app (.app .lt (.atom _)) (.atom _)))
      do return none
    -- Two runs: construction and independent registration. Visit
    -- each vertex once and each public edge a constant number of
    -- times, including both folds and their indexed endpoint checks.
    pay (2*(4*ds.size + 8*count + 48*queries.length))
  let ws := if transitive then propagate ds start count queries else windows queries
  let mut used := 0
  let mut fresh := 0
  let mut extent := 0
  let mut slots := #[]
  for g in sites, row in old, i in [:sites.length] do
    used := used + row.length
    pay (3*row.length)
    if i ≥ count || !g.binding || g.ty != .nat || pins[i]?.join.isSome then continue
    -- No assignment can be placed with this actual row empty.
    -- Fund the narrower transferred windows first, then retry the
    -- direct inventory after a complete table has been secured.
    if !transitive && count > 1 && row.isEmpty && (ws[start+i]?.bind (·.upper)).isNone then
      return none
    let some w := ws[start+i]? | continue
    let some h := w.upper | continue
    let width := h-w.lower
    if width = 0 || width > 4095 then continue
    let known := Std.HashSet.ofList (row.filterMap fun c =>
      match c.term with
      | .num n => if w.accepts n then some n else none
      | _ => none)
    fresh := fresh + (width-known.size)
    extent := extent + width
    if used + fresh > 4095 then return none
    slots := slots.push (i,g,w.lower,width,known)
  if fresh = 0 then return none
  if used + fresh > 4095 then return none
  pay (3*extent + 4*fresh + used + 2*sites.length)
  let mut added := Array.replicate sites.length []
  for (i,g,lo,width,known) in slots do
    let mut row := []
    for j in [:width] do
      let n := lo+j
      unless known.contains n do
        let some c := g.numeral ds start count (.num n) | failure
        row := c :: row
    added := added.setIfInBounds i row.reverse
  return some (Applications.append old added.toList)

end Numerals

-- A still-empty row may need other source offers before a plan exists.
-- Once covered, it keeps its checked layout on any failed extension.
private structure Selection (start : Nat) where
  rows : List Row
  table : Option (Layout start)
  fuel : Nat

-- Only a complete, funded proposal with ports can merit an unpacked
-- retry. Remember that decision while scanning for the layout cost.
private def hasPorts (rows : List Row) :=
  rows.any (fun row => row.any (·.template.isSome))

private def install (frame start : Nat) (prior : Selection start) (more : Option (List Row))
    (fuel : Nat) : Option (Selection start × Bool) := do
  let some rows := more | return ({prior with fuel},false)
  if rows.any List.isEmpty then return (⟨rows,none,fuel⟩,false)
  let packed := hasPorts rows
  let fee := if packed then checkCost rows else 0
  guard (fee ≤ fuel)
  let rest := fuel-fee
  let result := if packed then portWide frame start rows else wide frame start rows
  match result with
  | some p => return (⟨p.rows,some p,rest⟩,false)
  | none => return ({prior with fuel := rest},packed)

private theorem retry_iff {frame start fuel : Nat} {prior next : Selection start} {more} :
    install frame start prior more fuel = some (next,true) ↔
      ∃ rows, more = some rows ∧ rows.any List.isEmpty = false ∧ hasPorts rows ∧
        checkCost rows ≤ fuel ∧ portWide frame start rows = none ∧
        {prior with fuel := fuel - checkCost rows} = next := by
  cases more with
  | none => simp [install]
  | some rows =>
    by_cases empty : rows.any List.isEmpty
    · simp [install,empty,-List.any_eq_false]
    cases packed : hasPorts rows with
    | false => cases place : wide frame start rows <;> simp [install,empty,packed,place,guard]
    | true =>
      cases place : portWide frame start rows <;>
        simp [install,empty,packed,place,guard,Option.bind_eq_some_iff,-List.any_eq_false]

#print axioms retry_iff

private def grow (frame : Nat) {start : Nat} (prior : Selection start)
    (work : Applications.Work (Option (List Row))) : Option (Selection start) := do
  let (more,left) ← work.run prior.fuel
  return (← install frame start prior more left).1

private def extendRows (frame : Nat) (ds : Array Entry) (start count : Nat)
    (idx : Applications.Index) (todo : List (Site × Applications.Pending))
    (initial : List Row) (old : Selection start) (required : Bool) :
    Option (Selection start) := do
  let mut left := old.fuel
  for pack in [true,false] do
    let (attempt,remaining) ← (Applications.products ds start count idx todo initial old.rows
      required pack).run left
    let (next,retry) ← install frame start old attempt remaining
    unless retry do return next
    left := next.fuel
  return {old with fuel := left}

-- Reuse the same prefix and operand index. Only the declaration
-- inventory and this site's written goal can supply literals.
private def numbers (ds : Array Entry) (sites : List Site) (entries : List (Nat × Nat))
    (make : List Raw → Applications.Supplies := .numbers) :
    Applications.Work (Array Applications.Supplies) := do
  let mut supply := #[]
  let extent := entries.length
  Applications.pay extent
  let all := entries.map fun p => Raw.num p.1
  for g in sites do
    Applications.pay (1 + 2*weight g.ty)
    let fixed := Numerals.goalNumbers g.ty
    if g.stop = ds.size && fixed.isEmpty then
      supply := supply.push (make all)
    else
      Applications.pay (4*(extent + fixed.length))
      let choices := Numerals.before g.stop entries ++ fixed
      let keys := (FreshFrontier.collectWith ∅ (choices.map (·,()))).2.map fun p => Raw.num p.1
      supply := supply.push (make keys)
  return supply

private def functions (ds : Array Entry) (sites : List Site) :
    Applications.Work (Array Applications.Supplies) := do
  Applications.pay (ds.size + sites.length)
  let mut types := []
  let mut relevant := false
  for d in ds, i in [:ds.size] do
    if d.ty == .universe then types := (i+3)::types
    else if !relevant && (d.ty matches .pi ..) then
      Applications.pay (weight d.ty)
      let (args,result) := Eliminators.telescope d.ty
      relevant := result != .universe && args.any (fun d => d.2 matches .pi .. | .universe)
  unless relevant do return #[]
  return Array.replicate sites.length (.functions types.reverse)

-- A closed comparison can have a named hypothesis independently
-- of its truth. Locate the first visible unary producer of each
-- domain so candidate generation only scans relevant prefixes.
private def closed (ds : Array Entry) : Applications.Work (Bool × Applications.Closed) := do
  Applications.pay ds.size
  let mut m : Applications.Closed := {}
  let mut relevant := false
  for j in [:ds.size] do
    let i := ds.size-1-j
    let some d := ds[i]? | failure
    if d.ty == .universe then
      m := {m with types := (i+3)::m.types}
    else if LFRelative.comparison d.ty then
      Applications.pay (weight d.ty)
      let push := fun xs : Option (List Nat) => some ((i+3)::xs.getD [])
      m := {m with
        hypotheses := m.hypotheses.alter d.ty push
        pairs := m.pairs || Applications.paired d.ty}
    else if let .pi _ _ b := d.ty then
      Applications.pay (2*weight d.ty)
      let (args,result) := Eliminators.telescope d.ty
      if result == .universe then continue
      if args.any (fun d => Applications.decisionDomain d.2) then relevant := true
      m := {m with
        producers := m.producers.insert b i
        pairs := m.pairs || args.any (fun d => Applications.paired d.2)}
  return (relevant,m)

private def moreCalls (frame : Nat) (ds : Array Entry) (start count : Nat)
    (sites : List Site) (pins : Schema.Pins) (idx : Applications.Index)
    (choices : Applications.Work (Array Applications.Supplies))
    (old : Selection start) : Option (Selection start) := do
  let (supply,left) ← choices.run old.fuel
  if supply.isEmpty then return {old with fuel := left}
  let ((indexed,todo),left) ← (Applications.deeper ds start count idx sites pins old.rows supply).run left
  let (current,_) ← install frame start old indexed left
  let initial := current.rows
  let next ← if current.table.isNone then
      extendRows frame ds start count idx todo initial current true
    else pure current
  return (extendRows frame ds start count idx todo initial next false).getD next

-- Widen only the binding rows of an already placed table. The short
-- application keeps its position and all conversion and guard requests.
-- Replay the very same spine at each distinct expansion depth.
private def expansions (ds : Array Entry) (start count : Nat)
    (sites : List Site) (old : List Row) : Applications.Work (Option (List Row)) := do
  let used := old.foldl (fun n row => n + row.length) 0
  Applications.pay (sites.length + old.length + used)
  let mut room := 4095 - used
  let mut rev := []
  for g in sites, row in old do
    let mut extra := []
    if g.binding && !terminal g.ty then
      Applications.pay (weight g.ty)
      let fields := (Eliminators.telescope g.ty).1.length
      for c in row do
        let .app .. := c.term | continue
        let some grant := c.spineFuel | continue
        let fuel ← get
        let some left := LFRelative.Meter.reserve c.term fuel | failure
        set left.val
        let dim := EventText.CoreReduct.dimensions c.term
        let size := dim.1
        Applications.pay size
        let provenance := if Numerals.everyLiteral (fun _ => false) c.term then 0
          else size*(size + 8*size*size)
        for i in [:fields] do
          guard (room > 0)
          let n := i+1
          let (nodes,height) := Eta.size dim n
          if nodes > 32768 || height > 256 then break
          -- Prepay construction, checking and final registration.
          -- Check depth as well as total size before adding the row.
          Applications.pay (provenance + 2*(grant + 2*price g.ty + nodes*(nodes+8)))
          let term := Eta.expand n c.term
          let offer := {c with term}
          if g.candidate ds start count term c.spineFuel == some offer then
            extra := offer::extra
            room := room-1
    rev := extra.reverse::rev
  if room = 4095-used then return none
  return some (Applications.append old rev.reverse)

-- Only a ground goal that applies an earlier function to a literal
-- can request this widening. A slot index is never a stored value.
private def applies (start count : Nat) : Raw → Bool
  | .app f (.app (.atom i) (.num _)) =>
    decide (start+3 ≤ i ∧ i < start+3+count) || applies start count f
  | .app f _ => applies start count f
  | _ => false

-- Collect the actual proof alternatives first. Unobserved bindings
-- gain no extra offers, even when their types are identical.
private def sampledRows (ds : Array Entry) (start count : Nat)
    (sites : List Site) (pins : Schema.Pins) (old : List Row) :
    Applications.Work (Option (List Row × Option (List Row))) := do
  Applications.pay (2*sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095-used
  let mut active : Std.HashSet Nat := {}
  let mut added : Array Row := Array.replicate sites.length []
  for g in sites, i in [:sites.length] do
    if g.binding || g.pattern.isSome then continue
    Applications.pay (weight g.ty)
    unless applies start count g.ty do continue
    let mut rev := []
    for j in [:g.stop] do
      Applications.pay (1 + weight g.ty)
      let some d := ds[j]? | failure
      unless sameHead g.ty d.ty do continue
      Applications.pay (2*(price g.ty + price d.ty))
      let some c := g.sampled ds start count (.atom (j+3)) | continue
      guard (room > 0)
      room := room-1
      for s in c.samples do active := active.insert s.row
      rev := c::rev
    added := added.setIfInBounds i rev.reverse
  if active.isEmpty then return none
  let inventory ← Numerals.scan ds
  let mut repeated := #[]
  for g in sites, i in [:count] do
    unless active.contains i && pins[i]?.join.isNone do continue
    let .pi q .nat .nat := g.ty | continue
    Applications.pay inventory.length
    if q = .many then repeated := repeated.push (g,i)
    let ns := Numerals.before g.stop inventory
    -- A unary body uses at most six syntax nodes. Include both
    -- operand orders and the replay of each independent judgment.
    let width := match q with
      | .zero => ns.length
      | .one => 1 + 4*ns.length
      | .many => 1 + 5*ns.length
    guard (width ≤ room)
    Applications.pay (48*(1 + 5*ns.length))
    let mut rev := []
    for t in Scalar.terms q ns do
      let some c := g.sampled ds start count t | failure
      guard (room > 0)
      room := room-1
      rev := c::rev
    added := added.setIfInBounds i rev.reverse
  Applications.pay (2*(4095-room) + 3*sites.length)
  let rows := Applications.append old added.toList
  if rows.any List.isEmpty then return none
  let widths := (rows.map List.length).toArray
  let mut extra := 2*sites.length + (4095-room) + 2*48*repeated.size
  -- Preserve the allowance for both placement and registration.
  -- The layout now carries the evidence for the second pass.
  for r in rows do
    for c in r do
      for s in c.samples do
        let some n := widths[s.row]? | failure
        Applications.pay (2*(1 + observedCost*n))
        extra := extra + 2*(1 + observedCost*(n+2))
  let packed := rows.any (fun row => row.any (·.template.isSome))
  if packed then Applications.pay (checkCost rows)
  -- Reuse the funded sites and inventory. A repeated input is
  -- available only at a reusable binder and adds no new literals.
  -- Reserve for both layouts so the shorter one is still available.
  let prior := some (rows,none)
  if repeated.isEmpty || 2*repeated.size > room || extra > (← get) then return prior
  Applications.pay extra
  let mut expanded := rows.toArray
  for (g,i) in repeated do
    let some row := expanded[i]? | return prior
    let some more := (Scalar.repeats .many).mapM (g.sampled ds start count) | return prior
    expanded := expanded.setIfInBounds i (row ++ more)
  let more := expanded.toList
  if packed then
    let fee := checkCost more
    if fee > (← get) then return prior
    Applications.pay fee
  return some (rows,some more)

private def sampledLayout (frame start : Nat) (rows : List Row) : Option (Layout start) := do
  let slots ← ChoiceRelation.Port.checkedLayout (dimensions rows)
  let tier := Tier.observed (demands rows) frame slots (observations rows)
  let ⟨p,h⟩ ← (tier.lower (Label.base start) (factors rows)).attach
  guard (compatible rows p)
  return ⟨tier,rows,p,h,rfl,fun _ => rfl⟩

-- A direct source operation can propose values only for the exact
-- declaration slot it names. Preserve all earlier choices in order.
private def appendOffers (ds : Array Entry) (start count : Nat)
    (extraValues : List (Nat × Nat)) (sites : List Site) (pins : Schema.Pins)
    (rows : List Row) : Applications.Work (Option (List Row)) := do
  let targets := rows.take count
  let cells := targets.foldl (fun n row => n + row.length) 0
  Applications.pay (rows.length + 3*cells)
  let offers := extraValues.groupByKey Prod.fst
  let mut appended := []
  let mut size := rows.foldl (fun n row => n + row.length) 0
  let mut grew := false
  for g in sites, row in targets, i in [:count] do
    let mut extra := []
    if g.binding && g.ty == .nat && pins[i]?.join.isNone then
      let mut known := Std.HashSet.ofList (row.filterMap fun c => match c.term with
        | .num n => some n
        | _ => none)
      for (_,n) in offers.getD (start+i) [] do
        if known.contains n then continue
        guard (size < 4095)
        let some c := g.numeral ds start count (.num n) | failure
        known := known.insert n
        extra := c::extra
        size := size+1
        grew := true
    appended := extra.reverse::appended
  if !grew then return none
  return some (Applications.append rows appended.reverse)

-- Preserve an existing proof and every alias. Only a missing whole
-- numeral can extend a binding row. Bound each guard visit before
-- collecting the requests and pay twice for the inventory and scans,
-- including the independent source check in Numerals.fused.
private def queryPoints (ds : Array Entry) (start count : Nat)
    (sites : List Site) (queries : List Query) (pins : Schema.Pins) (rows : List Row) :
    Applications.Work (Option (List Row)) := do
  guard (count > 0 && !queries.isEmpty)
  Applications.pay (2*rows.length)
  let mut size := 0
  for row in rows.drop count do
    Applications.pay (2*row.length)
    for c in row do
      Applications.pay (2*c.guards.length)
      size := size+c.guards.length
  if size == 0 then return none
  let before ← get
  let _ ← Numerals.scan ds
  Applications.pay (2*(before-(← get)))
  let seen := Numerals.index (Numerals.facts ds)
  let steps := Endpoints.probesFor seen queries
  -- One peer probe and at most two endpoint probes per guard.
  Applications.pay (2*(4*ds.size + 8*count + 56*queries.length + size*(20 + 8*steps)))
  let offers := Endpoints.queryOffers ds start count queries (Numerals.queryTests count rows) seen
  appendOffers ds start count offers sites pins rows

private def addComputed (ds : Array Entry) (start count : Nat) (sites : List Site)
    (qs : List Query) (pins : Schema.Pins) (rows : List Row) :
    Applications.Work (Option (List Row)) := do
  Applications.pay (4*(rows.length + qs.length))
  let extra := (Numerals.preimages count qs rows).map fun (k,n) => (start+k,n)
  appendOffers ds start count extra sites pins rows

private def addFixed (ds : Array Entry) (start count : Nat)
    (checks : List LFRelative.Sequence.Check) (sites : List Site) (pins : Schema.Pins)
    (rows : List Row) : Applications.Work (Option (List Row)) := do
  Applications.pay (12*checks.length)
  appendOffers ds start count (Fixed.offers ds checks) sites pins rows

-- Keep the unguarded placement alongside its checked version. Joining
-- two reports must re-lower only the combined test, never intersect it
-- with either of the two earlier masks.
private structure Audited (s : Schedule) (start : Nat) where
  original : Layout start
  val : Layout start × Fixed.Coverage
  same : val.1.rows = original.rows
  tested : Tested s start val.1.rows val.1.tier val.2

private def placeJoint (s : Schedule) (frame start : Nat) (layout : Layout start)
    (bits : List Bool) (status : Fixed.Coverage)
    (evidence : let k := Fixed.span s start
                Fixed.Funded s start (Fixed.columns layout.rows k)
                  ((layout.rows.take k).map List.length) bits status) :
    Option (Audited s start) := do
  let k := Fixed.span s start
  let sizes := (layout.rows.take k).map List.length
  let ⟨q,h⟩ ← (ChoiceRelation.Joint.lower layout.reduced sizes bits).attach
  if s.targets.length > 1 then
    let slots ← ChoiceRelation.Port.checkedLayout (dimensions layout.rows)
    guard (Tier.fits frame slots q)
  let tier := Tier.joint layout.tier sizes bits
  have placed : tier.lower (Label.base start) (factors layout.rows) = some q := by
    have enough : sizes.length ≤ (factors layout.rows).length := by simp [sizes,factors]; omega
    simp [tier,Tier.lower,layout.lowered,enough,guard,h]
  return ⟨layout,(⟨tier,layout.rows,q,placed,layout.active,layout.sampled⟩,status),rfl,
    .inr (.inl ⟨layout.tier,bits,rfl,evidence⟩)⟩

private theorem Audited.funded {s : Schedule} {start : Nat} (a : Audited s start)
    {prior sizes bits} (owned : s.checks.isEmpty = false)
    (tier : a.val.1.tier = .joint prior sizes bits) :
    let k := Fixed.span s start
    sizes = (a.original.rows.take k).map List.length ∧
    Fixed.Funded s start (Fixed.columns a.original.rows k) sizes bits a.val.2 := by
  rcases a.tested with ⟨empty,_⟩ | ⟨_,_,placed,paid⟩ | ⟨_,_,_,_,_,_,unary,_⟩
  · simp [empty] at owned
  · cases Tier.joint.inj (tier.symm.trans placed) with
    | intro _ eq =>
      obtain ⟨rfl,rfl⟩ := eq
      rw [←a.same]
      exact ⟨rfl,paid⟩
  · cases tier.symm.trans unary

-- Try an exact union at the wider table. Failure keeps the previous
-- checked menu. Only columns with identical visible prefixes may lend
-- earlier positive positions to this particular schedule.
private def unite {s : Schedule} {start : Nat} (frame : Nat) (old next : Audited s start) :
    Option (Audited s start) := do
  if owned : s.checks.isEmpty = false then
    match prior : old.val.1.tier, later : next.val.1.tier with
    | .joint _ small before, .joint _ large now =>
      unless before.any id do return next
      let k := Fixed.span s start
      let ⟨bits,hit⟩ ← (Fixed.merge (Fixed.columns old.original.rows k)
        (Fixed.columns next.original.rows k) small large before now).attach
      if bits == now then return next
      have paid := (old.funded owned prior).2
      have wide := next.funded owned later
      have cert := Fixed.Funded.union paid wide.2 hit
      placeJoint s frame start next.original bits .incomplete (by dsimp only; rw [←wide.1]; exact cert)
    | _,_ => failure
  else failure

private def enforce (s : Schedule) (frame start fuel : Nat) (layout : Layout start) :
    Option (Audited s start) := do
  if clear : s.checks.isEmpty then
    return ⟨layout,(layout,.full),rfl,.inl ⟨List.isEmpty_iff.mp clear,rfl⟩⟩
  let k := Fixed.span s start
  let sizes := (layout.rows.take k).map List.length
  let width ← ChoiceRelation.Joint.width sizes 1
  -- Prepay digit extraction and term lookups for every rank. A single
  -- visible binding keeps the original replay grant.
  let fee := if k = 1 then 3*width else
    s.checks.length + 2*sizes.sum + (3*k+2)*width + ChoiceRelation.Joint.factorFee sizes width
  guard (0 < k ∧ fee ≤ fuel)
  let left := fuel-fee
  let result := Fixed.audit s start left (Fixed.columns layout.rows k) sizes
  placeJoint s frame start layout result.bits result.coverage (.paid _ _ left)

-- This path uses only an unspent replay grant. A failed public width
-- check precedes all joint replay and none of the usual layouts worked.
-- Pay for the prefix scan, row ordinals and mask construction before
-- distributing the remaining allowance over individual candidates.
private def sparse (s : Schedule) (frame start fuel : Nat) (layout : Layout start) :
    Option (Audited s start) := do
  let k := min (Fixed.span s start) s.targets.length
  let visible := layout.rows.take k
  let sizes := visible.map List.length
  guard ((ChoiceRelation.Joint.width sizes 1).isNone)
  let total := sizes.sum
  let fee := s.decls.length + s.checks.length + 4*k + 3*total
  guard (1 < k ∧ 0 < total ∧ fee < fuel)
  let grant := (fuel-fee)/total
  let ds := s.decls.toArray
  for item in visible.zipIdx.attach do
    let i := item.val.2
    let row := item.val.1
    let mask := Fixed.oneMask ds s.checks start i grant row
    unless mask.any id do continue
    let ⟨q,h⟩ ← (ChoiceRelation.Joint.atRow layout.reduced i mask).attach
    let slots ← ChoiceRelation.Port.checkedLayout (dimensions layout.rows)
    guard (Tier.fits frame slots q)
    let tier := Tier.unary layout.tier i mask
    have inPrefix : visible[i]? = some row := List.mem_zipIdx_iff_getElem?.mp item.property
    have lt := (List.getElem?_eq_some_iff.mp inPrefix).choose
    have seen : i < k ∧ i < layout.rows.length := by
      simp [visible] at lt
      omega
    have valid : i < s.targets.length := Nat.lt_of_lt_of_le seen.1 (Nat.min_le_right ..)
    have placed : tier.lower (Label.base start) (factors layout.rows) = some q := by
      have enough : i < (factors layout.rows).length := by simpa [factors] using seen.2
      simp [tier,Tier.lower,layout.lowered,enough,guard,h]
    have slot : layout.rows[i]? = some row := by
      simpa [visible,List.getElem?_take,seen.1] using inPrefix
    return ⟨layout,(⟨tier,layout.rows,q,placed,layout.active,layout.sampled⟩,.incomplete),rfl,
      .inr (.inr ⟨layout.tier,i,row,grant,valid,slot,rfl,rfl⟩)⟩
  failure

private inductive Stage where
  | names
  | patterns
  | calls
  | callbacks
  | composed
  | done

-- Keep at most two complete menus for public capacity failures.
-- A mandatory offer can rescue a value before a wider query window
-- saturates, or the mandatory offer itself can be too expensive.
private structure Reserve (start : Nat) where
  first : Option (Layout start) := none
  fixed : Option (Layout start) := none
  unspent : Nat := 0

-- Preserve the already covered sites first. Empty sites share the
-- next allowance before any optional products can spend it.
private def augment (frame : Nat) (ds : Array Entry) (queries : List Query)
    (checks : List LFRelative.Sequence.Check) (start count : Nat)
    (cached : Option Applications.Index) (sites : List Site) (pins : Schema.Pins) (old : List Row)
    (fuel : Nat) (previous : Option (Layout start)) :
    Option (Layout start × Reserve start) := do
  let multi := !checks.isEmpty && count > 1
  let mut backup : Reserve start := { first := if multi then previous else none }
  let (idx,fuel) ← (catalog ds start count cached).run fuel
  let (first,left) ← (Applications.rows ds start count idx sites old).run fuel
  let prior := (first.bind (wide frame start)) <|> previous
  let seed := (prior.map Layout.rows).getD (first.getD old)
  let some ((indexed,todo),rem) := (Applications.deeper ds start count idx sites pins seed).run left
    | return (← prior, backup)
  let preferred := (indexed.bind (wide frame start)) <|> prior
  if multi && backup.first.isNone then backup := {backup with first := prior}
  let initial := (preferred.map Layout.rows).getD (indexed.getD seed)
  let extend := extendRows frame ds start count idx todo initial
  let mut selected := Selection.mk initial preferred rem
  if preferred.isNone then selected ← extend selected true
  let mut wideTried := false
  let mut entries := none
  let binding := sites.any fun g => g.binding && g.ty == .nat
  for stage in [Stage.names,.patterns,.calls,.callbacks,.composed,.done] do
    if multi && backup.first.isNone then backup := {backup with first := selected.table}
    if !wideTried && selected.table.isSome then
      let some next := extend selected false | return (← selected.table, backup)
      selected := next
      wideTried := true
    if let .done := stage then break
    if let .callbacks := stage then
      let some full := moreCalls frame ds start count sites pins idx (functions ds sites) selected
        | return (← selected.table, backup)
      selected := full
      continue
    if let .composed := stage then
      let some ((decisions,index),left) := (closed ds).run selected.fuel | return (← selected.table, backup)
      let decisions := decisions || sites.any (fun g => g.pattern.isNone && LFRelative.comparison g.ty)
      selected := {selected with fuel := left}
      -- Preserve the entire previously funded menu before adding
      -- callers that compare two names. In each case direct terms
      -- get a placement before optional nested applications.
      -- A query goal has no declaration of its own in the index.
      let paired := index.pairs || sites.any (fun g => g.pattern.isNone && Applications.paired g.ty)
      -- Fund named and nested calls before combining them with the
      -- same site-local literal choices used by ordinary applications.
      for mixed in (if idx.natural && decisions then [false,true] else [false]) do
        if mixed && !wideTried && selected.table.isSome then
          let some next := extend selected false | return (← selected.table, backup)
          selected := next
          wideTried := true
        for pairs in (if paired then [false,true] else [false]) do
          let index := {index with pairs}
          for compose in [false,true] do
            if (if compose then index.producers.isEmpty else !decisions) then continue
            let offers := if mixed then
                numbers ds sites (entries.getD []) fun ns => .closed {index with literals := some ns} compose
              else do
                Applications.pay sites.length
                pure (Array.replicate sites.length (.closed index compose : Applications.Supplies))
            let some full := moreCalls frame ds start count sites pins idx offers selected
              | return (← selected.table, backup)
            selected := full
      if idx.natural && decisions then
        -- Preserve every previously funded table before adding
        -- legal operands from strict guards on this head's inputs.
        if !wideTried && selected.table.isSome then
          let some next := extend selected false | return (← selected.table, backup)
          selected := next
          wideTried := true
        let offers := numbers ds sites (entries.getD []) fun ns =>
          .closed {index with pairs := true, literals := some ns, ranges := some #[]} false
        let some full := moreCalls frame ds start count sites pins idx offers selected
          | return (← selected.table, backup)
        selected := full
      continue
    if !binding && !idx.natural then continue
    if entries.isNone then
      let some (facts,left) := (Numerals.scan ds).run selected.fuel | return (← selected.table, backup)
      entries := some facts
      selected := {selected with fuel := left}
    let support := entries.getD []
    if let .calls := stage then
      let some full := moreCalls frame ds start count sites pins idx (numbers ds sites support) selected
        | return (← selected.table, backup)
      selected := full
    else if binding then
      let work := match stage with
        | .names => Numerals.collect ds start count sites pins selected.rows support
        | _ => Numerals.patterns ds start count sites selected.rows
      let some next := grow frame selected work | return (← selected.table, backup)
      selected := next
  if count = 0 then return (← selected.table, backup)
  if queries.any Query.arithmetic then
    let work := addComputed ds start count sites queries pins selected.rows
    let some next := grow frame selected work | return (← selected.table, backup)
    selected := next
  if multi then
    let work := addFixed ds start count checks sites pins selected.rows
    let some next := grow frame selected work | return (← selected.table, backup)
    backup := {first := backup.first <|> selected.table, fixed := next.table}
    selected := next
  -- Preserve any earlier lambda expansions before adding literals.
  -- If an empty row still needs a number, place it first instead.
  let ready := selected.table.isSome
  for expand in [ready,!ready] do
    if expand && selected.table.isNone then continue
    if !expand && (!binding || queries.isEmpty) then continue
    if multi && backup.first.isNone then backup := {backup with first := selected.table}
    let work := if expand then expansions ds start count sites selected.rows
      else Numerals.comparisons ds start count sites queries pins selected.rows
    let some next := grow frame selected work | return (← selected.table, backup)
    selected := next
  if !checks.isEmpty && !multi then
    let work := addFixed ds start count checks sites pins selected.rows
    let some next := grow frame selected work | return (← selected.table, backup)
    selected := next
  if queries.isEmpty then return (← selected.table, backup)
  if multi && backup.first.isNone then backup := {backup with first := selected.table}
  let transfer := binding && count > 1
  let extend := fun rows => Numerals.comparisons ds start count sites queries pins rows true
  -- Only a whole natural can rescue a missing natural row. Other
  -- fitted menus, including sampled functions, retain first priority.
  let needed := transfer && selected.table.isNone && (sites.zip selected.rows).any
    (fun (g,r) => g.binding && g.ty == .nat && r.isEmpty)
  if needed then
    let some next := grow frame selected (extend selected.rows) | return (← selected.table, backup)
    selected := next
  if multi && backup.first.isNone then backup := {backup with first := selected.table}
  -- Before dropping an incomplete menu, resolve any still-empty
  -- natural slot needed by a checked query decision.
  if selected.table.isNone && (sites.zip selected.rows).any
      (fun (g,r) => g.binding && g.ty == .nat && r.isEmpty) then
    let points := queryPoints ds start count sites queries pins selected.rows
    let some next := grow frame selected points | return (← selected.table, backup)
    selected := next
  let some (offers,left) := (sampledRows ds start count sites pins selected.rows).run selected.fuel
    | return (← selected.table, backup)
  let sampled := offers.bind fun (rows,more) =>
    more.bind (sampledLayout frame start) <|> sampledLayout frame start rows
  let prior := sampled <|> selected.table
  if !transfer then return (← prior, {backup with unspent := left})
  let current := (prior.map Layout.rows).getD selected.rows
  let work := Numerals.comparisons ds start count sites queries pins current (!needed)
  let some (more,fuel) := work.run left | return (← prior, backup)
  let some rows := more | return (← prior, {backup with unspent := fuel})
  if let some previous := sampled then
    -- This widening appends only whole naturals. Reserve a fresh
    -- placement of every enabled observation against the new table.
    let widths := (rows.map List.length).toArray
    let packed := if hasPorts rows then checkCost rows else 0
    let fee := previous.tier.observers.foldl (fun n d =>
      n + 2*(1 + observedCost * widths[d.row]?.getD 0)) packed
    if fee > fuel then return (previous,backup)
    return (← sampledLayout frame start rows <|> some previous,{backup with unspent := fuel-fee})
  let some (next,_) := install frame start selected (some rows) fuel | return (← prior, backup)
  return (← next.table, {backup with unspent := next.fuel})

-- Spend a spare public grant on a possible enlargement. Charge the
-- inventory and bound scans twice, including independent registration.
private def pairOffers (s : Schedule) (start : Nat) (sites : List Site) (pins : Schema.Pins)
    (rows : List Row) : Applications.Work (List Row) := do
  let count := s.targets.length
  let ds := s.decls.toArray
  let checks := s.checks
  Applications.pay (2*checks.length)
  guard (checks.any fun c => c.term == .decide &&
    (c.goal matches .app (.app .lt (.atom _)) (.atom _)))
  let before ← get
  let _ ← Numerals.scan ds
  Applications.pay (2*(before-(← get)))
  let seen := Numerals.index (Numerals.facts ds)
  -- At most one new number per target, irrespective of its magnitude.
  Applications.pay (2*(4*ds.size + 48*checks.length + count*(12+2*Endpoints.probes seen)))
  let offers := Endpoints.offers ds start count checks seen
  let some next ← appendOffers ds start count offers sites pins rows | failure
  return next

-- This pass follows ordinary placement, so all its additions are
-- appended after earlier aliases, literals and application choices.
private def widenPairs (s : Schedule) (frame start fuel : Nat)
    (sites : List Site) (pins : Schema.Pins) (old : Audited s start) :
    Option (Audited s start) := do
  let .joint prior sizes bits := old.val.1.tier | failure
  let (rows,left) ← (pairOffers s start sites pins old.val.1.rows).run fuel
  let widths := (rows.map List.length).toArray
  let fee := prior.observers.foldl (fun n d =>
    n + 2*(1 + observedCost * widths[d.row]?.getD 0)) (if hasPorts rows then checkCost rows else 0)
  guard (fee + 3*rows.length + (2*sizes.length+3)*bits.length ≤ left)
  let plan ← if prior.observers.isEmpty then portWide frame start rows
    else sampledLayout frame start rows
  let next ← enforce s frame start fuel plan
  guard (next.val.2 != .stalled)
  unite frame old next

-- Append only earlier names. Choosing such a name checks its usual
-- type obligations and also demands the original opaque endpoint.
private def redirectRows (s : Schedule) (ds : Array Entry)
    (start : Nat) (sites : List Site)
    (pins : Schema.Pins) (rows : List Row) : Applications.Work (List Row) := do
  guard (1 < pins.size)
  Applications.pay (ds.size + 2*rows.length)
  let count := s.targets.length
  let mut used := rows.foldl (fun n r => n + r.length) 0
  let mut changed := false
  let mut extras := []
  for g in sites, i in [:count] do
    let mut rev := []
    if let some j := pins[i]?.join then
      let some before := LFRelative.Meter.reserve g.ty (← get) | failure
      set before.val
      let cost := price g.ty
      for k in [:i] do
        let some d := ds[start+k]? | failure
        let some left := LFRelative.Meter.reserve d.ty (← get) | failure
        set left.val
        Applications.pay (2*(1 + cost + weight d.ty))
        let some c := g.candidate ds start count (.atom (start+3+k)) | continue
        guard (used < 4095)
        used := used+1
        rev := {c with redirect := some (k,j)}::rev
        changed := true
    extras := rev.reverse::extras
  guard changed
  Applications.pay (3*used + 4*rows.length)
  for q in s.queries do
    Applications.pay 1
    if q.arity != 0 || q.arithmetic then continue
    let some credit := LFRelative.Meter.reserve q.goal (← get) | failure
    set credit.val
    Applications.pay (8*weight q.goal)
    if let some (i,_) := LFRelative.Object.head q.goal then
      let some d := ds[i]? | failure
      let some left := LFRelative.Meter.reserve d.ty (← get) | failure
      set left.val
      Applications.pay (4*weight d.ty)
    guard (transportable ds q.goal)
  return Applications.append rows extras.reverse

-- Use only unspent work. Rebuild changed selector rows, retaining
-- every earlier checked position even if a new replay is inconclusive.
private def widenBindings (s : Schedule) (ds : Array Entry) (frame start fuel : Nat) (sites : List Site)
    (pins : Schema.Pins) (old : Audited s start) : Option (Audited s start) := do
  guard (pins.size < fuel)
  let growth := if pins.any Option.isSome then
      redirectRows s ds start sites pins old.original.rows
    else do
      let some rows ← queryPoints ds start s.targets.length sites s.queries pins old.original.rows
        | failure
      return rows
  let (rows,left) ← growth.run (fuel-pins.size)
  let widths := (rows.map List.length).toArray
  let fee := old.original.tier.observers.foldl (fun n d =>
    n + 2*(1 + observedCost * widths[d.row]?.getD 0)) (if hasPorts rows then checkCost rows else 0)
  let merge := match old.val.1.tier with
    | .joint _ sizes bits => 3*rows.length + (2*sizes.length+3)*bits.length
    | _ => 0
  guard (fee + merge ≤ left)
  let place ← if old.original.tier.observers.isEmpty then portWide frame start rows
    else sampledLayout frame start rows
  let next ← enforce s frame start (left-fee-merge) place
  if s.checks.isEmpty then return next
  guard (next.val.2 != .stalled)
  unite frame old next

-- The only filtering is in place, before augment. Each expansion
-- uses Applications.append (sampled repetitions use row ++ more).
-- A failed packed attempt retries from the same old rows. Hence
-- equal visible widths give the same terms, ranks and grants even
-- if later bindings or queries acquired new alternatives.
private def reconsider {s : Schedule} {start : Nat} (next : Audited s start)
    (earlier : Layout start) : Bool :=
  match next.val.1.tier with
  | .joint _ sizes _ =>
    next.val.2 != .full && (earlier.rows.take sizes.length).map List.length != sizes
  | _ => false

private def checkPrefix (s : Schedule) (ds : Array Entry) (same : ds = s.decls.toArray)
    (start fuel : Nat) : Option {_left : Nat // CheckedPrefix s start} := do
  if empty : s.definitions.isEmpty then return ⟨fuel,Or.inl empty⟩
  -- Pay for reading the table, taking the prefix and inspecting pin targets.
  let fee := 2 * s.definitions.size + start + s.targets.length
  guard (s.definitions.size ≤ start ∧ fee ≤ fuel)
  if prior : s.definitions.toList.all (fun p => decide (p.1 < start)) then
    match hit : LFRelative.Sequence.loop s.definitions .extended ds []
        (s.decls.take start) [] #[] [] [] (fuel-fee) with
    | .ok ([],left) =>
      return ⟨left,Or.inr ⟨fun i t h => of_decide_eq_true
        (List.all_eq_true.mp prior (i,t) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)),
        _,_,same ▸ hit⟩⟩
    | _ => failure
  else failure

def compile (s : Schedule) (frame : Nat) : Option (Problem s) := do
  let start := s.targets.head?.getD s.decls.length
  let count := s.targets.length
  guard (count + s.queries.length ≤ 4095)
  let ds := s.decls.toArray
  if order : s.targets = List.range' start count ∧ start + count ≤ s.decls.length then
    let ⟨left,formed⟩ ← (LFRelative.formation ds s.decls 0 LFRelative.allowance).attach
    let ⟨left,checked⟩ ← checkPrefix s ds rfl start left
    let cells := if s.queries.isEmpty then 0 else count
    guard (cells ≤ left)
    let ⟨(rem,pins),ready⟩ ←
      (validate ds start (remaining s (start+count)) (left-cells) (Array.replicate cells none)).attach
    let goals ← (List.range (count+s.queries.length)).mapM
      (siteAt ds s.queries.toArray start count)
    let ((idx,expanded),available) ← (reserve ds start count goals pins).run rem
    let all ← propose ds start count idx goals expanded pins
    -- Protect the existing alternatives and their validation grants.
    -- A formerly empty open row can use the application pass directly.
    let previous := place frame start expanded all
    let rs := (previous.map Layout.rows).getD all
    let tests := probes s start rs
    let grant := available / tests.length
    let ⟨left,validated⟩ ←
      (replay ds s.queries.toArray start count grant tests available).attach
    -- A multi-binding check reserves separate grants for widening
    -- and replay of each possible layout. A public capacity failure
    -- can keep the first complete menu, before any search or projection.
    let multi := !s.checks.isEmpty && count > 1
    let reserve := if s.checks.isEmpty then 0 else if multi then left/4 else left/2
    let credit := if multi then left - 3*reserve else left - reserve
    let initial := augment frame ds s.queries s.checks start count idx goals pins rs credit previous
      <|> previous.map (·,{})
    let check := enforce s frame start reserve
    let finish := fun (r : Audited s start) => do
      let ⟨_,⟨⟨tier,rs,p,ok,active,sampled⟩,status⟩,_,tested⟩ := r
      if h : rs.length = count + s.queries.length then
        if c : Numerals.fused s start rs ∧ pins.size ≤ count ∧ checkedPins s start pins rs then
          have ⟨registered,observed⟩ := (Numerals.fused_iff s start rs).mp c.1
          if extra : confirmed s start rs ∧ compatible rs p then
            if same : probes s start rs = tests ∧ covered tier rs then
              have paired := (covered_iff active sampled).mp same.2
              return ⟨_,rs,order.1,order.2,h,⟨_,_,_,_,ready,c.2⟩,
                Option.isSome_iff_exists.mpr ⟨_,formed⟩,checked,registered,observed,extra.1,
                ⟨grant,available,by rw [same.1]; exact Option.isSome_iff_exists.mpr ⟨_,validated⟩⟩,
                p,tier,ok,extra.2,paired.1,paired.2,status,tested⟩
      failure
    let publish := fun spare old => do
      if let some wider := widenBindings s ds frame start spare goals pins old then
        if let some p := finish wider then return p
      finish old
    match initial with
    | some (layout,backup) =>
      let broad := check layout
      -- A larger table gives each tuple less replay fuel. If every
      -- result is known, or no visible columns changed, the two
      -- unused grants can still fund an optional endpoint expansion.
      if let some old := broad then
        if !multi then return ← publish backup.unspent old
        unless backup.first.any (reconsider old) || backup.fixed.any (reconsider old) do
          let chosen := (widenPairs s frame start reserve goals pins old).getD old
          return ← publish backup.unspent chosen
      -- Use the saved menus' grants, then combine their checked
      -- positions. A failed merge keeps the earlier table.
      let fixed := backup.fixed.bind fun x =>
        if broad.all (fun r => reconsider r x) then check x else none
      let first := backup.first.bind fun x =>
        if (fixed <|> broad).all (fun r => reconsider r x) then check x else none
      let mut best := first
      for next in [fixed,broad].reduceOption do
        match best with
        | none => best := some next
        | some old => best := unite frame old next <|> best
      let chosen ← best <|> sparse s frame start reserve layout
      return ← publish backup.unspent chosen
    | none =>
      -- There was no prior layout. Seed missing slots, then rerun
      -- ordinary placement and replay with the remaining two grants.
      guard multi
      let (seed,_) ← (pairOffers s start goals pins rs).run reserve
      let (layout,backup) ← augment frame ds s.queries s.checks start count idx goals pins seed reserve (wide frame start seed)
      return ← publish backup.unspent (← check layout)
  else failure

#print axioms compile
end No.LFSequencePlan

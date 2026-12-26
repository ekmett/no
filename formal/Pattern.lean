import PlanExchange
import PlanLinear
import PlanTelescope
import PlanRename
import PlanOrder
import PlanProfile
import PlanRelation
import Relative
import PlanScope
import PlanCapacity

/- Build a family of applications from a source telescope alone.
   Heads sharing a multiset of premises use one argument tree. Different
   trees can still share a permutation of their linear leaves. -/
namespace No.Pattern
open Index
open PlanTree (Label)

-- Only heads whose argument order differs from the first need an entry.
-- Each key names a lexical declaration, including its local offset.
abbrev Orders := Std.HashMap Nat (List Nat)

-- In the body, group the leaves at the binder's type first. One of
-- these becomes local address zero. The other leaves refer to captures.
structure Binding where
  domain : Label
  extra : Nat
  rest : List Label
  order : List Nat

def Binding.captures (c : Binding) :=
  List.replicate c.extra c.domain ++ c.rest

def Binding.enter (c : Binding) (j : Nat) (js : List Nat) :=
  Exchange.move c.order ((js.map Nat.succ).insertIdx j 0)

def Binding.leave (c : Binding) (xs : List Nat) : Option (List Nat × Nat) := do
  let ys := Exchange.undo c.order xs
  let j ← ys.idxOf? 0
  guard (j ≤ c.extra)
  return ((ys.eraseIdx j).map Nat.pred,j)

-- Erased parameters are initially unknown. A position in the result
-- determines a value. Every repeated occurrence must agree with it.
private structure Answers where
  indices : Array (Option Ix)
  types : Array (Option Ty)
  equations : List Rigid.Equation
  -- Save each charge at its declaration position even when the
  -- solver visits these slots in a different order.
  charged : Array (List Nat)

private def assign {α : Type} [DecidableEq α] (xs : Array (Option α)) (i : Nat)
    (a : α) : Option (Array (Option α)) := do
  match ← xs[i]? with
  | some b => guard (a = b); return xs
  | none => return xs.setIfInBounds i (some a)

-- A raised argument has a unique preimage. Lowering followed by
-- raising detects references to a binder introduced inside the pattern.
private def recover {α : Type} [DecidableEq α] (drop lift : α → α) (x : α) : Option α :=
  let y := drop x
  if lift y = x then some y else none

private theorem recover_iff {α : Type} [DecidableEq α] {drop lift : α → α}
    (cancel : ∀ x, drop (lift x) = x) (x y : α) :
    recover drop lift x = some y ↔ lift y = x := by
  constructor
  · simp only [recover]
    split
    · rintro h
      rw [← Option.some.inj h]
      assumption
    · simp
  · rintro rfl
    simp [recover,cancel]

def lowerIndex (n : Nat) :=
  recover (replace fun j => .var (j-n)) (replace fun j => .var (j+n))

theorem lowerIndex_iff (n : Nat) (x y : Ix) :
    lowerIndex n x = some y ↔ replace (fun j => .var (j+n)) y = x := by
  apply recover_iff
  intro z
  induction z <;> simp_all [replace]

def lowerType (m t n : Nat) :=
  recover (renAll (· - n) (· - t) (· - m)) (renAll (· + n) (· + t) (· + m))

theorem lowerType_iff (m t n : Nat) (x y : Ty) :
    lowerType m t n x = some y ↔ renAll (· + n) (· + t) (· + m) y = x := by
  apply recover_iff
  intro z
  have sub (i : Nat) : (fun j => j-i) ∘ (fun j => j+i) = id := by
    funext; simp
  rw [renAll_comp,sub,sub,sub]
  -- The identity renaming cancels against identity substitution.
  have undo (a : Ty) : mixed Ix.var Ty.tvar (renAll id id id a) = a :=
    mixed_ren (fun _ => rfl) (fun _ => rfl) a
  rw [← undo (renAll id id id z),renAll_comp]
  exact undo z

private structure Depth where
  n : Nat := 0
  t : Nat := 0
  m : Nat := 0

private def index (d : Depth) (a b : Ix) (s : Answers) : Option Answers := do
  match a,b with
  | .var i,_ =>
    if i < d.n then
      guard (a = b)
      return s
    -- An unrestricted lexical head can retain the natural variables
    -- of its surrounding context beyond the declaration's own slots.
    if d.n + s.indices.size ≤ i then
      guard (b = .var (i - s.indices.size))
      return s
    let x ← lowerIndex d.n b
    return { s with indices := ← assign s.indices (i-d.n) x }
  | .add x y,.add u v | .mul x y,.mul u v =>
    index d y v (← index d x u s)
  -- Keep closed targets until all direct matches are known. A
  -- variable introduced inside the result cannot escape its binder.
  | .add ..,.lit n | .mul ..,.lit n =>
    let some e := lowerIndex d.n a | return s
    return {s with equations := ⟨0,e,n⟩ :: s.equations}
  | _,_ => guard (a = b); return s

private def indices (d : Depth) : List Ix → List Ix → Answers → Option Answers
  | [],[],s => some s
  | x::xs,y::ys,s => do indices d xs ys (← index d x y s)
  | _,_,_ => none

mutual
  private def matchTy (d : Depth) (a b : Ty) (s : Answers) : Option Answers := do
    match a,b with
    | .tvar i,_ =>
      if i < d.t then
        guard (a = b)
        return s
      if d.t + s.types.size ≤ i then
        guard (b = .tvar (i - s.types.size))
        return s
      return { s with types := ← assign s.types (i-d.t) (← lowerType d.m d.t d.n b) }
    | .family p xs,.family q ys =>
      guard (p = q)
      matchArgs d xs ys s
    | .motive i xs,.motive j ys =>
      guard (i = j)
      indices d xs ys s
    | .arr q x y,.arr r u v =>
      guard (q = r)
      matchTy d y v (← matchTy d x u s)
    | .arr q x y,.pi r v =>
      -- Specializing a domain to nat introduces an extra index slot.
      guard (q = r)
      matchTy d y (← IndexEvents.strengthen? v) (← matchTy d x (.base .nat) s)
    | .pi q x,.pi r y =>
      guard (q = r)
      matchTy { d with n := d.n+1 } x y s
    | .allTy x,.allTy y => matchTy { d with t := d.t+1 } x y s
    | .allMotive k x,.allMotive l y =>
      guard (k = l)
      matchTy { d with m := d.m+1 } x y s
    | .both x y,.both u v => matchTy d y v (← matchTy d x u s)
    | .neg x,.neg y => matchTy d x y s
    | _,_ => guard (a = b); return s
  termination_by structural a

  private def matchArgs (d : Depth) (xs ys : Args) (s : Answers) : Option Answers := do
    match xs,ys with
    | .nil,.nil => return s
    | .nat x xs,.nat y ys => matchArgs d xs ys (← index d x y s)
    | .ty x xs,.ty y ys => matchArgs d xs ys (← matchTy d x y s)
    | _,_ => failure
  termination_by structural xs
end

-- Count from the result back to the head. In particular, an ordinary
-- natural binder shifts the result's de Bruijn indices even though
-- that binder itself is absent from the result.
private inductive Site where
  | input
  | atNat (grade : Kernel.Grade) (slot : Nat)
  | typeArg (slot : Nat)
  | motiveArg (slot : Nat)

private def Site.live : Site → Option (Nat × Kernel.Grade)
  | .atNat .zero _ => none
  | .atNat q i => some (i,q)
  | _ => none

-- Each ordinary domain occurs before its remaining telescope. Matching
-- in the final result's slot numbering must skip those later binders.
private structure Domain where
  raw : Ty
  indices : Nat
  types : Nat
  motives : Nat

private def Domain.pattern (d : Domain) :=
  renAll (· + d.indices) (· + d.types) (· + d.motives) d.raw

private structure Scheme where
  result : Ty
  sites : List Site := []
  indices : Nat := 0
  types : Nat := 0
  motives : Nat := 0
  premises : List Rigid.Premise := []
  domains : List Domain := []

private def parameters (families : Bool) : Ty → Scheme
  | .arr .one a b =>
    let t := parameters families b
    let premises := match a with
      | .family key args => ⟨key,t.indices,args⟩ :: t.premises
      | _ => t.premises
    { t with
      sites := .input :: t.sites
      premises := premises
      domains := ⟨a,t.indices,t.types,t.motives⟩ :: t.domains }
  | .arr .many _ b =>
    let t := parameters families b
    { t with sites := .input :: t.sites }
  | .pi q b =>
    let t := parameters families b
    let (site,domains) := if q != .zero && (IndexEvents.strengthen? b).isSome then
        let ds := if q = .one then ⟨.base .nat,t.indices,t.types,t.motives⟩ :: t.domains else t.domains
        (Site.input,ds)
      else (.atNat q t.indices,t.domains)
    { t with sites := site :: t.sites, indices := t.indices+1, domains }
  | .allTy b =>
    let t := parameters families b
    { t with sites := .typeArg t.types :: t.sites, types := t.types+1 }
  | result@(.allMotive _ b) =>
    if families then
      let t := parameters families b
      { t with sites := .motiveArg t.motives :: t.sites, motives := t.motives+1 }
    else { result }
  | result => { result }

private def Scheme.leaf (t : Scheme) := t.sites.all fun | .input => false | _ => true

-- A producer query may leave its result open. An actual specialization
-- requires every erased slot. Live variables have their own finite domains.
private def Scheme.assigned (t : Scheme) (s : Answers) (result : Option Nat) := t.sites.all fun
  | .typeArg i => result == some i || s.types[i]?.join.isSome
  | .atNat .zero i => s.indices[i]?.join.isSome
  | _ => true

private def Scheme.resolved (t : Scheme) (s : Answers) := t.assigned s none

-- The budget is outside both failure and refinement. A request for
-- additional lexical distinctions cannot restore work already spent.
structure Refine where
  levels : Nat

-- Retain the first formation policy until it actually encounters a
-- fixed arithmetic operand. An exhausted pass cannot start another.
inductive Computed where
  | scan
  | needed
  | active
  | short

-- One deferred completion is available only after a lexical
-- opportunity and never after a rejected work charge.
inductive Completion where
  | idle | requested | active | blocked

-- An ordinary pass can notice that a projected signature might add
-- alternatives. Defer generating that signature until a matching
-- subject is actually in scope at an application site.
structure Budget where
  remaining : Nat
  watch : List Ty → Bool
  observed : Bool := false
  computed : Computed := .scan
  completion : Completion := .idle

abbrev Work := OptionT (ExceptT Refine (StateM Budget))

def run {α : Type} (job : Work α) (budget : Budget) : Option α × Budget :=
  let (result,done) := job.run.run.run budget
  (result.toOption.join,done)

def spend (cost := 1) : Work Unit := do
  let st ← get
  if cost > st.remaining then
    let mode := match st.computed with | .active => Computed.active | _ => .short
    set {st with computed := mode, completion := .blocked}
    failure
  set {st with remaining := st.remaining-cost}

-- The occurrence selects *lexical* variables, in argument order.
-- Require a genuine pattern: repeated formals could otherwise give
-- two canonical bodies the same instance.
def formals (known : Rigid.Known) (args : List Nat) : Option (List Nat) := do
  let slots ← args.mapM fun i => do
    if known.size ≤ i then return i-known.size
    let some (.var j) ← known[i]? | failure
    return j
  guard slots.Nodup
  return slots

def anchored (known : Rigid.Known) (args : List Nat) (target : Ty) :=
  (formals known args).map fun slots => abstractMotive slots target

theorem anchored_iff {known args target p} :
    anchored known args target = some p ↔
      ∃ slots, formals known args = some slots ∧ canonical slots p ∧
        instMany p (slots.map Ix.var) = target := by
  rw [anchored,Option.map_eq_some_iff]
  have distinct {slots} (hit : formals known args = some slots) : slots.Nodup := by
    simp [formals,guard,Option.bind_eq_some_iff] at hit
    exact hit.2
  exact exists_congr fun slots =>
    and_congr_right fun hit => abstractMotive_eq_iff (distinct hit) target p

-- Recover occurrences only at whole types and inside ordinary
-- family arguments. Going through a binder would change the scope.
-- A comparison can mention several unknowns or revisit a previous
-- one. It has no authority to fix an unknown natural index.
mutual
  private def samples (n : Nat) (known : Rigid.Known)
      (pat target : Ty) : Option (List Joint.Sample) := do
    match pat,target with
    | .motive i xs,_ =>
      if n ≤ i then return []
      let some args := xs.mapM (fun | .var j => some j | _ => none) | return []
      let some js := formals known args | return []
      return [⟨i,js,target⟩]
    | .family k xs,.family l ys =>
      guard (k = l)
      argumentSamples n known xs ys
    | .family ..,_ => failure
    | _,_ => return []
  termination_by structural pat

  private def argumentSamples (n : Nat) (known : Rigid.Known)
      (xs ys : Args) : Option (List Joint.Sample) := do
    match xs,ys with
    | .nil,.nil => return []
    | .nat _ xs,.nat _ ys => argumentSamples n known xs ys
    | .ty a xs,.ty b ys => return (← samples n known a b) ++ (← argumentSamples n known xs ys)
    | _,_ => failure
  termination_by structural xs
end

-- Inspect positions without inferring a body from the declaration
-- itself. With no substitution the variables retain their distinct
-- syntactic slots. This rejects unused binders before any local join.
private def observable (n : Nat) (known : Rigid.Known) (patterns : List Ty) : Bool := Id.run do
  let mut mask := 0
  for pat in patterns do
    for sample in (samples n known pat pat).getD [] do
      mask := mask ||| (1 <<< sample.slot)
  return mask == (1 <<< n)-1

-- Follow the entire telescope using final de Bruijn slots of each
-- kind. The ordinary premises independent of *all* unknown families
-- provide the rigid inputs. Keep the remaining domains intact so that
-- all observations made at one typed label will stay in one row.
private structure Template where
  result : Option Ty
  patterns : List Ty
  rigid : Scheme

private def template (a : Ty) (pre : Scheme) : Option Template := do
  let .allMotive .. := pre.result | failure
  let sc := parameters true a
  guard (sc.sites.all (·.live.isNone))
  let result := lowerType sc.motives 0 0 sc.result
  let mut domains := []
  let mut patterns := []
  for d in sc.domains do
    let pat := d.pattern
    match lowerType sc.motives 0 0 pat with
    | some core => domains := (⟨core,0,0,0⟩ : Domain)::domains
    | none => patterns := pat::patterns
  guard (observable sc.motives #[] (sc.result :: patterns))
  return ⟨result,patterns.reverse,{sc with domains := domains.reverse}⟩

-- Cache both views of the telescope once per lexical scope.
structure Declaration where
  id : Nat
  type : Ty
  ordinary : Bool
  private scheme : Scheme
  private higher : Option Template

def declarations (globals : List Ty) (start ordinary : Nat) : List Declaration :=
  (globals.zipIdx start).map fun (a,i) =>
    let sc := parameters false a
    ⟨i,a,decide (i < start + ordinary),sc,template a sc⟩

def assumptions (objects : List Ty) (grades : List Kernel.Grade) : List Declaration :=
  (objects.zip grades).zipIdx.filterMap fun
    | ((a,.many),i) =>
      let sc := parameters false a
      some ⟨i,a,true,sc,template a sc⟩
    | _ => none

def Declaration.leaf (d : Declaration) := d.scheme.leaf

private def Scheme.empty (sc : Scheme) : Answers :=
  ⟨Array.replicate sc.indices none,Array.replicate sc.types none,[],Array.replicate sc.indices []⟩

-- A rigid domain can require a local label only when no producer
-- can supply its head. Cache the conservative set once per scope.
private def heads (fixed : Std.HashSet Nat) (templates : List Template) :
    Option (Std.HashSet Nat) := do
  let mut keys := fixed
  for t in templates do
    match t.rigid.result with
    | .motive i _ => guard (t.rigid.motives ≤ i)
    | .family k _ => keys := keys.insert k
    | .tvar i => guard (t.rigid.types ≤ i)
    | _ => continue
  return keys

structure Sources where
  -- Erased observations use the lexical supply. A rigid collection
  -- can consume only the multiplicities left by its siblings.
  supply : List Ty
  capacity : List Label
  localTypes : List Ty
  producers : Std.HashSet Nat
  private consumers : List (Nat × Scheme)
  private motives : List Template
  private possible : Option (Std.HashSet Nat)

def Sources.canReserve (src : Sources) := !src.motives.isEmpty && src.possible.isSome

def sources (capacity : List Label) (globals : List Declaration) : Sources := Id.run do
  let supply := capacity.map Label.ty
  let mut fixed := {}
  let mut consumers := []
  let mut motives := []
  for d in globals do
    if let some t := d.higher then motives := t :: motives
    let sc := d.scheme
    match sc.result with
    | .family key _ => fixed := fixed.insert key
    | .tvar slot =>
      if slot < sc.types then consumers := (slot,sc)::consumers
    | _ => continue
  let possible := if consumers.isEmpty then heads fixed motives else none
  return ⟨supply,capacity,supply.eraseDups,fixed,consumers,motives,possible⟩

-- Learn only erased slots. Operational indices still pass through
-- live-level selection and rigid-family support. In particular, a
-- speculative match cannot force a live variable to be a constant.
private def learn (sc : Scheme) (known found : Answers) : Answers := Id.run do
  let mut indices := known.indices
  for site in sc.sites do
    if let .atNat .zero i := site then
      indices := indices.setIfInBounds i (found.indices[i]?.join)
  return {known with indices,types := found.types}

-- Reserve a type occurrence when an atomic family has no alternative
-- source. Equal labels can stand for different addresses. Keep their
-- multiplicity here and leave the actual permutation to the tape.
private structure Partial where
  assignment : Answers
  remaining : List Ty

private def retain (s : Partial) (rows : List Partial) : Work (List Partial) := do
  for t in rows do
    spend
    if s.assignment.indices == t.assignment.indices &&
        s.assignment.types == t.assignment.types && s.remaining == t.remaining then return rows
  return s::rows

-- A pair can be supplied directly or introduced by sharing one
-- available input across both arms. Its arms do not reserve separate
-- occurrences. The checked operand rows require the same addresses.
private def offers (src : Sources) (sc : Scheme) (pat : Ty) (known : Partial)
    (acc : List Partial) (reserve : Bool) : Work (List Partial) := do
  let mut out := acc
  for label in src.localTypes do
    spend
    if reserve && !known.remaining.contains label then continue
    let some found := matchTy {} pat label known.assignment | continue
    let rest := if reserve then known.remaining.erase label else known.remaining
    out ← retain ⟨learn sc known.assignment found,rest⟩ out
    if !reserve && sc.resolved known.assignment then return out
  if let .both a b := pat then
    spend
    for left in ← offers src sc a known [] false do
      out ← offers src sc b left out false
  return out
termination_by structural pat

-- Quantified methods acquire new rigid parameters when opened.
-- Ordinary first-order premises still need their exposed matches.
def polymorphic : Ty → Bool
  | .allTy .. | .allMotive .. => true
  | .arr _ _ b | .pi _ b => polymorphic b
  | .both a b => polymorphic a || polymorphic b
  | _ => false

-- A rigid local input consumes an occurrence. A possible producer
-- keeps it available until the final assignment checks disjointness.
private def rigidFamily (src : Sources) (p : Nat) :=
  src.possible.any fun keys => !keys.contains p

-- Match the available ordinary domains. A deferred introduction can
-- contribute a substitution only through a separate direct match.
-- The caller still requires a complete assignment before replay.
private def completeDomains (src : Sources) (sc : Scheme) (seed : Answers) :
    Work (List Partial) := do
  let mut choices : List Partial := [⟨seed,src.supply⟩]
  for d in sc.domains do
    if choices.isEmpty then break
    let pat := d.pattern
    let reserve := match pat with
      | .family p _ => rigidFamily src p
      | _ => false
    let mut next := []
    for known in choices do
      if polymorphic pat then
        next ← retain known next
        if sc.resolved known.assignment then continue
      next ← offers src sc pat known next reserve
    choices := next.reverse
  return choices

-- Distinct ways to expose a parameter are not new specializations.
private def completeErased (src : Sources) (sc : Scheme) (seed : Answers) :
    Work (List Answers) := do
  let choices ← completeDomains src sc seed
  let mut unique := []
  for c in choices do unique ← retain ⟨c.assignment,[]⟩ unique
  return unique.reverse.map Partial.assignment

private def Template.exposed (t : Template) (row : Partial) : Bool :=
  let ds := if row.remaining.isEmpty then [] else t.patterns
  observable t.rigid.motives row.assignment.indices (t.rigid.result :: ds)

-- A producer can return a label already present in the local
-- inventory. This keeps the label bound valid, but does not force
-- the use of a physical copy. Keep the two facts separate.
private structure Producers where
  any : Std.HashSet Nat
  fresh : Std.HashSet Nat

private def Producers.insert (out : Producers) (key : Nat) (newLabel := true) : Producers :=
  ⟨out.any.insert key,if newLabel then out.fresh.insert key else out.fresh⟩

private def Producers.result (out : Producers) (src : Sources) (sc : Scheme)
    (v : Answers) (slot : Nat) : Option Producers := do
  unless slot < sc.types && sc.assigned v (some slot) do return out
  -- Passing through a linear premise of the very same result type
  -- still requires that occurrence from some other source.
  if sc.domains.any (fun d => d.pattern == .tvar slot) then return out
  match v.types[slot]?.join with
  | none => none
  | some a@(.family key _) => return out.insert key (!src.localTypes.contains a)
  | _ => return out

private def produced (src : Sources) : Work (Option Producers) := do
  let mut out : Producers := ⟨src.producers,src.producers⟩
  -- A declaration alone cannot disable rigid support. The same
  -- ordinary inputs must expose its formal positions.
  for t in src.motives do
    spend
    for row in ← completeDomains src t.rigid t.rigid.empty do
      unless t.exposed row do continue
      let v := row.assignment
      match t.rigid.result with
      | .motive i _ => if i < t.rigid.motives && t.rigid.resolved v then return none
      | .family key _ => out := out.insert key
      | .tvar i =>
        let some next := out.result src t.rigid v i | return none
        out := next
      | _ => continue
  for (slot,sc) in src.consumers do
    spend
    for v in ← completeErased src sc sc.empty do
      let some next := out.result src sc v slot | return none
      out := next
  return some out

def family (key : Nat) : Ty → Bool
  | .family k _ => k == key
  | _ => false

-- If mandatory siblings account for every local occurrence of a
-- family, no disjoint producer can take another occurrence. The
-- addresses themselves, and their order, are wholly unconstrained.
theorem exhausted {supply xs ys : List Ty} {js ks key need}
    (left : Permutation.Matches supply xs js) (right : Permutation.Matches supply ys ks)
    (disjoint : (js ++ ks).Nodup) (mandatory : need ≤ xs.countP (family key))
    (full : supply.countP (family key) ≤ need) : ys.countP (family key) = 0 := by
  obtain ⟨rest,perm⟩ := PlanTree.Capacity.completion (left.append right) disjoint
  have eq := perm.countP_eq (p:=family key)
  rw [List.countP_append,List.countP_append] at eq
  omega

private def producersFor (src : Sources) (sc : Scheme) : Work (Option (Std.HashSet Nat)) := do
  let some base ← produced src | return none
  let keys := sc.premises.map (·.key)
  unless keys.any (fun k => base.fresh.contains k && !src.producers.contains k) do
    return some base.fresh
  let mut full : Std.HashSet Nat := {}
  for k in keys.eraseDups do
    if base.any.contains k then continue
    spend (src.supply.length + keys.length)
    if src.supply.countP (family k) ≤ keys.count k then full := full.insert k
  if full.isEmpty then return some base.fresh
  let supply := src.supply.filter fun | .family k _ => !full.contains k | _ => true
  let some limited ← produced {src with supply,localTypes := supply.eraseDups} | return some base.fresh
  return some (base.fresh.filter limited.fresh.contains)

private structure Factor where
  slots : List Nat
  rows : Rigid.Table

private abbrev Tables := Array (List Factor)

-- Share a factor among the slots it mentions. A candidate only looks
-- at factors for its own slot. Earlier assignments filter their rows.
-- Repeated labels and exact resource ownership are checked later.
private def compileTables (src : Sources) (sc : Scheme) (s : Answers) : Work Tables := do
  unless sc.sites.any (fun site => site.live.any fun (i,_) => s.indices[i]?.join.isNone) do
    return #[]
  let mut out := Array.replicate sc.indices []
  for e in s.equations do
    let slots := e.slots.filter fun i => s.indices[i]?.join.isNone
    let factor : Factor := ⟨slots,[[.equation e]]⟩
    for i in slots do
      out := out.modify i (factor :: ·)
  if sc.premises.isEmpty then return out
  let some producers ← producersFor src sc | return out
  for p in sc.premises do
    if producers.contains p.key then continue
    let slots := p.slots.filter fun i => s.indices[i]?.join.isNone
    if slots.isEmpty then continue
    spend src.localTypes.length
    let factor : Factor := ⟨slots,p.table src.localTypes⟩
    for i in slots do
      out := out.modify i (factor :: ·)
  return out

-- The search order need not be the declaration order. Start with
-- narrow factors and follow edges into nearby unknowns before making
-- an independent choice. The final telescope still uses source order.
private def schedule (tables : Tables) (s : Answers) (sites : List Site) :
    Work (List (Nat × Kernel.Grade)) := do
  let slots := sites.filterMap Site.live
  if tables.all List.isEmpty then return slots
  let mut todo := slots
  let mut linked : Std.HashSet Nat := {}
  let mut order := []
  for _ in slots do
    spend todo.length
    let score (i : Nat) : Nat × Nat :=
      if s.indices[i]?.join.isSome then (0,0)
      else match tables[i]?.getD [] with
        | [] => (3,0)
        | f::fs =>
          let size := fs.foldl (fun n t => min n t.rows.length) f.rows.length
          (if linked.contains i then 1 else 2,size)
    let i::is := todo | failure
    let best := is.foldl (fun j k =>
      let a := score k.1
      let b := score j.1
      if a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 then k else j) i
    for f in tables[best.1]?.getD [] do
      for j in f.slots do linked := linked.insert j
    todo := todo.erase best
    order := best :: order
  return order.reverse

private def restrict (tables : Tables) (known : Rigid.Known) (i : Nat) :
    Work (Option (List Ix)) := do
  let constraints := (tables[i]?.getD []).map Factor.rows
  for t in constraints do spend (Rigid.work t)
  return Rigid.domain known i constraints

-- Every coupled factor appears in each incident slot. Visit it once
-- for elimination and retain the per-slot domains for other choices.
private def coupled (f : Factor) :=
  f.slots.length > 1 && f.rows.any fun r =>
    r.any fun | .equation _ => true | _ => false

private def joint (known : Rigid.Known) (tables : List Rigid.Table) :
    Work (Option Rigid.Known) := do
  spend (Rigid.Linear.work tables)
  let st ← get
  let some (out,left) := Rigid.Linear.infer known tables st.remaining | do
    set {st with completion := .blocked}
    failure
  set {st with remaining := left}
  return out

-- A joint consequence can make a nonlinear equation unary. A unary
-- observation can turn a product into an affine form. Repeat only when
-- at least one more slot has been determined. A contradiction removes
-- this specialization, while an underdetermined slot stays available.
private def propagate (tables : Tables) (s : Answers) : Work (Option Answers) := do
  let mut pending := []
  let mut systems := []
  for fs in tables, i in [:tables.size] do
    let incident := fs.filter coupled
    if !incident.isEmpty then pending := i :: pending
    for f in incident do
      if f.slots.head? == some i then systems := f.rows :: systems
  let mut known := s.indices
  for _ in pending do
    if pending.length > 1 then
      let some updated ← joint known systems | return none
      known := updated
    let mut next := []
    for i in pending do
      if known[i]?.join.isSome then continue
      match Rigid.forced (← restrict tables known i) with
      | some x => known := known.setIfInBounds i (some x)
      | none => next := i::next
    if next.length = pending.length || next.isEmpty then break
    pending := next.reverse
  return some {s with indices := known}

-- A fixed observation and a support intersection use the same
-- eligibility test. A live expression must already be determined by
-- the result. Never generate arithmetic syntax for an open slot.
private def candidates (vars : Rigid.Variables) (known : Rigid.Known)
    (tables : Tables) (slot : Nat) (q : Kernel.Grade) : Work (List (Ix × List Nat)) := do
  let available := Rigid.eligible q vars
  let simple := fun d => (Rigid.choices available d).map fun (x,l) => (x,l.toList)
  match known[slot]?.join with
  | some (.lit n) => return [(.lit n,[])]
  | some x@(.var _) => return simple (some [x])
  | none => return simple (← restrict tables known slot)
  | some x => do
    match (← get).computed with
    | .scan =>
      modify fun st => {st with computed := .needed}
      return []
    | .needed | .short => return []
    | .active =>
      -- Bound variable lookups, duplicate detection and reservation
      -- before processing this tree. Reusable leaves require no level.
      spend ((vars.length+1)*x.dimensions.1)
      let resolve := fun i => (available.find? (·.1 == i)).map Prod.snd
      let some paid := indexLevels resolve x [] | return []
      if paid.length > vars.length then return []
      spend ((vars.length+1)*paid.length)
      if !paid.Nodup then return []
      return [(x,paid)]

structure Head where
  id : Nat
  steps : List Step

-- Global applications exchange the ordinary operands only. An earlier
-- operand can have many more eliminations above it than a later one.
def heightFrom (ts : List Step) (height : Nat) (heights : List Nat) : Nat := Id.run do
  let mut peak := height
  let mut hs := heights
  for step in ts do
    if let .input _ := step then
      peak := max peak (hs.headD 0)
      hs := hs.tail
    peak := peak+1
  return peak

def Head.height (h : Head) := heightFrom h.steps 1

-- Exchange is restricted by all marker occurrences on a slot.
-- Keep one representative, leaving its lexical order and the
-- physical addresses of repeated inputs as separate coordinates.
structure Orbit where
  id : Nat
  premises : List Tower.Field
  selection : List Nat
  indices : List Nat
  payload : Ty
  change : Option Rename.Change

def Orbit.refs (o : Orbit) := Tower.refs o.premises

def Orbit.target (o : Orbit) (sel : List Nat) : Ty :=
  match o.change with
  | some c => if sel = c.other then c.target else o.payload
  | none => o.payload

-- The branch key always uses the first observation. The body may
-- need the second one to keep distinct names separate.
def Orbit.body (o : Orbit) (xs : List Nat) :=
  match o.change with
  | some c => Rename.body o.selection c.other xs o.payload c.target
  | none => abstractMotive (Tower.arguments o.selection xs) o.payload

def Orbit.ports (o : Orbit) (xs : List Nat) :=
  (Tower.mapped o.premises (xs.map Ix.var) o.target).map Port.linear

def Orbit.signature (o : Orbit) (goal : Ty) :=
  Ty.allMotive o.selection.length (Tower.body o.premises o.indices.length goal)

def Orbit.profile (o : Orbit) :=
  Markers.profile (Markers.project o.refs o.indices)

abbrev Orbit.Stable (o : Orbit) :=
  ∀ sel ∈ Tower.samples o.premises, Tower.Stable o.indices o.profile o.selection o.payload sel

def Orbit.placement (o : Orbit) : Placement :=
  o.change.elim (.pinned (.fixed [])) (·.placement)

def Orbit.Ranked (o : Orbit) : Prop := Placement.Valid o.profile o.indices o.placement

instance (o : Orbit) : Decidable o.Ranked := by unfold Orbit.Ranked; infer_instance

def Orbit.Verified (o : Orbit) : Prop :=
  match o.change with
  | none => o.Stable
  | some c => c.Valid o.premises o.selection o.indices o.profile o.payload

instance (o : Orbit) : Decidable o.Verified := by
  unfold Orbit.Verified
  cases o.change <;> infer_instance

structure Heads where
  levels : List Nat
  inputs : List Port
  terms : List Head
  orders : Orders
  symbolic : Option Orbit

-- The same declaration can be specialized at different live indices.
-- Group only heads that consume the same levels in the same order.
private def group (levels : List Nat) (ds : List Port) (e : Head) : List Heads → Work (List Heads)
  | [] => pure [⟨levels,ds,[e],{},none⟩]
  | h::hs => do
    -- One group uses the declaration address as its inverse key.
    -- Keep further specializations of that declaration in other groups.
    let order := if h.symbolic.isSome || levels != h.levels || h.terms.head?.any (·.id ≥ e.id) then none
      else if ds = h.inputs then some [] else Exchange.align h.inputs ds
    match order with
    | some ns =>
      let orders := if ns.isEmpty then h.orders else h.orders.insert e.id ns
      return ⟨h.levels,h.inputs,e::h.terms,orders,none⟩ :: hs
    | none =>
      spend
      return h :: (← group levels ds e hs)

-- Walk the original telescope once for each surviving substitution.
-- An ordinary domain may itself become nat during specialization.
private def replay (a : Ty) (sites : List Site) (s : Answers)
    (bodies : Array (Option Ty) := #[]) : Work (Ty × List Step) := do
  spend (dimensions a).1
  let mut t := a
  let mut steps := []
  for site in sites do
    match site,t with
    | .input,.arr .one u b =>
      steps := .input (.linear u) :: steps
      t := b
    | .input,.arr .many u b =>
      steps := .input (.shared u) :: steps
      t := b
    | .input,.pi .one b =>
      let some rest := IndexEvents.strengthen? b | failure
      steps := .input (.linear (.base .nat)) :: steps
      t := rest
    | .input,.pi .many b =>
      let some rest := IndexEvents.strengthen? b | failure
      steps := .input (.shared (.base .nat)) :: steps
      t := rest
    | .atNat q i,.pi r b =>
      guard (q = r)
      let some x := s.indices[i]?.join | failure
      if q = .zero then spend x.dimensions.1
      let some next := IndexEvents.specializeNat b x | failure
      spend (dimensions next).1
      steps := .atNat q b x (s.charged[i]?.getD []) :: steps
      t := normal next
    | .motiveArg i,.allMotive k b =>
      let some p := bodies[i]?.join | failure
      let some next := IndexEvents.specializeMotive k b p | failure
      spend (dimensions next).1
      steps := .motiveArg k b p :: steps
      t := normal next
    | .typeArg i,.allTy b =>
      let some x := s.types[i]?.join | failure
      spend (dimensions x).1
      let some next := IndexEvents.specializeTy b x | failure
      spend (dimensions next).1
      steps := .typeArg b x :: steps
      t := normal next
    | _,_ => failure
  return (t,steps.reverse)

-- Depth-first search keeps one partial assignment per depth. Only
-- paid linear reads remove levels from the remaining domains.
private def search (a goal : Ty) (id : Nat) (sites : List Site) (tables : Tables)
    (allow : List Nat → List Ty → Bool) :
    List (Nat × Kernel.Grade) → Answers → Rigid.Variables → List Heads → Work (List Heads)
  | [],s,_,found => do
    let (t,steps) ← replay a sites s
    -- Deferred arithmetic equalities must agree after specialization.
    let pins := Telescope.levels steps
    let ds := Telescope.inputs steps
    if t != goal || !allow pins (Port.demand ds) then return found
    group pins ds ⟨id,steps⟩ found
  | (slot,q)::rest,s,vars,found => do
    let mut found := found
    for (x,levels) in ← candidates vars s.indices tables slot q do
      spend
      let next := {s with
        indices := s.indices.setIfInBounds slot (some x)
        charged := s.charged.setIfInBounds slot levels}
      let available := if levels.isEmpty then vars else Rigid.reserve vars levels
      found ← search a goal id sites tables allow rest next available found
    return found

-- A direct value or saturated leaf can discharge a handler. This
-- is only an availability query. Selection still replays the full
-- telescope and checks the actual declaration and usage.
private def available (globals : List Declaration)
    (exposed : List Nat → List Ty → Bool) (a : Ty) : Work Bool := do
  if exposed [] [a] then return true
  for d in globals do
    spend
    if !d.ordinary then continue
    if d.type == a then return true
    if !d.leaf then continue
    let sc := d.scheme
    if sc.sites.any (·.live.isSome) then continue
    let some args := matchTy {} sc.result a sc.empty | continue
    if sc.resolved args then return true
  if let .both l r := a then
    unless ← available globals exposed l do return false
    return ← available globals exposed r
  return false
termination_by structural a

-- Rigid samples are alternatives *per label*. Crossing observations
-- from two labels would lose the relation between their fields.
private structure Observed where
  domains : Array (List Ty)
  constraints : Joint.Matrix := []

private def observe (src : Sources) (t : Template) (row : Partial)
    (goal : Ty) : Work (Option Observed) := do
  let known := row.assignment.indices
  let n := t.rigid.motives
  let labels := row.remaining.eraseDups
  let mut constraints := []
  let mut optional := []
  if t.result.isNone then
    let some target := samples n known t.rigid.result goal | return none
    unless target.isEmpty do constraints := [target] :: constraints
  for pat in t.patterns do
    if let .family key _ := pat then
      if rigidFamily src key then
        spend labels.length
        let mut rows := []
        for label in labels do
          let some members := samples n known pat label | continue
          spend members.length
          rows := members :: rows
        if rows.isEmpty then return none
        -- An occurrence at a non-pattern index can be checked after
        -- specialization but cannot independently identify a body.
        unless rows.any List.isEmpty do constraints := rows.reverse :: constraints
        continue
    optional := pat :: optional
  -- An observation already supplied by every row of a mandatory
  -- table need not be rediscovered at the same positions elsewhere.
  -- Joint.sameObservation proves that its target would coincide.
  let mut pools := Array.replicate n []
  let mut fixed := Array.replicate n ([] : List (List Nat))
  for table in constraints.reverse do
    for members in table do
      for x in members do
        spend (dimensions x.target).1
        pools := pools.modify x.slot (abstractMotive x.indices x.target :: ·)
    for x in table.headD [] do
      if (fixed[x.slot]?.getD []).contains x.indices then continue
      if table.tail.isEmpty || Joint.covers x table then
        fixed := fixed.modify x.slot (x.indices :: ·)
  let missing := fun x : Joint.Sample => !(fixed[x.slot]?.getD []).contains x.indices
  for pat in optional.reverse do
    unless ((samples n known pat pat).getD []).any missing do continue
    for a in labels do
      spend
      let some members := samples n known pat a | continue
      for x in members do
        unless missing x do continue
        spend (dimensions x.target).1
        pools := pools.modify x.slot (abstractMotive x.indices x.target :: ·)
  if pools.any List.isEmpty then return none
  return some ⟨pools.map (fun ds => ds.reverse.eraseDups),constraints⟩

private abbrev Key := Array (Option Ix) × Array (Option Ty) × Array (Option Ty)
private abbrev Built := List Key × List Heads

-- Retain only supported rows as slots are assigned. Every path
-- ends by specializing the source declaration in its actual order,
-- irrespective of the order in which the bodies were discovered.
private def assignFamilies (globals : List Declaration) (t : Template) (goal : Ty) (d : Declaration)
    (exposed : List Nat → List Ty → Bool) (s : Answers) :
    List (List Ty × Nat) → Joint.Matrix → Array (Option Ty) → Built → Work Built
  | [],constraints,bodies,state => do
    guard constraints.isEmpty
    let key := (s.indices,s.types,bodies)
    spend state.1.length
    if state.1.contains key then return state
    let some (target,steps) ← OptionT.lift (replay d.type t.rigid.sites s bodies).run | return state
    if target != goal then return state
    let ds := Telescope.inputs steps
    let linear := Port.demand ds
    unless exposed [] linear do
      unless ← linear.allM (available globals exposed) do return state
    return (key::state.1,← group [] ds ⟨d.id,steps⟩ state.2)
  | (choices,i)::todo,constraints,bodies,state => do
    let mut out := state
    for p in choices do
      spend (1 + Joint.work i p constraints)
      let some left := Joint.restrict i p constraints | continue
      out ← assignFamilies globals t goal d exposed s todo left (bodies.setIfInBounds i (some p)) out
    return out

-- Read slots from the actual motive occurrence. Declaration-order
-- position zero is the outermost of the erased index binders.
private def slot (k : Nat) : Ix → Option Nat
  | .var i => if i < k then some (k-1-i) else none
  | _ => none

private def fields (k : Nat) : Ty → Option (List Tower.Field)
  | .arr .one (.family key (.nat i .nil)) b => do
    return .marker key (← slot k i) :: (← fields k b)
  | .arr .one (.motive 0 args) b => do
    return .sample (← args.mapM (slot k)) :: (← fields k b)
  | _ => some []

-- Select an injective observation for readback. All the original
-- tuples remain in the declaration used for specialization.
private def premises (k : Nat) : Nat → Ty → Option (List Tower.Field × List Nat)
  | 0,t => do
    let ds ← fields k t
    let selection ← (Tower.samples ds).find? fun order => order.Nodup
    return (ds,selection)
  | n+1,.pi .zero b => premises k n b
  | _,_ => none

-- Choose a representative in first-observation order. Candidate indices
-- follow the local inventory at that observation, even if another family
-- lists the same indices in a different order. Remove the entire index
-- from further consideration, leaving physical copies for the tape.
private def seed (k : Nat) (refs view offered : List (Nat × Nat)) : Option (List Nat) := do
  guard (k ≤ view.length ∧ view.length = offered.length)
  guard (Markers.regular k view refs)
  let ids := (offered.map Prod.snd).eraseDups
  guard (ids.length = k)
  let classes := ids.map fun i => (i,Markers.profile offered i)
  let mut options := offered.map fun r => (r,classes.lookup r.2)
  let mut assigned := []
  for (key,j) in refs do
    if (assigned.lookup j).isSome then continue
    let profile := Markers.profile view j
    let some ((_,i),_) := options.find? fun ((p,_),seen) => key == p && some profile == seen
      | failure
    assigned := (j,i)::assigned
    options := options.filter (·.1.2 != i)
  guard options.isEmpty
  let xs ← (List.range k).mapM fun j => assigned.lookup j
  guard (Exchange.align offered (Markers.project view xs)).isSome
  return xs

-- The validity check builds one blocked-start mask per earlier
-- candidate against each later row. Count the visits, shifts, low
-- bits and storage. Every pair of earlier candidates then needs at
-- most one slot test and one intersection of blocked-start masks.
private def matchingWork (slots : Nat) (rows : PinRows.Rows) : Nat := Id.run do
  let slotWords := (slots + 255) / 256
  let mut prior := 0
  let mut choices := 0
  let mut pairs := 0
  let mut work := 0
  for row in rows do
    let n := row.length
    let words := (n + 255) / 256
    let masks := choices * (n * (slotWords + 2 * words) + words + 1)
    let widths := prior * (1 + n * slotWords)
    work := work + masks + widths + pairs * (slotWords + words)
    pairs := pairs + choices * n
    choices := choices + n
    prior := prior + 1
  return work

-- Two rigid samples must consume the two remaining observations.
-- Keep both type orientations, rejecting an orientation only when
-- its forced positions cannot be reached within the marker classes.
private def paired (src : Sources) (o : Orbit) (others : List Ty) : Work (Option (List Orbit)) := do
  let [p,q] := others | return none
  let .family first _ := p | return none
  let .family second _ := q | return none
  unless rigidFamily src first && rigidFamily src second && p != q do return none
  let [a,b] := Tower.samples o.premises | return none
  unless o.selection == a && a != b && decide (Action.Valid a b o.indices) do return none
  let source := Action.edges a b
  let width := (Connection.vertices source).length
  let left := dimensions p
  let right := dimensions q
  let cost := left.1 + right.1
  spend (o.indices.length * cost)
  let events := Action.observations p q
  let active := Action.changed o.indices events
  if active.length > width then return none
  -- Charge one scan of the changed positions. A connected walk
  -- can try up to one root per position. Disjoint components build
  -- and match their two covers, including all isolated positions.
  spend (width * (cost + width))
  let facts := Action.demands events active
  let linked := Paths.connected source width
  if linked && width ≤ facts.length + 1 then
    spend ((width - 1) * width * (cost + width))
  -- Reverse the same evidence, retaining each edge's priority.
  let assign := fun (p q : Ty) (needs : Action.Edges) => do
    let tree := Rename.walk linked source needs
    if tree.isNone && needs.length < source.length then
      -- A rename under nested binders can lift its substitution
      -- once per enclosing binder at each leaf. Include both types.
      let scan := needs.length ^ 3 + left.1 * left.2 + right.1 * right.2
      if (← get).remaining < scan then return none
      spend scan
    let groups := Forced.groups tree source needs
    if tree.isNone && needs.length ≤ source.length then
      let n := o.indices.length
      let roles := n * (n + o.refs.length)
      -- A start visits precisely the root and its recorded hops.
      -- Charge each possible start for those positions, the residual
      -- role classes and the two payloads.
      let probes := groups.foldl (fun bill t =>
        bill + width * (roles + width * (t.hops.length + 1) + cost)) roles
      if (← get).remaining < probes then return none
      spend probes
    let some chosen := Rename.planned o.profile o.indices a b needs p q tree groups | return none
    if chosen.empty then return some []
    if let .pinned (.fixed rows) := chosen then
      let work := matchingWork o.indices.length rows
      if (← get).remaining < work then return none
      spend work
    return some [{o with payload := p,change := some ⟨b,q,needs,chosen,chosen,fun _ _ _ => Iff.rfl⟩}]
  let some left ← assign p q facts | return none
  let some right ← assign q p (facts.map Prod.swap) | return none
  return some (left ++ right)

-- Apply the same reservation rule as ordinary matching. An open
-- producer means a label remains available as an observation, including
-- for the payload. The actual application still pays every occurrence.
private def recognize (src : Sources) (goal : Ty) (d : Declaration) (k : Nat) :
    Work (Option (List Orbit)) := do
  let .allMotive arity b := d.type | return none
  unless d.ordinary && 1 < k do return none
  let some (fields,selection) := premises k k b | return none
  let copies := fields.countP fun f => f.reference.isNone
  unless arity == selection.length && b == Tower.body fields k goal do return none
  let refs := Tower.refs fields
  let keys := (refs.map Prod.fst).eraseDups
  let rigid := rigidFamily src
  let view := Markers.observations rigid refs
  let (stock,_) := Markers.split keys (src.capacity.map Label.ty)
  let (labels,_) := Markers.split keys src.supply
  let offered := PlanTree.Capacity.slots (Markers.charge rigid) stock labels
  let (_,others) := Markers.split (keys.filter rigid) src.supply
  if let some xs := seed k refs view offered then
    let choices := others.eraseDups.map fun p => (⟨d.id,fields,selection,xs,p,none⟩ : Orbit)
    if choices.all (fun o => decide o.Stable) then return some choices
    let o::_ := choices | return none
    unless keys.all rigid do return none
    return ← paired src o others
  -- Debiting one rigid label for every occurrence would assume that
  -- the payloads agree before they have been observed. Different
  -- tuples can instead leave several distinct labels in the stock.
  unless others.isEmpty && keys.all rigid && stock.length == refs.length + copies do return none
  unless (Tower.samples fields).all (· == selection) do return none
  let slots := List.range k
  unless slots.all (refs.map Prod.snd).contains do return none
  let expected := slots.map (Markers.profile refs)
  let mut out := []
  for p in stock.eraseDups do
    spend stock.length
    unless copies ≤ stock.count p do continue
    spend (stock.length * stock.length)
    let remaining := PlanTree.Capacity.remainder stock (List.replicate copies p)
    unless (Exchange.align expected (Markers.classes remaining)).isSome do continue
    let some xs := seed k refs refs remaining | return none
    out := ⟨d.id,fields,selection,xs,Markers.render p,none⟩ :: out
  return some out.reverse

-- A support pass visits each start and tests each cross-row pair
-- at most twice. The original rows are nonempty at this point.
private def supportWork (slots : Nat) (rows : PinRows.Rows) : Nat := Id.run do
  let mut choices := 0
  let mut pairs := 0
  for row in rows do
    let n := row.length
    pairs := pairs + choices * n
    choices := choices + n
  return choices + 2 * pairs * (1 + (slots + 255) / 256)

-- Check the old lexical names only if something changed. Row heads
-- supply the name lists, and every trial pins at most 'slots' names.
private def nameWork (slots : Nat) (rows : PinRows.Rows) : Nat := Id.run do
  let mut names := 0
  let mut work := 0
  for row in rows do
    let n := (row.headD (PinRows.entry [])).pins.length
    work := work + n + row.length * (n + slots)
    names := names + n
  return work + names * names

-- At depth d each Cartesian prefix visits at most the next row.
-- Reserve visits, storage and up to d slot-mask tests per candidate.
-- Also allow for comparing entries within each row and pinning each
-- trial. Named supplies the common pin count. Refuse before building
-- any subtree, keeping even the intermediate products within credit.
private def fanoutWork (slots refs limit : Nat) (rows : PinRows.Rows) : Option Nat := do
  let words := (slots + 255) / 256
  let mut left := min limit (2^256)
  let mut prefixes := 1
  let mut depth := 0
  for row in rows do
    let n := row.length
    guard (0 < n && n ≤ left / prefixes)
    prefixes := prefixes * n
    let m := (row.headD (PinRows.entry [])).pins.length
    let tests := n * (n-1) / 2 * (1+m) + n * m * (slots + refs)
    let work := prefixes * (3 + depth * words) + tests
    guard (work ≤ left)
    left := left - work
    depth := depth + 1
  return min limit (2^256) - left

private def prepareFanout (slots refs : Nat) (rows : PinRows.Rows) :
    Work (Option (Fanout.Table PinRows.separate rows)) := do
  let some bill := fanoutWork slots refs (← get).remaining rows | return none
  spend bill
  return some (Fanout.prepare PinRows.separate rows)

-- A short reservation cannot start a partial table. Even finding no
-- complete choice costs the full reservation once preparation starts.
#guard Id.run do
  let rows := (List.range 3).map fun i => [PinRows.entry [(0,i)],PinRows.entry [(1,i)]]
  let some bill := fanoutWork 3 3 16384 rows | return false
  let attempt := fun fuel => run (prepareFanout 3 3 rows) ⟨fuel,fun _ => false,false,.scan,.idle⟩
  let (miss,short) := attempt (bill-1)
  let (hit,paid) := attempt bill
  return miss.isSome && miss.join.isNone && short.remaining == bill-1 &&
    (hit.join.map (·.count)) == some 0 && paid.remaining == 0 &&
    (fanoutWork 3 3 16384 (List.replicate 100 rows.flatten)).isNone

-- Leave every previously ranked schedule alone, including rows with
-- unreachable starts. A fixed radix on the supported rows still wins
-- before we consider storing any prefix counts.
private def rankedOrbit (o : Orbit) : Work (Option Orbit) := do
  if o.Ranked then return some o
  let some c := o.change | return none
  match h : c.placement with
  | .paths .. | .pinned (.counted ..) => return none
  | .pinned (.fixed rows) =>
    if rows.length < 2 || rows.all (·.length ≤ 1) then return none
    let slots := o.indices.length
    let work := supportWork slots rows
    if (← get).remaining < work then return none
    spend work
    let kept := Uniform.supported PinRows.separate rows
    if kept.any List.isEmpty then return none
    let changed := kept.map List.length != rows.map List.length
    let check := nameWork slots rows + if changed then matchingWork slots kept else 0
    if (← get).remaining < check then return none
    spend check
    if names : PinRows.Named rows then
      let useSchedule := fun (s : Layouts.Schedule) (eq : s.source = kept)
          (valid : Layouts.Valid o.profile o.indices s) =>
        let reduced : Rename.Change := {c with
          placement := .pinned s
          same := by
            intro profile xs ys
            apply Iff.trans _ (c.same profile xs ys)
            have yes : PinRows.Ready o.profile o.indices kept s.Ranked := eq ▸ valid
            rw [h]
            simp only [Placement.Allowed]
            rw [eq,PinRows.supported_iff names yes]
            rfl }
        some {o with change := some reduced}
      if changed then
        if valid : PinRows.Valid o.profile o.indices kept then
          return useSchedule (.fixed kept) rfl valid
      let some table ← prepareFanout slots o.refs.length kept | return none
      let schedule := Layouts.Schedule.counted kept table
      if valid : Layouts.Valid o.profile o.indices schedule then
        return useSchedule schedule rfl valid
    return none

-- Check and charge one representative for each candidate payload.
-- The other orders permute the same marker domains and rename the
-- same payload. Keep every distinct source specialization.
private def symbolic (src : Sources) (goal : Ty) (d : Declaration) (t : Template)
    (exposed : List Nat → List Ty → Bool) : Work (Option (List Heads)) := do
  let some os ← recognize src goal d t.rigid.indices | return none
  let mut out := []
  for o in os do
    let k := o.indices.length
    unless t.rigid.motives == 1 && t.rigid.indices == k && t.rigid.sites.length == k+o.premises.length+1 do
      return none
    let some o ← rankedOrbit o | return none
    let first := Placement.seed o.profile o.indices o.placement
    let ds := o.ports first
    unless exposed [] (Port.demand ds) do return none
    spend (src.supply.length + (dimensions o.payload).1)
    let s := {t.rigid.empty with indices := (first.reverse.map (fun i => some (Ix.var i))).toArray}
    let body := o.body first
    let some (actual,steps) ← OptionT.lift
        (replay d.type t.rigid.sites s #[some body]).run | return none
    unless actual == goal && Telescope.inputs steps == ds && (Telescope.levels steps).isEmpty do
      return none
    out := ⟨[],ds,[⟨d.id,steps⟩],{},some o⟩ :: out
  return some out.reverse

private def higher (src : Sources) (globals : List Declaration) (t : Template)
    (goal : Ty) (d : Declaration) (exposed : List Nat → List Ty → Bool)
    (found : List Heads) : Work (List Heads) := do
  if let some hs ← symbolic src goal d t exposed then return hs ++ found
  if let some fixed := t.result then
    unless (matchTy {} fixed goal t.rigid.empty).isSome do return found
  let mut out := ([],found)
  for row in ← completeDomains src t.rigid t.rigid.empty do
    let prior := row.assignment
    let some s := t.result.elim (some prior) (fun a => matchTy {} a goal prior) | continue
    unless t.rigid.resolved s do continue
    if t.result.isSome && row.remaining.isEmpty then continue
    let some seen ← observe src t row goal | continue
    let order := seen.domains.toList.zipIdx.mergeSort (fun a b => a.1.length ≤ b.1.length)
    out ← assignFamilies globals t goal d exposed s order seen.constraints
      (Array.replicate t.rigid.motives none) out
  return out.2

def select (src : Sources) (globals : List Declaration) (goal : Ty) (vars : Rigid.Variables)
    (exposed : List Nat → List Ty → Bool) (leaves := false) : Work (List Heads) := do
  let state ← get
  if !leaves && !state.observed && state.watch src.localTypes then
    set {state with observed := true}
  let mut found := []
  for declaration in globals do
    spend
    if !leaves then
      if let some t := declaration.higher then
        found ← higher src globals t goal declaration exposed found
    -- A projected declaration omits one argument from the motive's
    -- kind. It cannot be used directly as a first-class constant.
    if !declaration.ordinary then continue
    -- A function value itself is a leaf when the requested type
    -- includes its entire telescope, including on a repeated goal.
    if leaves && declaration.type == goal then
      found ← group [] [] ⟨declaration.id,[]⟩ found
      continue
    let schema := declaration.scheme
    if leaves && !schema.leaf then continue
    let some args := matchTy {} schema.result goal schema.empty | continue
    let flexible := match schema.result with | .tvar i => i < schema.types | _ => false
    let direct := flexible || !schema.resolved args
    let variants ← if direct then completeErased src schema args else pure [args]
    let variants := variants.filter schema.resolved
    if variants.isEmpty then
      if leaves || flexible then continue
      failure
    for variant in variants do
      let tables ← compileTables src schema variant
      let some resolved ← propagate tables variant | continue
      let order ← schedule tables resolved schema.sites
      let accept := if direct then exposed else fun _ _ => true
      found ← search declaration.type goal declaration.id schema.sites tables accept
        order resolved vars found
  return found

-- A shape-changing choice has one bounded ordinal. Never multiply
-- unchecked cardinalities. Independent sites outside such choices
-- continue to use separate words, with no limit on their joint product.
def boundedProduct : List Nat → Nat → Option Nat
  | [], m => some m
  | n::ns, m => do
    guard (0 < n ∧ n ≤ 2^256 ∧ m*n ≤ 2^256)
    boundedProduct ns (m*n)

def abstractInput (a : Label) (xs : List Label) : Option Binding := do
  let k+1 := xs.count a | failure
  let rest := xs.filter (· != a)
  let order ← Exchange.align (List.replicate (k+1) a ++ rest) xs
  return ⟨a,k,rest,order⟩

private theorem collect (a : Label) (xs : List Label) :
    (List.replicate (xs.count a) a ++ xs.filter (· != a)).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x = a
    · subst x
      simpa [List.count_cons,List.replicate_succ] using List.Perm.cons a ih
    · simpa [List.count_cons,eq] using List.perm_middle.trans (List.Perm.cons x ih)

theorem abstract_iff (a : Label) (xs : List Label) :
    (abstractInput a xs).isSome ↔ a ∈ xs := by
  rw [← List.count_pos_iff]
  cases c : xs.count a with
  | zero => simp [abstractInput,c]; rfl
  | succ k =>
    have ok := Exchange.align_iff.mpr (collect a xs)
    rw [c] at ok
    obtain ⟨order,found⟩ := Option.isSome_iff_exists.mp ok
    simp [abstractInput,c,found]

#print axioms exhausted
#print axioms anchored_iff
#print axioms abstract_iff
#print axioms lowerIndex_iff
#print axioms lowerType_iff
end No.Pattern

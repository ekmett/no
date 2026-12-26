import ModuleClassContext
import TypedPlan

namespace No.ModuleClassPlan
set_option autoImplicit false
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads (Legal Origin)
open ModuleClassContext (Request Phase Valid request advance permitted)
open TypedPlan (Route)
open PlanTree (Scope)
open Index (Ty Proof normal)
open UseCount (Pair)

-- Both the original plan and refinements retain Legal. Only the
-- separately selected contextual pass tracks argument positions.
def Permitted (a : Assembly) (c : Certificate a.probe) (contextual : Bool)
    (n : Nat) (on : Bool) (e : Proof) : Prop :=
  if contextual then Valid a c (.ready none) n on e else Legal a c n on e

private def Tracks (a : Assembly) (c : Certificate a.probe) (mode : Bool)
    (phase : Phase) (n : Nat) (on : Bool) (e : Proof) : Prop :=
  if mode then Valid a c phase n on e else Legal a c n on e

variable {a : Assembly} {c : Certificate a.probe}
  {mode : Bool} {phase : Phase} {n : Nat} {on i j : Bool} {e f : Proof}
  {q : Kernel.Grade} {o : Origin} {r : Request}

theorem Permitted.coherent (h : Permitted a c mode n on e) :
    EventText.Classes.Coherent c.registration n e := by
  cases mode
  · exact Legal.coherent h
  · exact Valid.coherent h

private theorem Tracks.isActive (h : Tracks a c mode phase n on e) :
    ModuleClassHeads.active e = on := by
  cases mode
  · exact Legal.isActive h
  · exact Valid.isActive h

private theorem Tracks.app {t : Ty}
    (l : Tracks a c mode (.prefixOf o) n i e)
    (x : Tracks a c mode (.ready (request o)) n j f) :
    Tracks a c mode (.prefixOf (advance o)) n (i || j) (.app q t e f) := by
  cases mode
  · exact Legal.app l x
  · exact Valid.app l x

private theorem Tracks.pair
    (l : Tracks a c mode (.ready none) n i e)
    (x : Tracks a c mode (.ready none) n j f) :
    Tracks a c mode (.ready r) n (i || j) (.pair e f) := by
  cases mode
  · exact Legal.pair l x
  · exact Valid.pair l x

private theorem Tracks.lam (h : Tracks a c mode (.ready none) (n+1) on e) :
    Tracks a c mode (.ready r) n on (.lam q e) := by
  cases mode
  · exact Legal.lam h
  · exact Valid.lam h

private theorem Tracks.finish (h : Tracks a c mode (.prefixOf o) n on e)
    (ok : permitted c o r) : Tracks a c mode (.ready r) n on e := by
  cases mode
  · exact h
  · exact Valid.finish h ok

theorem Permitted.dispatch (h : Permitted a c mode n true e) :
    ∃ depth m k d, ModuleClassHeads.OccursAt n e depth m k d ∧ ModuleClassHeads.Call a c m k d := by
  cases mode
  · exact Legal.dispatch h
  · exact Valid.dispatch h

structure Program (a : Assembly) (c : Certificate a.probe) (contextual : Bool := false) where
  q : PlanTree.Program c.registration.header
  expanded : q.expanded = false
  declarations : q.declarations = c.declarations
  target : q.target = c.target
  legal : ∀ {v}, PlanTree.Pinned v 0 q.tree.slots → Accept q.tree.gates v →
    Permitted a c contextual 0 true (q.evidence v)

theorem Program.replay (p : Program a c mode) {frame : String} {words xs : List Nat}
    (ready : Record.prepare (p.q.plan frame) words = some xs)
    (checked : Record.check (p.q.plan frame) words = true) :
    Permitted a c mode 0 true (p.q.evidence (Record.values xs)) := by
  have bound := (Record.prepare_iff.mp ready).1
  obtain ⟨ys,other,_,ok⟩ := Record.check_iff.mp checked
  obtain rfl := other.unique bound
  refine p.legal ?_ ok
  intro j k hit
  rw [Nat.zero_add]
  apply bound.literal
  change (p.q.tree.slots ++ Compare.publicWords frame)[j]? = some (some k)
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

private def initial (c : Certificate a.probe) :=
  PlanTree.outer (c.declarations.map normal) c.registration.header.objects.length

private def assemble (a : Assembly) (c : Certificate a.probe)
    (r : Route (initial c) (normal c.target) (TypedPlan.full (initial c)) (Permitted a c mode 0 true)) :
    Option (Program a c mode) := do
  if fits : (c.declarations.map normal).all (Ty.fits 0) && (normal c.target).fits 0 then
    let tree ← TypedPlan.emit r 0
    return ⟨⟨c.declarations,c.target,false,c.profile,fits,tree.toBlock⟩,rfl,rfl,rfl,tree.good⟩
  failure

private structure Budget where
  left : Nat
  frontier : Bool := false

private abbrev Work := StateT Budget Option

private def spend (n : Nat) : Work Unit := do
  let b ← get
  guard (n ≤ b.left)
  set {b with left := b.left-n}

-- At each exact linear footprint retain both the unrestricted family
-- and a subfamily guaranteed to dispatch a visible method. Once one
-- child dispatches, its siblings need only obey scope and typing.
private def Allowed (a : Assembly) (c : Certificate a.probe)
    (mode : Bool) (phase : Phase) (s : Scope) (e : Proof) :=
  ∃ active, Tracks a c mode phase s.objects.length active e

private structure Ways (a : Assembly) (c : Certificate a.probe) (mode : Bool)
    (phase : Phase) (s : Scope)
    (t : Ty) (u : Pair) (P : Proof → Prop := fun _ => True) where
  any : Route s t u (fun e => P e ∧ Allowed a c mode phase s e)
  live : Option (Route s t u (fun e => P e ∧ Tracks a c mode phase s.objects.length true e))
  idle : Option (Route s t u (fun e => P e ∧ Tracks a c mode phase s.objects.length false e))

private abbrev Row (a : Assembly) (c : Certificate a.probe) (mode : Bool)
    (phase : Phase) (s : Scope) (t : Ty) :=
  (u : Pair) × Ways a c mode phase s t u

private abbrev Table (a : Assembly) (c : Certificate a.probe) (mode : Bool)
    (phase : Phase) (s : Scope) (t : Ty) :=
  List (Row a c mode phase s t)

variable {s : Scope} {t x y : Ty} {u w : Pair} {G H I : Proof → Prop}

private def start {flag : Bool} {term : Proof}
    (result : PlanTree.Result s t term u) (legal : Tracks a c mode phase s.objects.length flag term) :
    Ways a c mode phase s t u :=
  let leaf := TypedPlan.leaf (G:=fun e => True ∧ Tracks a c mode phase s.objects.length flag e)
    term result ⟨trivial,legal⟩
  ⟨TypedPlan.weaken leaf (fun hit => ⟨trivial,_,hit.2⟩),
    if hit : flag = true then some (hit ▸ leaf) else none,
    if hit : flag = false then some (hit ▸ leaf) else none⟩

private def require {α : Type} (o : Option α) : Work α :=
  match o with
  | some v => pure v
  | none => failure

private def mergeOpt (l r : Option (Route s t u G)) : Work (Option (Route s t u G)) :=
  match l,r with
  | some x,some y => return some (← require (TypedPlan.union x y))
  | _,_ => pure (l.or r)

-- Merge alternatives with a discriminator recoverable from the proof.
private def partition (test : Proof → Bool)
    (l : Option (Route s t u H)) (r : Option (Route s t u I))
    (left : ∀ {e}, H e → test e = true ∧ G e)
    (right : ∀ {e}, I e → test e = false ∧ G e) : Work (Option (Route s t u G)) :=
  match l,r with
  | some x,some y => return some (← require (TypedPlan.unionBy test x y left right))
  | some x,none => pure (some (TypedPlan.weaken x (fun h => (left h).2)))
  | none,some y => pure (some (TypedPlan.weaken y (fun h => (right h).2)))
  | none,none => pure none

private def merge (l r : Ways a c mode phase s t u) : Work (Ways a c mode phase s t u) := do
  spend (1 + l.any.keys.length * r.any.keys.length)
  return ⟨← require (TypedPlan.union l.any r.any),← mergeOpt l.live r.live,← mergeOpt l.idle r.idle⟩

private def addRow {F : Pair → Type} (combineRows : ∀ {p}, F p → F p → Work (F p))
    (r : (p : Pair) × F p) : List ((p : Pair) × F p) → Work (List ((p : Pair) × F p))
  | [] => pure [r]
  | p::ps => do
    spend 1
    if eq : r.1 = p.1 then
      return ⟨p.1,← combineRows p.2 (eq ▸ r.2)⟩ :: ps
    return p :: (← addRow combineRows r ps)

private def lookup (rs : Table a c mode phase s t) (u : Pair) : Option (Ways a c mode phase s t u) :=
  rs.findSome? fun r => if eq : r.1 = u then some (eq ▸ r.2) else none

private def leftActive : Proof → Bool
  | .pair l _ | .app _ _ l _ => ModuleClassHeads.active l
  | _ => false

-- Separate the disjoint alternatives "left active, right arbitrary"
-- and "left inactive, right active" by inspecting the selected proof.
private def join {z : Pair} {lPhase rPhase : Phase}
    (l : Ways a c mode lPhase s x u) (r : Ways a c mode rPhase s y w)
    (op : Proof → Proof → Proof)
    (select : ∀ f g, leftActive (op f g) = ModuleClassHeads.active f)
    (legal : ∀ {i j e f},
      Tracks a c mode lPhase s.objects.length i e → Tracks a c mode rPhase s.objects.length j f →
      Tracks a c mode phase s.objects.length (i || j) (op e f))
    (build : ∀ {L R O : Proof → Prop}, Route s x u L → Route s y w R →
      (∀ {e f}, L e → R f → O (op e f)) → Route s t z (fun e => G e ∧ O e)) :
    Work (Ways a c mode phase s t z G) := do
  let branch := fun flag e => leftActive e = flag ∧ Tracks a c mode phase s.objects.length true e
  let first := l.live.map fun v => build (O:=branch true) v r.any (by
    rintro e f ⟨_,hx⟩ ⟨_,_,hy⟩
    exact ⟨(select e f).trans hx.isActive,legal hx hy⟩)
  let second := (do
    let v ← l.idle
    let w ← r.live
    return build (O:=branch false) v w (fun hx hy =>
      ⟨(select _ _).trans hx.2.isActive,legal hx.2 hy.2⟩))
  let live ← partition (G:=fun e => G e ∧ Tracks a c mode phase s.objects.length true e)
    leftActive first second
    (fun h => ⟨h.2.1,h.1,h.2.2⟩) (fun h => ⟨h.2.1,h.1,h.2.2⟩)
  let all := build (O:=Allowed a c mode phase s) l.any r.any (by
    rintro _ _ ⟨_,_,hx⟩ ⟨_,_,hy⟩
    exact ⟨_,legal hx hy⟩)
  let idle := (do
    let v ← l.idle
    let w ← r.idle
    return build (O:=Tracks a c mode phase s.objects.length false) v w (fun hx hy => legal hx.2 hy.2))
  return ⟨all,live,idle⟩

private def pair (l : Ways a c mode (.ready none) s x u)
    (right : Ways a c mode (.ready none) s y u) :
    Work (Ways a c mode (.ready r) s (.both x y) u) :=
  join l right .pair (fun _ _ => rfl) (fun hx hy => .pair hx hy)
    (fun x y h => TypedPlan.pair x y (fun a b => ⟨trivial,h a b⟩))

private def abstractOne (body : Ways a c mode (.ready none) (s.obj x) y (TypedPlan.under u)) :
    Ways a c mode (.ready r) s (.arr .one x y) u :=
  ⟨TypedPlan.lam body.any (by rintro _ ⟨_,_,h⟩; exact ⟨trivial,_,.lam h⟩),
    body.live.map fun r => TypedPlan.lam r (fun h => ⟨trivial,.lam h.2⟩),
    body.idle.map fun r => TypedPlan.lam r (fun h => ⟨trivial,.lam h.2⟩)⟩

private def abstractMany (body : Ways a c mode (.ready none) (s.underObject .many x (by decide)) y u) :
    Ways a c mode (.ready r) s (.arr .many x y) u :=
  ⟨TypedPlan.lamOther (by decide) body.any (by rintro _ ⟨_,_,h⟩; exact ⟨trivial,_,.lam h⟩),
    body.live.map fun r => TypedPlan.lamOther (by decide) r (fun h => ⟨trivial,.lam h.2⟩),
    body.idle.map fun r => TypedPlan.lamOther (by decide) r (fun h => ⟨trivial,.lam h.2⟩)⟩

-- The same curried head can reach the same total footprint via several
-- partitions. Recover the function's footprint from the supplied proof.
private def footprint : Usage.Flow → Pair
  | .read j => ⟨2^j,1⟩
  | .seq x y => TypedPlan.plus (footprint x) (footprint y)
  | .alt x _ => footprint x
  | .bind f => let p := footprint f; ⟨p.weight/2,p.count-1⟩
  | _ => ⟨0,0⟩

private theorem footprint_eq {f : Usage.Flow} (ok : UseCount.Cert f u) : footprint f = u := by
  induction ok with
  | seq _ _ l r => rw [footprint,l,r]; rfl
  | alt _ _ l _ => exact l
  | bind _ ih =>
    rw [footprint,ih]
    simp only
    congr <;> omega
  | _ => rfl

private def part (s : Scope) : Proof → Pair
  | .app _ _ f _ => footprint (f.flow s.grades)
  | _ => ⟨0,0⟩

private structure Pieces (a : Assembly) (c : Certificate a.probe) (mode : Bool)
    (phase : Phase) (s : Scope) (t : Ty) (u : Pair) where
  cuts : List Pair
  ways : Ways a c mode phase s t u (fun e => part s e ∈ cuts)

private def Pieces.finish (p : Pieces a c mode phase s t u) : Ways a c mode phase s t u :=
  ⟨TypedPlan.weaken p.ways.any (fun h => ⟨trivial,h.2⟩),
    p.ways.live.map (fun r => TypedPlan.weaken r (fun h => ⟨trivial,h.2⟩)),
    p.ways.idle.map (fun r => TypedPlan.weaken r (fun h => ⟨trivial,h.2⟩))⟩

private def Pieces.merge (l r : Pieces a c mode phase s t u) : Work (Pieces a c mode phase s t u) := do
  spend (1 + l.cuts.length * r.cuts.length)
  if apart : ∀ k ∈ r.cuts, k ∉ l.cuts then
    let test := fun e => decide (part s e ∈ l.cuts)
    let side (G : Proof → Prop) (ks : List Pair) := fun e => part s e ∈ ks ∧ G e
    have left {G : Proof → Prop} {e : Proof} (ok : side G l.cuts e) :
        test e = true ∧ side G (l.cuts ++ r.cuts) e :=
      ⟨decide_eq_true ok.1,List.mem_append_left _ ok.1,ok.2⟩
    have right {G : Proof → Prop} {e : Proof} (ok : side G r.cuts e) :
        test e = false ∧ side G (l.cuts ++ r.cuts) e :=
      ⟨decide_eq_false (apart _ ok.1),List.mem_append_right _ ok.1,ok.2⟩
    let all ← require (TypedPlan.unionBy test l.ways.any r.ways.any left right)
    let live ← partition test l.ways.live r.ways.live left right
    let idle ← partition test l.ways.idle r.ways.idle left right
    return ⟨_,all,live,idle⟩
  failure

private def applied {q : Kernel.Grade}
    (f : Ways a c mode (.prefixOf o) s (.arr q x y) u) (arg : Ways a c mode (.ready (request o)) s x w)
    (domain : x ≠ .base .nat) (fit : x.fitsIn s.motives s.types s.indices)
    (allowed : q ≠ .one → w = ⟨0,0⟩) :
    Work (Pieces a c mode (.prefixOf (advance o)) s y (TypedPlan.plus u w)) := do
  return ⟨[u],← join (G:=fun e => part s e ∈ [u]) f arg (.app q x)
    (fun _ _ => rfl) (fun hx hy => .app hx hy)
    (fun l r h => TypedPlan.app (TypedPlan.strengthen l) r domain fit allowed
      (fun a b => ⟨List.mem_singleton.mpr (footprint_eq a.1.2.2),h a.2 b⟩))⟩

-- In direct mode all origins are plain, so equal signatures share
-- their premise work as before. Contextual groups additionally agree
-- on the exact source slot and the argument position.
private abbrev Groups (a : Assembly) (c : Certificate a.probe) (mode : Bool) (s : Scope) :=
  List ((t : Ty) × (o : Origin) × Table a c mode (.prefixOf o) s t)

private def group (t : Ty) (o : Origin) (row : Row a c mode (.prefixOf o) s t) :
    Groups a c mode s → Work (Groups a c mode s)
  | [] => pure [⟨t,o,[row]⟩]
  | g::gs => do
    spend 1
    if eq : t = g.1 ∧ o = g.2.1 then
      let rows ← addRow merge (eq.1 ▸ eq.2 ▸ row) g.2.2
      return ⟨g.1,g.2.1,rows⟩ :: gs
    return g :: (← group t o row gs)

private def gather (inv : ModuleClassHeads.Inventory a c) (s : Scope) (k : Nat)
    (r : Request) : (m : Bool) → Work (Groups a c m s)
  | false => (ModuleClassHeads.heads inv s k).foldlM (fun gs h =>
      group h.ty .plain ⟨h.usage,start h.result h.legal⟩ gs) []
  | true =>
    (ModuleClassHeads.candidates inv s k r.isSome).foldlM (fun gs (h : ModuleClassHeads.Candidate a c s) =>
      let ok : Tracks a c true (.prefixOf h.origin) s.objects.length h.active h.term := Valid.start h
      group h.ty h.origin ⟨h.usage,start h.result ok⟩ gs) []

-- Join footprints only. Arguments and operators keep separate choice
-- coordinates, so a large product of terms never becomes a list.
private def extend {q : Kernel.Grade} (fs : Table a c mode (.prefixOf o) s (.arr q x y))
    (args : Table a c mode (.ready (request o)) s x) :
    Work (Table a c mode (.prefixOf (advance o)) s y) := do
  if dom : x ≠ .base .nat ∧ x.fitsIn s.motives s.types s.indices then
    spend (fs.length * args.length)
    let mut rows : List ((p : Pair) × Pieces a c mode (.prefixOf (advance o)) s y p) := []
    for f in fs do
      for arg in args do
        if f.1.weight &&& arg.1.weight != 0 then continue
        if ok : q ≠ .one → arg.1 = ⟨0,0⟩ then
          let row ← applied f.2 arg.2 dom.1 dom.2 ok
          rows ← addRow (F:=Pieces a c mode (.prefixOf (advance o)) s y) Pieces.merge
            ⟨TypedPlan.plus f.1 arg.1,row⟩ rows
    return rows.map fun row => ⟨row.1,row.2.finish⟩
  return []

private def complete (ok : permitted c o r)
    (w : Ways a c mode (.prefixOf o) s t u) : Ways a c mode (.ready r) s t u :=
  ⟨TypedPlan.weaken w.any (by rintro _ ⟨_,_,h⟩; exact ⟨trivial,_,h.finish ok⟩),
    w.live.map fun v => TypedPlan.weaken v (fun h => ⟨trivial,h.2.finish ok⟩),
    w.idle.map fun v => TypedPlan.weaken v (fun h => ⟨trivial,h.2.finish ok⟩)⟩

-- Charge both declaration lookups and the spine walks even on a
-- rejected occurrence. General group and row costs are paid separately.
private def inspection : Origin → Request → Nat
  | .privateCall child extra _,some (parent,given) => child + parent + extra + given + 3
  | _,_ => 1

-- Pass a request down the right edge only. Once the spine is complete
-- its own request is checked against the original two declarations.
private def eliminate (goal : Ty) (r : Request)
    (premise : (ty : Ty) → (x : Request) → Work (Table a c mode (.ready x) s ty)) :
    (t : Ty) → (o : Origin) → Table a c mode (.prefixOf o) s t →
      Work (Table a c mode (.ready r) s goal)
  | .arr q x y,o,rs => do
    if rs.isEmpty || q == .zero then return []
    spend 1
    let args ← premise x (request o)
    eliminate goal r premise y (advance o) (← extend rs args)
  | t,o,rs => do
    if mode then spend (inspection o r + rs.length)
    if same : t = goal then
      if ok : permitted c o r then
        return same ▸ (rs.map fun v => ⟨v.1,complete ok v.2⟩)
    return []

-- A premise spends one application round. Curried operands are siblings,
-- and introductions consume structural depth without spending a round.
private def search (mode : Bool) (inv : ModuleClassHeads.Inventory a c) :
    Nat → Nat → (s : Scope) → (goal : Ty) → (r : Request) → Work (Table a c mode (.ready r) s goal)
  | 0,_,_,_,_ => failure
  | n+1,rounds,s,.both l r,_ => do
    let ls ← search mode inv n rounds s l none
    let rs ← search mode inv n rounds s r none
    spend (ls.length * rs.length + 1)
    let mut pairs := []
    for row in ls do
      let some right := lookup rs row.1 | continue
      pairs := ⟨row.1,← pair row.2 right⟩ :: pairs
    return pairs.reverse
  | n+1,rounds,s,.arr .one x y,_ => do
    spend 1
    guard (s.locals.length < 256)
    let inner ← search mode inv n rounds (s.obj x) y none
    return inner.filterMap fun row =>
      let u : Pair := ⟨row.1.weight/2,row.1.count-1⟩
      if eq : row.1 = TypedPlan.under u then some ⟨u,abstractOne (eq ▸ row.2)⟩ else none
  | n+1,rounds,s,.arr .many x y,_ => do
    spend 1
    let inner ← search mode inv n rounds (s.underObject .many x (by decide)) y none
    return inner.map fun row => ⟨row.1,abstractMany row.2⟩
  | n+1,rounds,s,.base (.atom k),r => do
    spend (ModuleClassHeads.cost inv s k)
    let groups ← gather inv s k r mode
    let premise : (ty : Ty) → (x : Request) → Work (Table a c mode (.ready x) s ty) := fun ty x =>
      match rounds with
      | 0 => do modify fun b => {b with frontier := true}; return []
      | m+1 => search mode inv n m s ty x
    let mut rows := []
    for g in groups do
      let found ← eliminate (.base (.atom k)) r premise g.1 g.2.1 g.2.2
      for row in found do
        rows ← addRow merge row rows
    return rows
  | _+1,_,_,_,_ => pure []

-- Each complete pass covers one more layer of application premises.
-- Stop on a closed frontier, or retain the preceding complete pass if
-- work, structural depth, or an ordinal bound blocks the next layer.
-- Each mode has one shared allowance across all depths. A failed
-- pass terminates its mode. A caller trying both can spend at most
-- two such allowances, including the passes that return no plan.
def compileWith (a : Assembly) (c : Certificate a.probe) (mode : Bool) :
    Option (Program a c mode) := do
  let inv ← ModuleClassHeads.inventory a c
  let s := initial c
  let mut left := 16384
  let mut best := none
  for rounds in [:257] do
    let some (rows,b) := (search mode inv 256 rounds s (normal c.target) none).run ⟨left,false⟩ | break
    left := b.left
    if let some ways := lookup rows (TypedPlan.full s) then
      if let some live := ways.live then
        let some program := assemble (mode:=mode) a c (TypedPlan.weaken live (fun h => h.2)) | break
        best := some program
    if !b.frontier then break
  best

def compile (a : Assembly) (c : Certificate a.probe) : Option (Program a c) :=
  compileWith a c false

#print axioms Program.replay
#print axioms Permitted.dispatch
#print axioms Permitted.coherent
#print axioms compileWith
#print axioms compile
end No.ModuleClassPlan

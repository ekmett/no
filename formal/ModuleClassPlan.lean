import ModuleClassHeads
import TypedPlan

namespace No.ModuleClassPlan
set_option autoImplicit false
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads (Legal Head)
open TypedPlan (Route)
open PlanTree (Scope)
open Index (Ty Proof normal)
open UseCount (Pair)

structure Program (a : Assembly) (c : Certificate a.probe) where
  q : PlanTree.Program c.registration.header
  expanded : q.expanded = false
  declarations : q.declarations = c.declarations
  target : q.target = c.target
  legal : ∀ {v}, PlanTree.Pinned v 0 q.tree.slots → Accept q.tree.gates v →
    Legal a c 0 true (q.evidence v)

variable {a : Assembly} {c : Certificate a.probe}

theorem Program.replay (p : Program a c) {frame : String} {words xs : List Nat}
    (ready : Record.prepare (p.q.plan frame) words = some xs)
    (checked : Record.check (p.q.plan frame) words = true) :
    Legal a c 0 true (p.q.evidence (Record.values xs)) := by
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
    (r : Route (initial c) (normal c.target) (TypedPlan.full (initial c)) (Legal a c 0 true)) :
    Option (Program a c) := do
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
private def Allowed (a : Assembly) (c : Certificate a.probe) (s : Scope) (e : Proof) :=
  ∃ active, Legal a c s.objects.length active e

private structure Ways (a : Assembly) (c : Certificate a.probe) (s : Scope)
    (t : Ty) (u : Pair) (P : Proof → Prop := fun _ => True) where
  any : Route s t u (fun e => P e ∧ Allowed a c s e)
  live : Option (Route s t u (fun e => P e ∧ Legal a c s.objects.length true e))
  idle : Option (Route s t u (fun e => P e ∧ Legal a c s.objects.length false e))

private abbrev Row (a : Assembly) (c : Certificate a.probe) (s : Scope) (t : Ty) :=
  (u : Pair) × Ways a c s t u

private abbrev Table (a : Assembly) (c : Certificate a.probe) (s : Scope) (t : Ty) :=
  List (Row a c s t)

variable {s : Scope} {t x y : Ty} {u w : Pair} {G H I : Proof → Prop}

private def start (h : Head a c s) : Ways a c s h.ty h.usage :=
  let leaf := TypedPlan.leaf (G:=fun e => True ∧ Legal a c s.objects.length h.active e)
    h.term h.result ⟨trivial,h.legal⟩
  ⟨TypedPlan.weaken leaf (fun hit => ⟨trivial,_,hit.2⟩),
    if hit : h.active = true then some (hit ▸ leaf) else none,
    if hit : h.active = false then some (hit ▸ leaf) else none⟩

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

private def merge (l r : Ways a c s t u) : Work (Ways a c s t u) := do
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

private def lookup (rs : Table a c s t) (u : Pair) : Option (Ways a c s t u) :=
  rs.findSome? fun r => if eq : r.1 = u then some (eq ▸ r.2) else none

private def leftActive : Proof → Bool
  | .pair l _ | .app _ _ l _ => ModuleClassHeads.active l
  | _ => false

-- Separate the disjoint alternatives "left active, right arbitrary"
-- and "left inactive, right active" by inspecting the selected proof.
private def join {z : Pair}
    (l : Ways a c s x u) (r : Ways a c s y w)
    (op : Proof → Proof → Proof)
    (select : ∀ f g, leftActive (op f g) = ModuleClassHeads.active f)
    (legal : ∀ {i j e f}, Legal a c s.objects.length i e → Legal a c s.objects.length j f →
      Legal a c s.objects.length (i || j) (op e f))
    (build : ∀ {L R O : Proof → Prop}, Route s x u L → Route s y w R →
      (∀ {e f}, L e → R f → O (op e f)) → Route s t z (fun e => G e ∧ O e)) :
    Work (Ways a c s t z G) := do
  let branch := fun flag e => leftActive e = flag ∧ Legal a c s.objects.length true e
  let first := l.live.map fun v => build (O:=branch true) v r.any (by
    rintro e f ⟨_,hx⟩ ⟨_,_,hy⟩
    exact ⟨(select e f).trans hx.isActive,legal hx hy⟩)
  let second := (do
    let v ← l.idle
    let w ← r.live
    return build (O:=branch false) v w (fun hx hy =>
      ⟨(select _ _).trans hx.2.isActive,legal hx.2 hy.2⟩))
  let live ← partition (G:=fun e => G e ∧ Legal a c s.objects.length true e) leftActive first second
    (fun h => ⟨h.2.1,h.1,h.2.2⟩) (fun h => ⟨h.2.1,h.1,h.2.2⟩)
  let all := build (O:=Allowed a c s) l.any r.any (by
    rintro _ _ ⟨_,_,hx⟩ ⟨_,_,hy⟩
    exact ⟨_,legal hx hy⟩)
  let idle := (do
    let v ← l.idle
    let w ← r.idle
    return build (O:=Legal a c s.objects.length false) v w (fun hx hy => legal hx.2 hy.2))
  return ⟨all,live,idle⟩

private def pair (l : Ways a c s x u) (r : Ways a c s y u) : Work (Ways a c s (.both x y) u) :=
  join l r .pair (fun _ _ => rfl) (fun hx hy => .pair hx hy)
    (fun x y h => TypedPlan.pair x y (fun a b => ⟨trivial,h a b⟩))

private def abstractOne (body : Ways a c (s.obj x) y (TypedPlan.under u)) :
    Ways a c s (.arr .one x y) u :=
  ⟨TypedPlan.lam body.any (by rintro _ ⟨_,_,h⟩; exact ⟨trivial,_,.lam h⟩),
    body.live.map fun r => TypedPlan.lam r (fun h => ⟨trivial,.lam h.2⟩),
    body.idle.map fun r => TypedPlan.lam r (fun h => ⟨trivial,.lam h.2⟩)⟩

private def abstractMany (body : Ways a c (s.underObject .many x (by decide)) y u) :
    Ways a c s (.arr .many x y) u :=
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

private structure Pieces (a : Assembly) (c : Certificate a.probe) (s : Scope) (t : Ty) (u : Pair) where
  cuts : List Pair
  ways : Ways a c s t u (fun e => part s e ∈ cuts)

private def Pieces.finish (p : Pieces a c s t u) : Ways a c s t u :=
  ⟨TypedPlan.weaken p.ways.any (fun h => ⟨trivial,h.2⟩),
    p.ways.live.map (fun r => TypedPlan.weaken r (fun h => ⟨trivial,h.2⟩)),
    p.ways.idle.map (fun r => TypedPlan.weaken r (fun h => ⟨trivial,h.2⟩))⟩

private def Pieces.merge (l r : Pieces a c s t u) : Work (Pieces a c s t u) := do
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

private def applied {q : Kernel.Grade} (f : Ways a c s (.arr q x y) u) (arg : Ways a c s x w)
    (domain : x ≠ .base .nat) (fit : x.fitsIn s.motives s.types s.indices)
    (allowed : q ≠ .one → w = ⟨0,0⟩) : Work (Pieces a c s y (TypedPlan.plus u w)) := do
  return ⟨[u],← join (G:=fun e => part s e ∈ [u]) f arg (.app q x) (fun _ _ => rfl) (fun hx hy => .app hx hy)
    (fun l r h => TypedPlan.app (TypedPlan.strengthen l) r domain fit allowed
      (fun a b => ⟨List.mem_singleton.mpr (footprint_eq a.1.2.2),h a.2 b⟩))⟩

-- Group specialized heads before descending into their arguments.
-- Equal signatures share all premise work, including nested choices.
private abbrev Groups (a : Assembly) (c : Certificate a.probe) (s : Scope) :=
  List ((t : Ty) × Table a c s t)

private def group (h : Head a c s) : Groups a c s → Work (Groups a c s)
  | [] => pure [⟨h.ty,[⟨h.usage,start h⟩]⟩]
  | g::gs => do
    spend 1
    if eq : h.ty = g.1 then
      let rows ← addRow merge ⟨h.usage,eq ▸ start h⟩ g.2
      return ⟨g.1,rows⟩ :: gs
    return g :: (← group h gs)

-- Join footprints only. Arguments and operators keep separate choice
-- coordinates, so a large product of terms never becomes a list.
private def extend {q : Kernel.Grade} (fs : Table a c s (.arr q x y))
    (args : Table a c s x) : Work (Table a c s y) := do
  if dom : x ≠ .base .nat ∧ x.fitsIn s.motives s.types s.indices then
    spend (fs.length * args.length)
    let mut rows : List ((p : Pair) × Pieces a c s y p) := []
    for f in fs do
      for arg in args do
        if f.1.weight &&& arg.1.weight != 0 then continue
        if ok : q ≠ .one → arg.1 = ⟨0,0⟩ then
          let row ← applied f.2 arg.2 dom.1 dom.2 ok
          rows ← addRow (F:=Pieces a c s y) Pieces.merge ⟨TypedPlan.plus f.1 arg.1,row⟩ rows
    return rows.map fun row => ⟨row.1,row.2.finish⟩
  return []

private def eliminate (goal : Ty) (premise : (ty : Ty) → Work (Table a c s ty)) :
    (t : Ty) → Table a c s t → Work (Table a c s goal)
  | .arr q x y,rs => do
    if rs.isEmpty || q == .zero then return []
    spend 1
    let args ← premise x
    eliminate goal premise y (← extend rs args)
  | t,rs => pure (if same : t = goal then same ▸ rs else [])

-- A premise spends one application round. Curried operands are siblings,
-- and introductions consume structural depth without spending a round.
private def search (inv : ModuleClassHeads.Inventory a c) :
    Nat → Nat → (s : Scope) → (goal : Ty) → Work (Table a c s goal)
  | 0,_,_,_ => failure
  | n+1,rounds,s,.both l r => do
    let ls ← search inv n rounds s l
    let rs ← search inv n rounds s r
    spend (ls.length * rs.length + 1)
    let mut pairs := []
    for row in ls do
      let some right := lookup rs row.1 | continue
      pairs := ⟨row.1,← pair row.2 right⟩ :: pairs
    return pairs.reverse
  | n+1,rounds,s,.arr .one x y => do
    spend 1
    guard (s.locals.length < 256)
    let inner ← search inv n rounds (s.obj x) y
    return inner.filterMap fun row =>
      let u : Pair := ⟨row.1.weight/2,row.1.count-1⟩
      if eq : row.1 = TypedPlan.under u then some ⟨u,abstractOne (eq ▸ row.2)⟩ else none
  | n+1,rounds,s,.arr .many x y => do
    spend 1
    let inner ← search inv n rounds (s.underObject .many x (by decide)) y
    return inner.map fun row => ⟨row.1,abstractMany row.2⟩
  | n+1,rounds,s,.base (.atom k) => do
    spend (ModuleClassHeads.cost inv s k)
    let groups ← (ModuleClassHeads.heads inv s k).foldlM (fun gs h => group h gs) []
    let premise : (ty : Ty) → Work (Table a c s ty) := fun ty =>
      match rounds with
      | 0 => do modify fun b => {b with frontier := true}; return []
      | m+1 => search inv n m s ty
    let mut rows := []
    for g in groups do
      let found ← eliminate (.base (.atom k)) premise g.1 g.2
      for row in found do
        rows ← addRow merge row rows
    return rows
  | _+1,_,_,_ => pure []

-- Each complete pass covers one more layer of application premises.
-- Stop on a closed frontier, or retain the preceding complete pass if
-- work, structural depth, or an ordinal bound blocks the next layer.
def compile (a : Assembly) (c : Certificate a.probe) : Option (Program a c) := do
  let inv ← ModuleClassHeads.inventory a c
  let s := initial c
  let mut left := 16384
  let mut best := none
  for rounds in [:257] do
    let some (rows,b) := (search inv 256 rounds s (normal c.target)).run ⟨left,false⟩ | break
    left := b.left
    if let some ways := lookup rows (TypedPlan.full s) then
      if let some live := ways.live then
        let some program := assemble a c (TypedPlan.weaken live (fun h => h.2)) | break
        best := some program
    if !b.frontier then break
  best

#print axioms Program.replay
#print axioms compile
end No.ModuleClassPlan

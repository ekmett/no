import ModuleClassPlan
import ModuleGroupedReach
import ModuleGroupedApply

/- Specialize visible actions on visible atoms. A full ordered sequence
   of dictionaries is one typed head. The ordinary planner then checks
   the explicit operands using the same footprint and choice rules. -/
namespace No.ModuleGroupedPlan
set_option autoImplicit false
open EventText
open EventText.Classes.Grouped (Action)
open ModuleClassAssembly.Grouped (Assembly)
open ModuleClassDeclarations.Grouped (Certificate Supply supply)
open ModuleClassPlan (Domain Inventory Head)
open ModuleClassHeads (active checked)
open ModuleGroupedReach (Invokes Active reachable)
open Index (Ty Proof normal)
open PlanTree (Scope)

def Visible (a : Assembly) (names : List String) (slot : Nat) :=
  ∃ name, names[slot]? = some name ∧ name ∈ a.visible

structure Call (a : Assembly) (c : Certificate a) (n : Nat)
    (f : Action) (k : Nat) (ds : List Nat) (e : Proof) : Prop where
  registered : f ∈ a.bundle.functions
  invokes : Invokes a.bundle f.slot
  head : Visible a (a.bundle.header.objects.map Prod.fst) f.slot
  atom : Visible a a.bundle.header.atoms k
  trace : ClassDispatch.trace e = some (n+f.slot,[k],ds)
  slots : ClassDispatch.expected c.catalog n [k] f.contract.demands = some ds
  contract : c.catalog.functions f.slot = some f.contract
  direct : ∃ s : Supply a, s.allowed n ds
  active : ModuleClassHeads.active e = true

structure Seed (a : Assembly) (j : Nat) : Prop where
  ordinary : j < a.bundle.first
  visible : Visible a (a.bundle.header.objects.map Prod.fst) j
  source : ∃ k, Visible a a.bundle.header.atoms k ∧
    ∃ d ∈ a.bundle.header.data, ∃ name pos,
      d.ctors[pos]? = some (name,.atom k) ∧ j = d.first + pos

set_option autoImplicit true in
inductive Legal (a : Assembly) (c : Certificate a) : Nat → Bool → Proof → Prop where
  | bound : j < n → Legal a c n false (.localVar j)
  | ctor : Seed a j → Legal a c n false (.localVar (n+j))
  | call : Call a c n f k ds e → Legal a c n true e
  | lam : Legal a c (n+1) on x → Legal a c n on (.lam q x)
  | app : Legal a c n l f → Legal a c n r x → Legal a c n (l || r) (.app q t f x)
  | pair : Legal a c n l x → Legal a c n r y → Legal a c n (l || r) (.pair x y)

variable {a : Assembly} {c : Certificate a} {n : Nat} {e : Proof} {on : Bool}

theorem Legal.isActive (h : Legal a c n on e) : active e = on := by
  induction h with
  | call ok => exact ok.active
  | _ => simp_all [active]

private def domain (a : Assembly) (c : Certificate a) : Domain where
  contextual := false
  permitted := fun _ _ => true
  Tracks := fun _ => Legal a c
  isActive := Legal.isActive
  app := Legal.app
  pair := Legal.pair
  lam := Legal.lam
  finish := fun h _ => h

structure Program (a : Assembly) (c : Certificate a) where
  q : PlanTree.Program a.bundle.header
  preferred : Unit → Option (List Nat)
  expanded : q.expanded = false
  declarations : q.declarations = c.declarations
  target : q.target = c.target
  legal : ∀ {v}, PlanTree.Pinned v 0 q.tree.slots → Accept q.tree.gates v →
    Legal a c 0 true (q.evidence v)

private def initial (c : Certificate a) :=
  PlanTree.outer (c.declarations.map normal) a.bundle.header.objects.length

private def emit (c : Certificate a)
    (r : TypedPlan.Route (initial c) (normal c.target) (TypedPlan.full (initial c))
      (Legal a c 0 true)) : Option {p : Program a c // ModuleClassPlan.Chooses p.q.tree p.preferred} := do
  if fits : (c.declarations.map normal).all (Ty.fits 0) && (normal c.target).fits 0 then
    let ⟨tree,built⟩ ← (TypedPlan.emit r 0).attach
    return ⟨⟨⟨c.declarations,c.target,false,c.profile,fits,tree.toBlock⟩,tree.preferred,rfl,rfl,rfl,tree.good⟩,
      _,r,tree,built,rfl,rfl⟩
  failure

private structure Context (a : Assembly) (c : Certificate a) where
  reached : Active a.bundle
  authorized : Supply a
  globals : Array Ty
  names : Array String
  atoms : Array String
  functions : List {f : Action // f ∈ a.bundle.functions}
  visible : Std.HashSet String
  decls : globals = (c.declarations.map normal).toArray
  carriers : atoms = a.bundle.header.atoms.toArray
  labels : names = (a.bundle.header.objects.map Prod.fst).toArray
  known : visible = Std.HashSet.ofList a.visible

private def Context.name (i : Context a c) (slot : Nat) :
    Option (PLift (Visible a (a.bundle.header.objects.map Prod.fst) slot)) := do
  let ⟨label,atSlot⟩ ← (i.names[slot]?).attach
  if ok : i.visible.contains label then
    return ⟨label,by simpa [i.labels] using atSlot,by
      simpa [i.known,Std.HashSet.contains_ofList] using ok⟩
  failure

private def Context.atom (i : Context a c) (k : Nat) :
    Option (PLift (Visible a a.bundle.header.atoms k)) := do
  let ⟨label,atKey⟩ ← (i.atoms[k]?).attach
  if ok : i.visible.contains label then
    return ⟨label,by simpa [i.carriers] using atKey,by simpa [i.known,Std.HashSet.contains_ofList] using ok⟩
  failure

private def admit {s : Scope} (ty : Ty) (term : Proof) {on : Bool}
    (legal : Legal a c s.objects.length on term) : Option (Head (domain a c) s) := do
  let ⟨usage,ok⟩ ← checked s ty term
  return ⟨ty,term,on,usage,.plain,ok,legal⟩

structure Specialized (a : Assembly) (c : Certificate a) (n : Nat) where
  ty : Ty
  term : Proof
  source : ∃ (f : Action), ∃ k decl, (c.declarations.map normal)[f.slot]? = some decl ∧
    ∃ h, ModuleGroupedApply.specialize c.catalog n k f decl = some h ∧
      h.ty = ty ∧ h.term = term ∧ Call a c n f k h.ds term

theorem Specialized.call (h : Specialized a c n) : ∃ f k ds, Call a c n f k ds h.term := by
  obtain ⟨_,_,_,_,_,_,_,_,hit⟩ := h.source
  exact ⟨_,_,_,hit⟩

-- The same authority check serves both the plan and a caller read
-- directly from a graph. In neither case can a hidden name authorize
-- a visible method or a dictionary from an indirect import.
private def specialize (i : Context a c) (n k : Nat)
    (atom : Visible a a.bundle.header.atoms k)
    (f : Action) (mem : f ∈ a.bundle.functions) : Option (Specialized a c n) := do
  if hit : f.slot ∈ i.reached.slots then
    let head ← i.name f.slot
    let ⟨decl,atSlot⟩ ← (i.globals[f.slot]?).attach
    let ⟨x,specialized⟩ ← (ModuleGroupedApply.specialize c.catalog n k f decl).attach
    if direct : i.authorized.allowed n x.ds then
      return ⟨x.ty,x.term,f,k,decl,by simpa [i.decls] using atSlot,x,specialized,rfl,rfl,
        mem,i.reached.invokes _ hit,head.down,atom,
        x.trace,x.slots,x.contract,⟨i.authorized,direct⟩,x.active⟩
  failure

private def actions (i : Context a c) (s : Scope) (goal k : Nat) :
    List (Head (domain a c) s) :=
  match i.atom k with
  | none => []
  | some atom =>
    i.functions.filterMap fun ⟨f,mem⟩ => do
      let x ← specialize i s.objects.length k atom.down f mem
      guard (ModuleClassPlan.resultAtom x.ty == some goal)
      admit x.ty x.term (by obtain ⟨_,_,_,call⟩ := x.call; exact Legal.call call) (on:=true)

private def seeds (i : Context a c) (s : Scope) (k : Nat) : List (Head (domain a c) s) :=
  match i.atom k with
  | none => []
  | some atom =>
    a.bundle.header.data.attach.flatMap fun ⟨d,block⟩ =>
      d.ctors.zipIdx.attach.filterMap fun ⟨((name,form),pos),row⟩ => do
        let j := d.first + pos
        if ok : j < a.bundle.first ∧ form = .atom k then
          let visible ← i.name j
          have ctor := List.mem_zipIdx_iff_getElem?.mp row
          let seed : Seed a j :=
            ⟨ok.1,visible.down,k,atom.down,d,block,name,pos,by simpa [ok.2] using ctor,rfl⟩
          return ← admit (.base (.atom k)) _ (.ctor seed)
        failure

private def bound (a : Assembly) (c : Certificate a) (s : Scope) (k : Nat) :
    List (Head (domain a c) s) :=
  s.objects.zipIdx.filterMap fun (ty,j) => do
    guard (ModuleClassPlan.resultAtom ty == some k)
    if lt : j < s.objects.length then return ← admit ty _ (.bound lt)
    failure

private def context (a : Assembly) (c : Certificate a) : Context a c :=
  let h := a.bundle.header
  ⟨reachable a.bundle,supply a,(c.declarations.map normal).toArray,
    (h.objects.map Prod.fst).toArray,h.atoms.toArray,a.bundle.functions.attach,
    Std.HashSet.ofList a.visible,rfl,rfl,rfl,rfl⟩

-- A single source index for replay. Each lookup specializes only
-- the action named by the graph, at its actual binder depth.
structure Access (a : Assembly) (c : Certificate a) where
  dispatch : (n slot carrier : Nat) → Option (Specialized a c n)

def access (a : Assembly) (c : Certificate a) : Access a c :=
  let i := context a c
  let slots := ClassDispatch.Catalog.slotIndex (i.functions.map fun f => (f.val.slot,f))
  ⟨fun n slot k => do
    let atom ← i.atom k
    let f ← slots[slot]?
    specialize i n k atom.down f.val f.property⟩

-- The result of a helper need not determine its carrier. Inspect
-- public action/carrier pairs, paying for the complete evidence
-- telescope before expanding any operands. No caller graph is read.
private def inventory (a : Assembly) (c : Certificate a) : Inventory (domain a c) :=
  let h := a.bundle.header
  let i := context a c
  let carriers := List.range h.atoms.length
  -- Substituting an atom preserves the arrow spine. While charging
  -- the action table, index residual arities after the hidden binders.
  let (steps,arities) := i.functions.foldl (fun (cost,arities) f =>
    let count := f.val.keys.length
    let arities := match i.globals[f.val.slot]? with
      | some (.allTy b) => arities.insert ((ModuleClassPlan.spine b).1 - count)
      | _ => arities
    (cost + 1 + count,arities)) ((1,∅) : Nat × Std.HashSet Nat)
  let cost := 1 + c.declarations.length + a.providers.length + carriers.length * steps
  ⟨fun s _ => cost + s.objects.length,some arities,fun s k _ =>
    carriers.flatMap (actions i s k) ++ seeds i s k ++ bound a c s k⟩

def compile (a : Assembly) (c : Certificate a) : Option (Program a c) :=
  (ModuleClassPlan.solve (inventory a c) (initial c) (normal c.target) (emit c)).map Subtype.val

theorem chooses {p : Program a c} (ok : compile a c = some p) :
    ModuleClassPlan.Chooses p.q.tree p.preferred := by
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact v.property

theorem emitted {p : Program a c} (ok : compile a c = some p) :
    ModuleClassPlan.Emitted p.q.tree := (chooses ok).emitted

#print axioms access
#print axioms Specialized.call
#print axioms Legal.isActive
#print axioms chooses
#print axioms emitted
#print axioms compile
end No.ModuleGroupedPlan

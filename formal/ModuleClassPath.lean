import ModuleClassPlan
import ModuleClassTransitions
import PathTape

/- Bounded composition of authorized linear class operations. The tape
   selects labels in evaluation order, starting at the input constructor.
   The exposed LF function is read directly from the typed proof. -/
namespace No.ModuleClassPath
set_option autoImplicit false
open EventText (objectKey Form)
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads (Legal)
open ModuleClassTransitions (Inventory stateTy scope)
open Index (Ty Proof normal)
open Explicit (Raw)
open Eliminators (Forward Scoped instantiate refs)
open ClassEvaluation (environment)

-- The only inner binder in this fragment is the argument of the
-- endomorphism. Account for it at both the method and dictionary.
def erase (n : Nat) : Proof → Raw
  | .localVar i => if i < n then .var i else .atom (objectKey (i-n))
  | .lam .one b => .lam (erase (n+1) b)
  | .app _ _ f x => .app (erase n f) (erase n x)
  | .atTy _ (.base (.atom k)) f => .app (erase n f) (Form.atom k).dataRaw
  | _ => .universe

variable {a : Assembly} {c : Certificate a.probe}
open ModuleClassTransitions (state)

private def body (inv : Inventory a c) (t : Proof) : List Nat → Proof
  | [] => t
  | j::js => body inv (.app .one (stateTy inv.k) (inv.head j) t) js

def typed (inv : Inventory a c) (labels : List Nat) := Proof.lam .one (body inv (.localVar 0) labels)

private def expression (inv : Inventory a c) (t : Raw) : List Nat → Raw
  | [] => t
  | j::js => expression inv (.app (inv.raw j) t) js

def raw (inv : Inventory a c) (labels : List Nat) := Raw.lam (expression inv (.var 0) labels)

-- Recover the labels in the reverse of their execution order. Check
-- the whole specialized head, including its carrier and dictionary.
private def peel (inv : Inventory a c) : Proof → Option (List Nat)
  | .localVar 0 => some []
  | .app .one dom f t => do
    let .app .many _ (.atTy _ _ (.localVar i)) _ := f | failure
    let j := i - 1
    guard (dom = stateTy inv.k ∧ f = inv.head j)
    return j :: (← peel inv t)
  | _ => none

def labels (inv : Inventory a c) : Proof → Option (List Nat)
  | .lam .one t => (peel inv t).map List.reverse
  | _ => none

variable {inv : Inventory a c} {xs : List Nat} {src dst : Nat}

private theorem heads {e : UnitFlow.Edge} (h : e ∈ inv.edges) :
    erase 1 (inv.head e.label) = inv.raw e.label ∧
    ∀ t, peel inv (.app .one (stateTy inv.k) (inv.head e.label) t) =
      (peel inv t).map (e.label :: ·) := by
  obtain ⟨dom,b,eq⟩ := inv.shape h
  constructor
  · simp [eq,erase,stateTy,Inventory.raw,ModuleClassTransitions.command]
  · intro t
    rw [eq,peel]
    simp [eq]
    cases peel inv t <;> rfl

private theorem syntax_ok (h : PathTape.Path inv.edges src xs dst) (t : Proof) :
    erase 1 (body inv t xs) = expression inv (erase 1 t) xs ∧
    peel inv (body inv t xs) = (peel inv t).map (xs.reverse ++ ·) := by
  induction h generalizing t with
  | nil => simp [body,expression]
  | @cons e actions stop edge _ ih =>
    obtain ⟨same,matchHead⟩ := heads edge
    rw [body,expression]
    obtain ⟨expr,read⟩ := ih (.app .one (stateTy inv.k) (inv.head e.label) t)
    rw [expr,read,erase,same,matchHead]
    simp [Function.comp_def]

private theorem valid (h : PathTape.Path inv.edges src xs dst) (t : Proof)
    (check : PlanTree.Complete (scope c inv.k) (stateTy inv.k) t) {on : Bool}
    (localTerm : Legal a c 1 on t) :
    PlanTree.Complete (scope c inv.k) (stateTy inv.k) (body inv t xs) ∧
    Legal a c 1 (on || !xs.isEmpty) (body inv t xs) := by
  induction h generalizing t on with
  | nil => simpa [body] using And.intro check localTerm
  | @cons e actions stop edge _ ih =>
    have fn := inv.typed edge
    have use : PlanTree.Complete (scope c inv.k) (stateTy inv.k)
        (.app .one (stateTy inv.k) (inv.head e.label) t) := by
      refine ⟨by simp [Proof.fitsIn,stateTy,Ty.fitsIn,fn.1,check.1],?_,?_⟩
      · rw [Index.check]
        exact Bool.and_eq_true_iff.mpr ⟨fn.2.1,check.2.1⟩
      · exact UseCount.Cert.seq fn.2.2 check.2.2
    simpa [body] using ih _ use (Legal.app (q:=.one) (t:=stateTy inv.k) (inv.legal edge) localTerm)

private theorem closed (inv : Inventory a c) (xs : List Nat) : Scoped 0 (raw inv xs) := by
  intro i mem
  suffices ∀ t, Eliminators.Ref.bound i ∈ refs 1 (expression inv t xs) →
      Eliminators.Ref.bound i ∈ refs 1 t by
    have bad := this (.var 0) mem
    simp [refs] at bad
  clear mem
  induction xs with
  | nil => exact fun _ hit => hit
  | cons j js ih =>
    intro t hit
    have prev := ih (.app (inv.raw j) t) hit
    cases eq : inv.k <;> simp [Inventory.raw,ModuleClassTransitions.command,eq,Form.dataRaw,refs] at prev
    all_goals exact prev

private theorem compute (h : PathTape.Path inv.edges src xs dst) (x t : Raw)
    (first : Forward (environment c.registration) (instantiate [x] 0 t) (state inv.d src)) :
    Forward (environment c.registration) (instantiate [x] 0 (expression inv t xs))
      (state inv.d dst) := by
  induction h generalizing t with
  | nil => exact first
  | @cons e actions stop edge _ ih =>
    apply ih (.app (inv.raw e.label) t)
    have fixed : instantiate [x] 0 (inv.raw e.label) = inv.raw e.label := by
      cases eq : inv.k <;> simp [Inventory.raw,ModuleClassTransitions.command,eq,Form.dataRaw,instantiate]
    rw [instantiate,fixed]
    exact .trans (.app .refl first) (inv.step edge)

-- The supplied typed caller determines the erased function, and the
-- path recovers precisely the same sequence of specialized calls.
structure Valid (inv : Inventory a c) (e : Proof) (f : Raw) : Prop where
  legal : Legal a c 0 true e
  erased : f = erase 0 e
  closed : Scoped 0 f
  forward : Forward (environment c.registration)
    (.app f (state inv.d inv.start)) (state inv.d inv.target)
  path : ∃ js, PathTape.Path inv.edges inv.start js inv.target ∧
    js ≠ [] ∧ js.length ≤ inv.d.ctors.length ∧ e = typed inv js ∧ f = raw inv js

private def outer (c : Certificate a.probe) :=
  PlanTree.outer (c.declarations.map normal) c.registration.header.objects.length

theorem realize (h : PathTape.Path inv.edges inv.start xs inv.target)
    (nonempty : xs ≠ []) (size : xs.length ≤ inv.d.ctors.length) :
    PlanTree.Complete (outer c) (normal c.target) (typed inv xs) ∧
    Valid inv (typed inv xs) (erase 0 (typed inv xs)) ∧
    labels inv (typed inv xs) = some xs := by
  have input : PlanTree.Complete (scope c inv.k) (stateTy inv.k) (.localVar 0) :=
    (PlanTree.port (s:=scope c inv.k) (j:=0) (a:=stateTy inv.k) rfl).1
  obtain ⟨checked,legal⟩ := valid h _ input (.bound (by decide))
  have active : (false || !xs.isEmpty) = true := by simp [nonempty]
  rw [active] at legal
  obtain ⟨erased,back⟩ := syntax_ok h (.localVar 0)
  have eq : erase 0 (typed inv xs) = raw inv xs := congrArg Raw.lam erased
  refine ⟨?_,⟨.lam legal,rfl,eq.symm ▸ closed inv xs,?_,xs,h,nonempty,size,rfl,eq⟩,?_⟩
  · rw [inv.goal]
    exact PlanTree.closeObject checked
  · rw [eq]
    exact .trans .beta (compute h _ (.var 0) .refl)
  · simp [typed,labels,back,peel]

structure Program (a : Assembly) (c : Certificate a.probe) (inv : Inventory a c)
    extends ModuleClassPlan.Program a c where
  valid : ∀ {v}, PlanTree.Pinned v 0 q.tree.slots → Accept q.tree.gates v →
    Valid inv (q.evidence v) (erase 0 (q.evidence v))

abbrev Program.typed (p : Program a c inv) := p.toProgram
def Program.rawF (p : Program a c inv) (v : Values) := erase 0 (p.q.evidence v)

theorem Program.replay (p : Program a c inv) {frame : String} {words cells : List Nat}
    (ready : Record.prepare (p.q.plan frame) words = some cells)
    (ok : Record.check (p.q.plan frame) words = true) :
    Valid inv (p.q.evidence (Record.values cells)) (p.rawF (Record.values cells)) := by
  have bound := (Record.prepare_iff.mp ready).1
  obtain ⟨ys,other,_,accepted⟩ := Record.check_iff.mp ok
  obtain rfl := other.unique bound
  refine p.valid ?_ accepted
  intro j k hit
  rw [Nat.zero_add]
  apply bound.literal
  change (p.q.tree.slots ++ Compare.publicWords frame)[j]? = some (some k)
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

#print axioms realize
#print axioms Program.replay

-- The inverse is exact even before the path tape checks the transition
-- sequence. No type annotation or dictionary argument can be replaced.
private theorem peel_exact {t : Proof} (ok : peel inv t = some xs) (tail : List Nat) :
    body inv (.localVar 0) (xs.reverse ++ tail) = body inv t tail := by
  induction t using peel.induct generalizing xs tail with
  | case1 => cases ok; rfl
  | case2 dom t a b z i x ih =>
    simp [peel,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨rfl,eq⟩,ys,hit,rfl⟩ := ok
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [ih hit,body,← eq]
  | case3 | case4 => rw [peel] at ok <;> first | assumption | contradiction

theorem labels_exact {e : Proof} (ok : labels inv e = some xs) : e = typed inv xs := by
  unfold labels at ok
  split at ok <;> try contradiction
  obtain ⟨ys,read,rfl⟩ := Option.map_eq_some_iff.mp ok
  have same := peel_exact read []
  simp [body] at same
  rw [typed,same]

#print axioms labels_exact

private def assemble (inv : Inventory a c) (b : PathTape.Block)
    (read : ∀ {v}, PlanTree.Pinned v 0 b.slots → Accept b.gates v →
      PathTape.Path inv.edges inv.start (b.choices v) inv.target ∧
      b.choices v ≠ [] ∧ (b.choices v).length ≤ inv.d.ctors.length ∧
      b.inputs (b.choices v) = some (PermutationTape.payload v 0 b.slots))
    (fits : (c.declarations.map normal).all (Ty.fits 0) && (normal c.target).fits 0) :
    Program a c inv :=
  let tree : PlanTree.Block (outer c) (normal c.target) 0 :=
    ⟨b.slots,b.gates,fun v => typed inv (b.choices v),fun e => (labels inv e).bind b.inputs,by
      intro v pins ok
      obtain ⟨path,nonempty,bound,words⟩ := read pins ok
      obtain ⟨checked,_,back⟩ := realize path nonempty bound
      exact ⟨checked,by simp [back,words]⟩⟩
  let q : PlanTree.Program c.registration.header :=
    ⟨c.declarations,c.target,false,c.profile,fits,tree⟩
  have good {v : Values} (pins : PlanTree.Pinned v 0 b.slots) (ok : Accept b.gates v) :
      Valid inv (q.evidence v) (erase 0 (q.evidence v)) := by
    obtain ⟨path,nonempty,bound,_⟩ := read pins ok
    exact (realize path nonempty bound).2.1
  ⟨⟨q,rfl,rfl,rfl,fun pins ok => (good pins ok).legal⟩,good⟩

def compile (a : Assembly) (c : Certificate a.probe) (inv : Inventory a c) :
    Option (Program a c inv) := do
  let ⟨b,built⟩ ← (PathTape.build inv.d.ctors.length inv.start inv.target inv.edges 0).attach
  if fits : (c.declarations.map normal).all (Ty.fits 0) && (normal c.target).fits 0 then
    return assemble inv b (fun pins ok => PathTape.sound built pins ok) fits
  failure

#print axioms compile

theorem compile_ok {p : Program a c inv} (built : compile a c inv = some p) :
    ∃ b, PathTape.build inv.d.ctors.length inv.start inv.target inv.edges 0 = some b ∧
      p.q.tree.slots = b.slots ∧ p.q.tree.gates = b.gates ∧
      ∀ v, p.q.evidence v = typed inv (b.choices v) := by
  unfold compile at built
  obtain ⟨⟨b,hit⟩,_,eq⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at eq
  split at eq <;> try contradiction
  cases eq
  exact ⟨b,hit,rfl,rfl,fun _ => rfl⟩

#print axioms compile_ok

-- Each admitted path has a canonical binary assignment. The public
-- source suffix can be placed after this block without changing it.
theorem complete {p : Program a c inv} (built : compile a c inv = some p)
    (path : PathTape.Path inv.edges inv.start xs inv.target)
    (nonempty : xs ≠ []) (size : xs.length ≤ inv.d.ctors.length) :
    ∃ words cells, p.q.tree.inputs (typed inv xs) = some words ∧
      Record.Binds p.q.tree.slots words cells ∧ (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Compare.Stores v 0 cells → Accept p.q.tree.gates v ∧
        p.q.evidence v = typed inv xs ∧ p.rawF v = raw inv xs := by
  unfold compile at built
  obtain ⟨⟨b,hit⟩,_,eq⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at eq
  split at eq <;> try contradiction
  cases eq
  obtain ⟨words,cells,input,bound,small,present⟩ :=
    PathTape.complete_bits hit path nonempty size
  obtain ⟨_,_,read⟩ := realize path nonempty size
  refine ⟨words,cells,?_,bound,small,?_⟩
  · change (labels inv (typed inv xs)).bind b.inputs = _
    rw [read,Option.bind_some,input]
  · intro v stored
    obtain ⟨accepted,chosen⟩ := present v stored
    refine ⟨accepted,congrArg (typed inv) chosen,?_⟩
    change erase 0 (typed inv (b.choices v)) = raw inv xs
    rw [chosen]
    exact congrArg Raw.lam (syntax_ok path (.localVar 0)).1

#print axioms complete
end No.ModuleClassPath

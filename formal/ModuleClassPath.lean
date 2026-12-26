import ModuleClassPlan
import ModuleClassTransitions
import SyncPath

/- Bounded composition of authorized linear class operations. The tape
   selects one list of labels in evaluation order. Every requested
   observation follows that same list from its own input constructor. -/
namespace No.ModuleClassPath
set_option autoImplicit false
open EventText (objectKey Form)
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads (Legal)
open ModuleClassTransitions (Inventory stateTy scope outer)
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

-- A single call may be written as the specialized head itself. Its
-- method and dictionary have their original slots outside the lambda.
def typed (inv : Inventory a c) (labels : List Nat) (short := false) : Proof :=
  match short, labels with
  | true, [j] => inv.closedHead j
  | _, _ => .lam .one (body inv (.localVar 0) labels)

private def expression (inv : Inventory a c) (t : Raw) : List Nat → Raw
  | [] => t
  | j::js => expression inv (.app (inv.raw j) t) js

def raw (inv : Inventory a c) (labels : List Nat) (short := false) : Raw :=
  match short, labels with
  | true, [j] => inv.raw j
  | _, _ => .lam (expression inv (.var 0) labels)

-- The labels run from the innermost application outwards. The printed
-- chain starts with the outermost application.
theorem raw_fold (inv : Inventory a c) (js : List Nat) (short : Bool) :
    raw inv js short =
      match short,js with
      | true,[j] => inv.raw j
      | _,_ => .lam (js.reverse.foldr (fun j arg => .app (inv.raw j) arg) (.var 0)) := by
  have fold (xs : List Nat) (t : Raw) :
      expression inv t xs = xs.foldl (fun arg j => .app (inv.raw j) arg) t := by
    induction xs generalizing t with
    | nil => rfl
    | cons j ys ih => exact ih _
  unfold raw
  split
  · rfl
  · simp only [List.foldr_reverse,fold]

#print axioms raw_fold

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

def decode (inv : Inventory a c) (e : Proof) : Option (List Nat × Bool) :=
  match e with
  | .app .many _ (.atTy _ _ (.localVar j)) _ =>
    if e = inv.closedHead j then some ([j],true) else none
  | _ => (labels inv e).map (·,false)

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

private theorem singleton (h : PathTape.Path inv.edges src xs dst) (one : xs.length = 1) :
    ∃ e ∈ inv.edges, xs = [e.label] ∧ src = e.src ∧ dst = e.dst := by
  cases h with
  | nil => contradiction
  | @cons e actions t mem tail =>
    have empty : actions = [] := by simpa using one
    subst actions
    have last (i j : Nat) (p : PathTape.Path inv.edges i [] j) : j = i := by cases p; rfl
    exact ⟨e,mem,rfl,rfl,last _ _ tail⟩

-- Every actual path computes, whether or not this particular input
-- was named in the refinement. The bare form uses the very same edge.
theorem path_forward (h : PathTape.Path inv.edges src xs dst) (short : Bool) :
    Forward (environment c.registration) (.app (raw inv xs short) (state inv.d src))
      (state inv.d dst) := by
  have expanded : Forward (environment c.registration)
      (.app (raw inv xs false) (state inv.d src)) (state inv.d dst) :=
    .trans .beta (compute h _ (.var 0) .refl)
  cases short with
  | false => exact expanded
  | true =>
    cases xs with
    | nil => exact expanded
    | cons j js =>
      cases js with
      | cons => exact expanded
      | nil =>
        obtain ⟨e,mem,eq,rfl,rfl⟩ := singleton h rfl
        rw [eq]
        exact inv.step mem

#print axioms path_forward

abbrev Paths (inv : Inventory a c) (js : List Nat) :=
  ∀ p ∈ inv.samples.pairs, PathTape.Path inv.edges p.1 js p.2

-- Typing and reconstruction use only the labels. Nonemptiness of
-- the sample tree justifies each of them against a registered edge.
-- The forward computation below still checks every observation.
private theorem witnessed (h : Paths inv xs) : ∃ i j, PathTape.Path inv.edges i xs j := by
  obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
  exact ⟨_,_,h p mem⟩

-- The supplied typed caller determines the erased function, and the
-- path recovers precisely the same sequence of specialized calls.
structure Valid (inv : Inventory a c) (e : Proof) (f : Raw) : Prop where
  legal : Legal a c 0 true e
  erased : f = erase 0 e
  closed : Scoped 0 f
  forward : ∀ p ∈ inv.samples.pairs, Forward (environment c.registration)
    (.app f (state inv.d p.1)) (state inv.d p.2)
  path : ∃ js short, Paths inv js ∧
    js ≠ [] ∧ js.length ≤ inv.horizon ∧ (short = true → js.length = 1) ∧
    e = typed inv js short ∧ f = raw inv js short

private theorem wrapped (h : Paths inv xs)
    (nonempty : xs ≠ []) (size : xs.length ≤ inv.horizon) :
    PlanTree.Complete (outer c) (normal c.target) (typed inv xs) ∧
    Valid inv (typed inv xs) (erase 0 (typed inv xs)) ∧
    labels inv (typed inv xs) = some xs := by
  obtain ⟨_,_,path⟩ := witnessed h
  have input : PlanTree.Complete (scope c inv.k) (stateTy inv.k) (.localVar 0) :=
    (PlanTree.port (s:=scope c inv.k) (j:=0) (a:=stateTy inv.k) rfl).1
  obtain ⟨checked,legal⟩ := valid path _ input (.bound (by decide))
  have active : (false || !xs.isEmpty) = true := by simp [nonempty]
  rw [active] at legal
  obtain ⟨erased,back⟩ := syntax_ok path (.localVar 0)
  have eq : erase 0 (typed inv xs) = raw inv xs := congrArg Raw.lam erased
  refine ⟨?_,⟨.lam legal,rfl,eq.symm ▸ closed inv xs,?_,xs,false,h,nonempty,size,by simp,rfl,eq⟩,?_⟩
  · rw [inv.goal]
    exact PlanTree.closeObject checked
  · intro p mem
    rw [eq]
    exact path_forward (h p mem) false
  · simp [typed,labels,back,peel]

-- A bare specialization fixes one label even when its edge varies
-- with the input. The dictionary and carrier are fixed by inv.
theorem single_edges {j : Nat} (h : Paths inv [j]) :
    ∀ p ∈ inv.samples.pairs, ∃ edge ∈ inv.edges,
      p.1 = edge.src ∧ p.2 = edge.dst ∧ j = edge.label := by
  intro p mem
  obtain ⟨edge,hit,eq,x,y⟩ := singleton (h p mem) rfl
  exact ⟨edge,hit,x,y,(List.cons.inj eq).1⟩

-- Expose both submitted forms in execution order, retaining the
-- actual typed heads and the full path length for the direct checker.
theorem Valid.forms {e : Proof} {f : Raw} (ok : Valid inv e f) :
    (∃ js, Paths inv js ∧
      0 < js.length ∧ js.length ≤ inv.horizon ∧
      e = .lam .one (js.foldl (fun t j => .app .one (stateTy inv.k) (inv.head j) t)
        (.localVar 0))) ∨
    ∃ j, (∀ p ∈ inv.samples.pairs, ∃ edge ∈ inv.edges,
      p.1 = edge.src ∧ p.2 = edge.dst ∧ j = edge.label) ∧
      e = inv.closedHead j := by
  obtain ⟨js,short,path,nonempty,size,one,rfl,_⟩ := ok.path
  cases short with
  | false =>
    have fold (ys : List Nat) (t : Proof) : body inv t ys =
        ys.foldl (fun u j => .app .one (stateTy inv.k) (inv.head j) u) t := by
      induction ys generalizing t with
      | nil => rfl
      | cons j ys ih => exact ih _
    exact .inl ⟨js,path,List.length_pos_iff.mpr nonempty,size,congrArg (Proof.lam .one) (fold js _)⟩
  | true =>
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (one rfl)
    exact .inr ⟨j,single_edges path,rfl⟩

#print axioms Valid.forms

theorem realize (h : Paths inv xs)
    (nonempty : xs ≠ []) (size : xs.length ≤ inv.horizon)
    (short : Bool) (allowed : short = true → xs.length = 1) :
    PlanTree.Complete (outer c) (normal c.target) (typed inv xs short) ∧
    Valid inv (typed inv xs short) (erase 0 (typed inv xs short)) ∧
    erase 0 (typed inv xs short) = raw inv xs short ∧
    decode inv (typed inv xs short) = some (xs,short) := by
  obtain ⟨_,_,path⟩ := witnessed h
  cases short with
  | false =>
    obtain ⟨checked,valid,back⟩ := wrapped h nonempty size
    exact ⟨checked,valid,congrArg Raw.lam (syntax_ok path (.localVar 0)).1,
      congrArg (Option.map (·,false)) back⟩
  | true =>
    obtain ⟨e,mem,rfl,_,_⟩ := singleton path (allowed rfl)
    obtain ⟨dom,b,shape⟩ := inv.closedShape mem
    have erased : erase 0 (inv.closedHead e.label) = inv.raw e.label := by
      simp [shape,stateTy,erase,Inventory.raw,ModuleClassTransitions.command]
    refine ⟨?_,⟨inv.closedLegal mem,rfl,?_,?_,_,true,h,nonempty,size,allowed,rfl,erased⟩,erased,?_⟩
    · rw [inv.goal]
      exact inv.closedTyped mem
    · change Scoped 0 (erase 0 (inv.closedHead e.label))
      rw [erased]
      cases eq : inv.k <;> simp [Scoped,Inventory.raw,ModuleClassTransitions.command,eq,Form.dataRaw,refs]
    · intro p hit
      change Forward _ (.app (erase 0 (inv.closedHead e.label)) _) _
      rw [erased]
      exact path_forward (h p hit) true
    · change decode inv (inv.closedHead e.label) = _
      simp [shape,decode]

-- Recover the sequence and the form bit directly from a checked
-- caller. Both are independent of the observation at which it is run.
theorem Valid.recovered {e : Proof} {f : Raw} (ok : Valid inv e f) :
    ∃ js short, decode inv e = some (js,short) ∧ Paths inv js ∧ js ≠ [] ∧
      js.length ≤ inv.horizon ∧ f = raw inv js short := by
  obtain ⟨js,short,path,ne,bound,one,rfl,expr⟩ := ok.path
  exact ⟨js,short,(realize path ne bound short one).2.2.2,path,ne,bound,expr⟩

#print axioms Valid.recovered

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
  simp [typed,same]

theorem decode_exact {e : Proof} {short : Bool} (ok : decode inv e = some (xs,short)) :
    e = typed inv xs short ∧ (short = true → xs.length = 1) := by
  unfold decode at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i hit
    cases ok
    exact ⟨hit,fun _ => rfl⟩
  · obtain ⟨_,read,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact ⟨labels_exact read,by simp⟩

#print axioms decode_exact

private def assemble (inv : Inventory a c) (b : PathTape.FormBlock)
    (read : ∀ {v}, PlanTree.Pinned v 0 b.slots → Accept b.gates v →
      Paths inv (b.choices v) ∧
      b.choices v ≠ [] ∧ (b.choices v).length ≤ inv.horizon ∧
      (b.short v = true → (b.choices v).length = 1) ∧
      b.formInputs (b.short v) (b.choices v) = some (PermutationTape.payload v 0 b.slots))
    (fits : (c.declarations.map normal).all (Ty.fits 0) && (normal c.target).fits 0) :
    Program a c inv :=
  let tree : PlanTree.Block (outer c) (normal c.target) 0 :=
    ⟨b.slots,b.gates,fun v => typed inv (b.choices v) (b.short v),
      fun e => (decode inv e).bind (fun pair => b.formInputs pair.2 pair.1),by
      intro v pins ok
      obtain ⟨path,nonempty,bound,shape,words⟩ := read pins ok
      obtain ⟨checked,_,_,back⟩ := realize path nonempty bound _ shape
      exact ⟨checked,by simp [back,words]⟩⟩
  let q : PlanTree.Program c.registration.header :=
    ⟨c.declarations,c.target,false,c.profile,fits,tree⟩
  have good {v : Values} (pins : PlanTree.Pinned v 0 b.slots) (ok : Accept b.gates v) :
      Valid inv (q.evidence v) (erase 0 (q.evidence v)) := by
    obtain ⟨path,nonempty,bound,shape,_⟩ := read pins ok
    exact (realize path nonempty bound _ shape).2.1
  -- Refinement has a separate shortest-path solver.
  ⟨⟨q,fun _ => none,rfl,rfl,rfl,fun pins ok => (good pins ok).legal⟩,good⟩

-- The singleton reader has precisely the previous form block, with
-- the same inputs, gates and addresses for both caller spellings.
theorem single_form {x y : Nat} (one : inv.samples = .leaf x y) :
    SyncPath.buildForm inv.d.ctors.length inv.horizon inv.samples.pairs inv.edges inv.labels 0 =
      PathTape.buildForm inv.d.ctors.length x y inv.edges 0 := by
  rw [inv.single_horizon one,one]
  exact SyncPath.singleton inv.states

#print axioms single_form

def compile (a : Assembly) (c : Certificate a.probe) (inv : Inventory a c) :
    Option (Program a c inv) := do
  let ⟨b,built⟩ ← (SyncPath.buildForm inv.d.ctors.length inv.horizon
    inv.samples.pairs inv.edges inv.labels 0).attach
  if fits : (c.declarations.map normal).all (Ty.fits 0) && (normal c.target).fits 0 then
    return assemble inv b (fun pins ok => SyncPath.soundForm built pins ok) fits
  failure

#print axioms compile

theorem compile_ok {p : Program a c inv} (built : compile a c inv = some p) :
    ∃ b, SyncPath.buildForm inv.d.ctors.length inv.horizon
        inv.samples.pairs inv.edges inv.labels 0 = some b ∧
      p.q.tree.slots = b.slots ∧ p.q.tree.gates = b.gates ∧
      ∀ v, p.q.evidence v = typed inv (b.choices v) (b.short v) := by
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
    (path : Paths inv xs)
    (nonempty : xs ≠ []) (size : xs.length ≤ inv.horizon)
    (short : Bool) (allowed : short = true → xs.length = 1) :
    ∃ words cells, p.q.tree.inputs (typed inv xs short) = some words ∧
      Record.Binds p.q.tree.slots words cells ∧ (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Compare.Stores v 0 cells → Accept p.q.tree.gates v ∧
        p.q.evidence v = typed inv xs short ∧ p.rawF v = raw inv xs short := by
  unfold compile at built
  obtain ⟨⟨b,hit⟩,_,eq⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at eq
  split at eq <;> try contradiction
  cases eq
  obtain ⟨words,cells,input,bound,small,present⟩ :=
    SyncPath.completeForm_bits hit path nonempty size short allowed
  obtain ⟨_,_,eq,read⟩ := realize path nonempty size short allowed
  refine ⟨words,cells,?_,bound,small,?_⟩
  · simp [assemble,read,input]
  · intro v stored
    obtain ⟨accepted,chosen,form⟩ := present v stored
    refine ⟨accepted,?_,?_⟩
    · change typed inv (b.choices v) (b.short v) = _
      rw [chosen,form]
    · change erase 0 (typed inv (b.choices v) (b.short v)) = raw inv xs short
      rw [chosen,form]
      exact eq

#print axioms complete

-- A closed head and its explicit one-argument lambda traverse the same
-- edge, yet the decoder must reconstruct different supplied terms.
theorem distinct {p : Program a c inv} (built : compile a c inv = some p)
    {j : Nat} (path : Paths inv [j]) :
    ∃ bare wrapped, p.q.tree.inputs (typed inv [j] true) = some bare ∧
      p.q.tree.inputs (typed inv [j] false) = some wrapped ∧ bare ≠ wrapped := by
  have bound : [j].length ≤ inv.horizon := inv.positive
  obtain ⟨l,xs,left,leftBound,_,readLeft⟩ := complete built path (by simp) bound true (by simp)
  obtain ⟨r,ys,right,rightBound,_,readRight⟩ := complete built path (by simp) bound false (by simp)
  refine ⟨l,r,left,right,?_⟩
  intro same
  subst r
  obtain rfl := leftBound.unique rightBound
  have stored : Compare.Stores (Record.values xs) 0 xs := by
    apply (Compare.stores_values ..).mpr
    intro i hi
    simp [Record.values,hi]
  have shape := (readLeft _ stored).2.2.symm.trans (readRight _ stored).2.2
  contradiction

#print axioms distinct
end No.ModuleClassPath

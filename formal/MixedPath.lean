import MixedTransitions

/- Synchronized labels form a single linear caller. The input type of
   each application, its hidden carrier and every dictionary come from
   the selected operation. A short form denotes an unshifted bare head. -/
namespace No.MixedPath
set_option autoImplicit false
open EventText.ModuleSource (Source)
open MixedSource (Request)
open ModuleClassDeclarations.Grouped (Certificate)
open MixedTransitions (Inventory scope outer code width Env)
open ModuleClassTransitions (stateTy fuelPerAction)
open ModuleClassPath (erase)
open GroupedActions (Chain Observed Authorized)
open Index (Ty Proof normal)
open Explicit (Raw)
open Eliminators (Scoped Forward)
open PathTape (Path)

variable {src : Source} {q : Request src} {c : Certificate q.assembly}

def body (inv : Inventory q c) (t : Proof) : List Nat → Proof
  | [] => t
  | j::js =>
    let f := inv.table.get j
    body inv (.app .one (stateTy f.dom) f.opened t) js

def expression (inv : Inventory q c) (t : Raw) : List Nat → Raw
  | [] => t
  | j::js => expression inv (.app (inv.table.get j).raw t) js

def typed (inv : Inventory q c) (xs : List Nat) (short : Bool := false) :=
  match short,xs with
  | true,[j] => (inv.table.get j).closed
  | _,_ => Proof.lam .one (body inv (.localVar 0) xs)

def raw (inv : Inventory q c) (xs : List Nat) (short : Bool := false) :=
  match short,xs with
  | true,[j] => (inv.table.get j).raw
  | _,_ => Raw.lam (expression inv (.var 0) xs)

-- The code selects a candidate, but acceptance compares the full
-- annotated term at the original depth, including every hidden slot.
private def peel (inv : Inventory q c) : Proof → Option (List Nat)
  | .localVar 0 => some []
  | .app .one dom f t => do
    let j ← code (width q.assembly) 1 f
    let l := inv.table.get j
    guard (l.id = j ∧ dom = stateTy l.dom ∧ f = l.opened)
    return j :: (← peel inv t)
  | _ => none

def decode (inv : Inventory q c) : Proof → Option (List Nat × Bool)
  | .lam .one t => (peel inv t).map (fun js => (js.reverse,false))
  | f => do
    let j ← code (width q.assembly) 0 f
    let l := inv.table.get j
    guard (l.id = j ∧ f = l.closed)
    return ([j],true)

abbrev Paths (inv : Inventory q c) (xs : List Nat) :=
  ∀ p ∈ inv.points, Path inv.edges p.1 xs p.2

variable {inv : Inventory q c} {xs : List Nat} {i j : Nat}

theorem witnessed (h : Paths inv xs) :
    ∃ i j, inv.space.sortOf i = q.input.atom ∧ inv.space.sortOf j = q.output.atom ∧
      Path inv.edges i xs j := by
  obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
  exact ⟨_,_,(inv.endpoints _ mem).2.2.1,(inv.endpoints _ mem).2.2.2,h _ mem⟩

theorem singleton (h : Path inv.edges i xs j) (one : xs.length = 1) :
    ∃ e ∈ inv.edges, xs = [e.label] ∧ i = e.src ∧ j = e.dst := by
  cases h with
  | nil => contradiction
  | @cons e rest _ hit path =>
    have empty : rest = [] := by simpa using one
    subst rest
    have done {x y} (ok : Path inv.edges x [] y) : y = x := by cases ok; rfl
    exact ⟨_,hit,rfl,rfl,done path⟩

private theorem syntax_ok (h : Path inv.edges i xs j) (t : Proof) :
    erase 1 (body inv t xs) = expression inv (erase 1 t) xs ∧
    peel inv (body inv t xs) = (peel inv t).map (xs.reverse ++ ·) := by
  induction h generalizing t with
  | nil => simp [body,expression]
  | @cons e rest _ hit _ ih =>
    let f := inv.table.get e.label
    have step : peel inv (.app .one (stateTy f.dom) f.opened t) =
        (peel inv t).map (e.label :: ·) := by
      simp [peel,f,(inv.table.get e.label).openAt,inv.named hit,guard]
      cases peel inv t <;> rfl
    obtain ⟨same,back⟩ := ih (.app .one (stateTy f.dom) f.opened t)
    rw [body,expression,same,back,erase,f.same,step]
    simp [Function.comp_def,MixedTransitions.Label.raw,f]

-- Each application uses the declared input sort, at the same
-- footprint as its operand, even when it changes that sort.
private theorem advance (h : Path inv.edges i xs j) (t : Proof)
    (checked : PlanTree.Complete (scope q c) (stateTy (inv.space.sortOf i)) t)
    (chain : Chain q.assembly c q.input.atom (inv.space.sortOf i) t) :
    PlanTree.Complete (scope q c) (stateTy (inv.space.sortOf j)) (body inv t xs) ∧
    Chain q.assembly c q.input.atom (inv.space.sortOf j) (body inv t xs) := by
  induction h generalizing t with
  | nil => exact ⟨checked,chain⟩
  | @cons e rest _ hit _ ih =>
    obtain ⟨_,_,dom,cod⟩ := inv.sorted e hit
    let l := inv.table.get e.label
    rw [dom] at checked chain
    rw [body]
    apply ih
    · rw [cod]
      refine ⟨by simp [Proof.fitsIn,stateTy,Ty.fitsIn,(inv.table.get e.label).body.1,checked.1],?_,?_⟩
      · rw [Index.check]
        exact Bool.and_eq_true_iff.mpr ⟨l.body.2.1,checked.2.1⟩
      · exact UseCount.Cert.seq l.body.2.2 checked.2.2
    · rw [cod]
      exact .step l.inside chain

theorem reduce {n} (pos : 0 < n) (bound : n ≤ inv.horizon) {e : UnitFlow.Edge}
    (hit : e ∈ inv.edges) :
    ClassEvaluation.reduce (Env q) (fuelPerAction (n * q.keys.pairs.length))
      (.app (inv.table.get e.label).raw (inv.space.state e.src)) = some (inv.space.state e.dst) := by
  apply ClassEvaluation.reduce_mono (inv.computed _ hit)
  have positive := Nat.mul_pos pos (List.length_pos_iff.mpr q.keys.pairs_ne_nil)
  obtain ⟨each,work⟩ := ModuleClassTransitions.fuel_budget
    (max inv.edges.length (inv.points.length * inv.horizon))
  refine Nat.le_min.mpr ⟨each,(Nat.le_div_iff_mul_le positive).mpr ?_⟩
  rw [Nat.mul_comm]
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) work
  rw [← inv.mapped,List.length_map,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (Nat.le_max_right ..)

private theorem compute (h : Path inv.edges i xs j) {n} (pos : 0 < n)
    (bound : n ≤ inv.horizon) {x : Raw} {t : Proof}
    (prior : RefineClosed.run (Env q) (fuelPerAction (n * q.keys.pairs.length)) x t =
      some (inv.space.state i)) :
    RefineClosed.run (Env q) (fuelPerAction (n * q.keys.pairs.length)) x (body inv t xs) =
      some (inv.space.state j) := by
  induction h generalizing t with
  | nil => exact prior
  | @cons e rest _ hit _ ih =>
    rw [body]
    apply ih
    rw [RefineClosed.run]
    exact Option.bind_eq_some_iff.mpr ⟨_,prior,by rw [(inv.table.get e.label).same]; exact reduce pos bound hit⟩

private theorem size (t : Proof) : RefineClosed.length (body inv t xs) =
    RefineClosed.length t + xs.length := by
  induction xs generalizing t with
  | nil => simp [body]
  | cons j js ih =>
    rw [body,ih,RefineClosed.length,List.length_cons]
    omega

open Eliminators (Ref refs)

private theorem closed (inv : Inventory q c) (xs : List Nat) :
    Scoped 0 (raw inv xs false) := by
  intro i mem
  suffices ∀ t, Ref.bound i ∈ refs 1 (expression inv t xs) → Ref.bound i ∈ refs 1 t by
    have bad := this (.var 0) mem
    simp [refs] at bad
  clear mem
  induction xs with
  | nil => exact fun _ hit => hit
  | cons j js ih =>
    intro t hit
    have prev := ih (.app (inv.table.get j).raw t) hit
    rcases List.mem_append.mp prev with left|right
    · exact False.elim (Nat.not_lt_zero _ ((inv.table.get j).outside.closed _
        ((Eliminators.refs_step 0 i _).mp left)))
    exact right

structure Valid (inv : Inventory q c) (e : Proof) (f : Raw) : Prop where
  observed : Observed q.assembly c q.input.atom q.output.atom q.keys e
  erased : f = erase 0 e
  closed : Scoped 0 f
  path : ∃ js short, Paths inv js ∧ js ≠ [] ∧ js.length ≤ inv.horizon ∧
    (short = true → js.length = 1) ∧ e = typed inv js short ∧ f = raw inv js short

theorem Valid.legal {e f} (h : Valid inv e f) :
    ModuleGroupedPlan.Legal q.assembly c 0 true e := h.observed.legal

theorem Valid.forward {e f} (h : Valid inv e f) :
    ∀ xy ∈ q.keys.pairs, Forward (Env q) (.app f (.atom xy.1)) (.atom xy.2) := by
  rw [h.erased]
  exact h.observed.forward

structure Program (q : Request src) (c : Certificate q.assembly) (inv : Inventory q c)
    extends ModuleGroupedPlan.Program q.assembly c where
  valid : ∀ {v}, PlanTree.Pinned v 0 q.tree.slots → Accept q.tree.gates v →
    Valid inv (q.evidence v) (erase 0 (q.evidence v))

private theorem wrapped (h : Paths inv xs) (positive : xs ≠ []) (small : xs.length ≤ inv.horizon) :
    PlanTree.Complete (outer c) (normal c.target) (typed inv xs false) ∧
    Valid inv (typed inv xs false) (erase 0 (typed inv xs false)) ∧
    decode inv (typed inv xs false) = some (xs,false) := by
  obtain ⟨i,j,source,target,path⟩ := witnessed h
  have input : PlanTree.Complete (scope q c) (stateTy q.input.atom) (.localVar 0) :=
    (PlanTree.port (s:=scope q c) (j:=0) (a:=stateTy q.input.atom) rfl).1
  obtain ⟨checked,chain⟩ := advance path (.localVar 0)
    (by rw [source]; exact input) (by rw [source]; exact .input)
  rw [target] at checked chain
  obtain ⟨erased,back⟩ := syntax_ok path (.localVar 0)
  have eq : erase 0 (typed inv xs false) = raw inv xs false := congrArg Raw.lam erased
  refine ⟨?_,⟨?_,rfl,eq.symm ▸ closed inv xs,xs,false,h,positive,small,by simp,rfl,eq⟩,?_⟩
  · rw [inv.goal]
    exact PlanTree.closeObject checked
  · have count : RefineClosed.length (body inv (.localVar 0) xs) = xs.length := by
      rw [size]; exact Nat.zero_add _
    have pos := List.length_pos_iff.mpr positive
    refine .chain (count.symm ▸ pos) chain ?_
    simp only [count,GroupedActions.observe,List.all_eq_true,decide_eq_true_eq]
    intro p mem
    rw [← inv.mapped] at mem
    obtain ⟨point,atPoint,rfl⟩ := List.mem_map.mp mem
    exact compute (h point atPoint) pos small (t:=.localVar 0) rfl
  · simp [typed,decode,back,peel]

theorem realize (h : Paths inv xs) (positive : xs ≠ []) (small : xs.length ≤ inv.horizon)
    (short : Bool) (allowed : short = true → xs.length = 1) :
    PlanTree.Complete (outer c) (normal c.target) (typed inv xs short) ∧
    Valid inv (typed inv xs short) (erase 0 (typed inv xs short)) ∧
    decode inv (typed inv xs short) = some (xs,short) := by
  cases short with
  | false => exact wrapped h positive small
  | true =>
    obtain ⟨_,_,start,stop,path⟩ := witnessed h
    obtain ⟨e,mem,rfl,rfl,rfl⟩ := singleton path (allowed rfl)
    let f := inv.table.get e.label
    obtain ⟨_,_,dom,cod⟩ := inv.sorted e mem
    have src : q.input.atom = f.dom := start.symm.trans dom
    have dst : q.output.atom = f.cod := stop.symm.trans cod
    have bare : Authorized q.assembly c 0 q.input.atom q.output.atom f.closed := by
      rw [src,dst]; exact f.outside
    refine ⟨?_,⟨.bare bare ?_,rfl,f.outside.closed,[e.label],true,h,positive,small,by simp,rfl,rfl⟩,?_⟩
    · rw [inv.goal,src,dst]
      exact f.bare
    · simp only [GroupedActions.observe,List.all_eq_true,decide_eq_true_eq]
      intro p hit
      rw [← inv.mapped] at hit
      obtain ⟨u,atU,rfl⟩ := List.mem_map.mp hit
      obtain ⟨edge,inside,lab,first,last⟩ := singleton (h u atU) rfl
      change ClassEvaluation.reduce _ _ (.app f.raw (inv.space.state u.1)) = some (inv.space.state u.2)
      rw [first,last,show f = inv.table.get edge.label by rw [← (List.cons.inj lab).1]]
      exact reduce (by decide : 0 < 1) small inside
    · change decode inv f.closed = _
      have ne (body : Proof) : f.closed ≠ .lam .one body := by
        intro same
        have bad := f.closedAt
        rw [same] at bad
        contradiction
      rw [decode.eq_2 _ _ ne]
      simp [f,(inv.table.get e.label).closedAt,inv.named mem,guard]

def Program.rawF (p : Program q c inv) (v : Values) := erase 0 (p.q.evidence v)

theorem Program.replay (p : Program q c inv) {frame : String} {words cells : List Nat}
    (ready : Record.prepare (p.q.plan frame) words = some cells)
    (pass : Record.check (p.q.plan frame) words = true) :
    Valid inv (p.q.evidence (Record.values cells)) (p.rawF (Record.values cells)) :=
  ModuleClassPlan.replay p.q (G := fun e => Valid inv e (erase 0 e)) p.valid ready pass

private def assemble (inv : Inventory q c) (b : PathTape.FormBlock)
    (read : ∀ {v : Values}, PlanTree.Pinned v 0 b.slots → Accept b.gates v →
      Paths inv (b.choices v) ∧ b.choices v ≠ [] ∧ (b.choices v).length ≤ inv.horizon ∧
      (b.short v = true → (b.choices v).length = 1) ∧
      b.formInputs (b.short v) (b.choices v) = some (PermutationTape.payload v 0 b.slots))
    (fits : (c.declarations.map normal).all (Ty.fits 0) && (normal c.target).fits 0) :
    Program q c inv :=
  let tree : PlanTree.Block (outer c) (normal c.target) 0 :=
    ⟨b.slots,b.gates,fun v => typed inv (b.choices v) (b.short v),
      fun e => (decode inv e).bind (fun pair => b.formInputs pair.2 pair.1),by
      intro v pins ok
      obtain ⟨path,ne,size,one,words⟩ := read pins ok
      obtain ⟨checked,_,back⟩ := realize path ne size _ one
      exact ⟨checked,by simp [back,words]⟩⟩
  let p : PlanTree.Program q.assembly.bundle.header :=
    ⟨c.declarations,c.target,false,c.profile,fits,tree⟩
  have good {v : Values} (pins : PlanTree.Pinned v 0 b.slots) (ok : Accept b.gates v) :
      Valid inv (p.evidence v) (erase 0 (p.evidence v)) := by
    obtain ⟨path,ne,bound,shape,_⟩ := read pins ok
    exact (realize path ne bound _ shape).2.1
  ⟨⟨p,fun _ => none,rfl,rfl,rfl,fun pins ok => (good pins ok).legal⟩,good⟩

def compile (q : Request src) (c : Certificate q.assembly) (inv : Inventory q c) :
    Option (Program q c inv) := do
  let ⟨b,built⟩ ← (SyncPath.buildForm inv.space.n inv.horizon
    inv.points inv.edges inv.table.ids 0).attach
  if fits : (c.declarations.map normal).all (Ty.fits 0) && (normal c.target).fits 0 then
    return assemble inv b (fun pins ok => SyncPath.soundForm built pins ok) fits
  failure

#print axioms realize
#print axioms compile
#print axioms Program.replay

theorem compile_ok {p : Program q c inv} (hit : compile q c inv = some p) :
    ∃ b, SyncPath.buildForm inv.space.n inv.horizon inv.points inv.edges inv.table.ids 0 = some b ∧
      p.q.tree.slots = b.slots ∧ p.q.tree.gates = b.gates ∧
      (∀ v, p.q.evidence v = typed inv (b.choices v) (b.short v)) ∧
      ∀ e, p.q.tree.inputs e = (decode inv e).bind (fun pair => b.formInputs pair.2 pair.1) := by
  unfold compile at hit
  obtain ⟨⟨b,built⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit <;> try contradiction
  cases hit
  exact ⟨b,built,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

theorem typed_erased (h : Paths inv xs) (short : Bool) :
    erase 0 (typed inv xs short) = raw inv xs short := by
  obtain ⟨_,_,_,_,path⟩ := witnessed h
  have long : erase 0 (typed inv xs false) = raw inv xs false :=
    congrArg Raw.lam (syntax_ok path (.localVar 0)).1
  cases short with
  | false => exact long
  | true =>
    cases xs with
    | nil => exact long
    | cons _ rest => cases rest <;> first | rfl | exact long

theorem complete {p : Program q c inv} (built : compile q c inv = some p)
    (path : Paths inv xs) (pos : xs ≠ []) (bound : xs.length ≤ inv.horizon)
    (short : Bool) (allowed : short = true → xs.length = 1) :
    ∃ words cells, p.q.tree.inputs (typed inv xs short) = some words ∧
      Record.Binds p.q.tree.slots words cells ∧ (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Compare.Stores v 0 cells → Accept p.q.tree.gates v ∧
        p.q.evidence v = typed inv xs short ∧ p.rawF v = raw inv xs short := by
  obtain ⟨b,hit,slots,gates,term,input⟩ := compile_ok built
  obtain ⟨words,cells,stored,bind,bits,run⟩ := SyncPath.completeForm_bits hit path pos bound short allowed
  obtain ⟨_,_,back⟩ := realize path pos bound short allowed
  have erased := typed_erased path short
  refine ⟨words,cells,by rw [input,back,Option.bind_some,stored],slots.symm ▸ bind,bits,?_⟩
  intro v placed
  obtain ⟨accept,chosen,flag⟩ := run v placed
  have actual := term v
  rw [chosen,flag] at actual
  exact ⟨gates.symm ▸ accept,actual,(congrArg (erase 0) actual).trans erased⟩

#print axioms compile_ok
#print axioms complete
end No.MixedPath

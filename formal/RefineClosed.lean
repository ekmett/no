import ModuleClassPath
import FoundationSamplesSound

/- A supplied class action can be longer than the shortest positive
   path. Check the actual sequence, without planning a path or listing
   the results of any other calls. -/
namespace No.RefineClosed
set_option autoImplicit false
open EventText
open ModuleClassDeclarations (Certificate)
open RefineSource (Request)
open ModuleClassTransitions (stateTy scope command)
open ModuleClassHeads (Call Legal)
open ModuleClassPath (erase)
open ClassEvaluation (environment)
open Explicit (Raw)
open Index (Proof Ty)
open Eliminators (Forward instantiate)

variable {src : ModuleSource.Source} {q : Request src} {c : Certificate q.assembly.probe}

-- Both the direct checker and the plan projection see the same graph,
-- declaration addresses, actual annotated caller and package argument.
structure Reading (q : Request src) (c : Certificate q.assembly.probe) where
  graph : Graph
  sites : List BodySite
  view : Classes.View c.registration graph sites
  body : Raw

def read (q : Request src) (c : Certificate q.assembly.probe) (dag : String) :
    Option (Reading q c) := do
  let (g,sites) ← Classes.readSamples c.registration q.color q.points dag
  let body ← g.expand 256 g.root
  guard (ModuleClassClosed.visible q.assembly c.registration g sites body)
  let v ← Classes.view c.registration g sites
  guard (body = erase 0 v.checked.caller.term)
  return ⟨g,sites,v,body⟩

def Reading.Valid (r : Reading q c) (dag : String) :=
  Classes.readSamples c.registration q.color q.points dag = some (r.graph,r.sites) ∧
  Classes.view c.registration r.graph r.sites = some r.view ∧
  r.graph.expand 256 r.graph.root = some r.body ∧
  ModuleClassClosed.Scoped q.assembly c.registration r.graph r.sites r.body ∧
  r.body = erase 0 r.view.checked.caller.term

theorem read_iff {dag : String} {r : Reading q c} :
    read q c dag = some r ↔ r.Valid dag := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,guard]
  constructor
  · rintro ⟨⟨g,sites⟩,rows,body,expanded,_,inScope,v,view,_,eq,ok⟩
    cases Option.some.inj ok
    exact ⟨rows,view,expanded,ModuleClassClosed.visible_iff.mp (by simpa using inScope),
      by simpa using eq⟩
  · rintro ⟨rows,view,expanded,inScope,eq⟩
    exact ⟨(r.graph,r.sites),rows,r.body,expanded,(),by simp [ModuleClassClosed.visible_iff.mpr inScope],
      r.view,view,(),by simp [eq],rfl⟩

theorem graph_iff {dag : String} {g : Graph} :
    (read q c dag).map Reading.graph = some g ↔
      ∃ sites v f, (Reading.mk (q:=q) (c:=c) g sites v f).Valid dag := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨g,sites,v,f⟩,ok,rfl⟩
    exact ⟨sites,v,f,read_iff.mp ok⟩
  · rintro ⟨sites,v,f,ok⟩
    exact ⟨_,read_iff.mpr ok,rfl⟩

-- Read the exact head at its actual depth. The dictionary and
-- method slots are shifted under a lambda and unshifted outside it.
def specialized (n k m d : Nat) (dom b : Ty) : Proof :=
  .app .many dom (.atTy b (stateTy k) (.localVar (n+m))) (.localVar (n+d))

def Authorized (q : Request src) (c : Certificate q.assembly.probe) (n : Nat) (f : Proof) : Prop :=
  ∃ m d dom b, f = specialized n q.atom m d dom b ∧ Call q.assembly c m q.atom d

variable {n : Nat} {f : Proof}

theorem Authorized.legal (ok : Authorized q c n f) : Legal q.assembly c n true f := by
  obtain ⟨_,_,_,_,rfl,hit⟩ := ok
  exact .call hit

theorem Authorized.erased (ok : Authorized q c n f) :
    ∃ m d, Call q.assembly c m q.atom d ∧ erase n f = command q.atom d m := by
  obtain ⟨m,d,_,_,rfl,hit⟩ := ok
  exact ⟨m,d,hit,by simp [erase,specialized,stateTy,command]⟩

private def authorize (q : Request src) (c : Certificate q.assembly.probe)
    (inv : ModuleClassHeads.Inventory q.assembly c) (s : PlanTree.Scope) :
    (f : Proof) → Option (PLift (Authorized q c s.objects.length f))
  | .app .many dom (.atTy b arg (.localVar i)) (.localVar j) => do
    let f := Proof.app .many dom (.atTy b arg (.localVar i)) (.localVar j)
    let n := s.objects.length
    let k := q.atom
    let m := i-n
    let d := j-n
    let h ← ModuleClassHeads.dispatch inv s k m
    if ok : f = specialized n k m d dom b ∧ h.term = f ∧
        h.ty = .arr .one (stateTy k) (stateTy k) then
      have call : Call q.assembly c m k d := by
        have legal := h.legal
        rw [ok.2.1,ok.1] at legal
        exact legal.calls (.call rfl rfl)
      return ⟨m,d,dom,b,ok.1,call⟩
    failure
  | _ => none

-- Check the shape and all dictionary references of this one caller
-- before running it on any of the supplied inputs.
inductive Chain (q : Request src) (c : Certificate q.assembly.probe) : Proof → Prop where
  | input : Chain q c (.localVar 0)
  | step {f t : Proof} : Authorized q c 1 f → Chain q c t →
      Chain q c (.app .one (stateTy q.atom) f t)

variable {t : Proof}

theorem Chain.legal (r : Chain q c t) :
    Legal q.assembly c 1 (ModuleClassHeads.active t) t := by
  induction r with
  | input => exact .bound (by decide)
  | step auth _ ih =>
    rw [ModuleClassHeads.active,auth.legal.isActive]
    exact .app auth.legal ih

private def recognize (q : Request src) (c : Certificate q.assembly.probe)
    (inv : ModuleClassHeads.Inventory q.assembly c) :
    (t : Proof) → Option (PLift (Chain q c t))
  | .localVar 0 => some ⟨.input⟩
  | .app .one ty f t => do
    if ok : ty = stateTy q.atom then
      let auth ← authorize q c inv (scope c q.atom) f
      let previous ← recognize q c inv t
      return ⟨by rw [ok]; exact .step auth.down previous.down⟩
    failure
  | _ => none

def length : Proof → Nat
  | .app .one _ _ t => length t + 1
  | _ => 0

-- A chain runs inside out. Every occurrence receives the same allowance,
-- counting each action at each input, including repeated observations.
def run (p : Eliminators.Prefix) (fuel : Nat) (x : Raw) : Proof → Option Raw
  | .localVar 0 => some x
  | .app .one _ f t => do
    let u ← run p fuel x t
    ClassEvaluation.reduce p fuel (.app (erase 1 f) u)
  | _ => none

theorem Chain.forward {x : Nat} {y : Raw} {fuel : Nat} (r : Chain q c t)
    (result : run (environment c.registration) fuel (.atom x) t = some y) :
    Forward (environment c.registration) (.app (.lam (erase 1 t)) (.atom x)) y := by
  apply Forward.trans .beta
  induction r generalizing y with
  | input =>
    obtain rfl := Option.some.inj result
    exact .refl
  | @step f t auth _ ih =>
    obtain ⟨u,prior,moved⟩ := Option.bind_eq_some_iff.mp result
    have fixed : instantiate [.atom x] 0 (erase 1 f) = erase 1 f := by
      obtain ⟨m,d,_,eq⟩ := auth.erased
      rw [eq]
      cases h : q.atom <;> simp [command,Form.dataRaw,instantiate]
    rw [erase,instantiate,fixed]
    exact .trans (.app .refl (ih prior)) (ClassEvaluation.forward moved)

open ModuleClassTransitions (fuelPerAction)

def observe (q : Request src) (n : Nat) (apply : Nat → Raw → Option Raw) : Bool :=
  let points := q.keys.pairs
  let fuel := fuelPerAction (n * points.length)
  points.all fun xy => decide (apply fuel (.atom xy.1) = some (.atom xy.2))

theorem observe_iff {apply : Nat → Raw → Option Raw} :
    observe q n apply = true ↔
      ∀ xy ∈ q.keys.pairs, apply (fuelPerAction (n * q.keys.pairs.length))
        (.atom xy.1) = some (.atom xy.2) := by
  simp [observe,List.all_eq_true]

theorem budget {apply : Nat → Raw → Option Raw} (ok : observe q n apply) :
    ∃ fuel, fuel ≤ 256 ∧ (n * q.keys.pairs.length) * fuel ≤ 16384 ∧
      ∀ xy ∈ q.keys.pairs, apply fuel (.atom xy.1) = some (.atom xy.2) := by
  obtain ⟨limit,total⟩ := ModuleClassTransitions.fuel_budget (n * q.keys.pairs.length)
  exact ⟨_,limit,total,observe_iff.mp ok⟩

-- The typed term fixes the action at every leaf. Only the closed
-- input and comparison result vary between runs.
inductive Witness (q : Request src) (c : Certificate q.assembly.probe) : Proof → Prop where
  | chain {t : Proof} : 0 < length t → Chain q c t →
      observe q (length t) (fun fuel x => run (environment c.registration) fuel x t) →
      Witness q c (.lam .one t)
  | bare {f : Proof} : Authorized q c 0 f →
      observe q 1 (fun fuel x =>
        ClassEvaluation.reduce (environment c.registration) fuel (.app (erase 0 f) x)) →
      Witness q c f

private def evaluate (q : Request src) (c : Certificate q.assembly.probe) (e : Proof) :
    Option (PLift (Witness q c e)) := do
  let inv ← ModuleClassHeads.inventory q.assembly c
  let p := environment c.registration
  match e with
  | .lam .one t =>
    let n := length t
    if pos : 0 < n then
      let shape ← recognize q c inv t
      if ok : observe q n (fun fuel x => run p fuel x t) then
        return ⟨.chain pos shape.down ok⟩
    failure
  | f =>
    let auth ← authorize q c inv (ModuleClassTransitions.outer c) f
    if ok : observe q 1 (fun fuel x => ClassEvaluation.reduce p fuel (.app (erase 0 f) x)) then
      return ⟨.bare auth.down ok⟩
    failure

def checkRequest (q : Request src) (dag : String) : Option Unit := do
  let c ← ModuleClassDeclarations.prepare q.assembly.probe
  let r ← read q c dag
  let _ ← evaluate q c r.view.checked.caller.term
  some ()

def check (src : ModuleSource.Source) (dag : String) : Bool :=
  ((RefineSource.read src).bind (checkRequest · dag)).isSome

theorem witness {dag : String} (ok : check src dag = true) :
    ∃ (q : Request src) (c : Certificate q.assembly.probe) (r : Reading q c),
      RefineSource.read src = some q ∧ ModuleClassDeclarations.prepare q.assembly.probe = some c ∧
      r.Valid dag ∧ Witness q c r.view.checked.caller.term := by
  obtain ⟨_,yes⟩ := Option.isSome_iff_exists.mp ok
  simp only [checkRequest,Option.bind_eq_bind,Option.bind_eq_some_iff] at yes
  obtain ⟨q,parsed,c,prepared,r,opened,good,_,_⟩ := yes
  exact ⟨q,c,r,parsed,prepared,read_iff.mp opened,good.down⟩

theorem Witness.legal {e : Proof} (ok : Witness q c e) : Legal q.assembly c 0 true e := by
  cases ok with
  | bare auth _ => exact auth.legal
  | chain pos steps _ =>
    cases steps with
    | input => simp [length] at pos
    | step auth previous => exact .lam (.app auth.legal previous.legal)

theorem Witness.forward {e : Proof} (ok : Witness q c e) :
    ∀ xy ∈ q.keys.pairs, Forward (environment c.registration)
      (.app (erase 0 e) (.atom xy.1)) (.atom xy.2) := by
  intro xy mem
  cases ok with
  | bare _ moved =>
    obtain ⟨_,_,_,each⟩ := budget moved
    exact ClassEvaluation.forward (each xy mem)
  | chain _ steps moved =>
    obtain ⟨_,_,_,each⟩ := budget moved
    exact steps.forward (each xy mem)

#print axioms Chain.forward
#print axioms observe_iff
#print axioms budget
#print axioms graph_iff
#print axioms read_iff
#print axioms Witness.forward
#print axioms Witness.legal
#print axioms witness

-- Retain each introduction chosen in the actual package and relate
-- every comparison to the same caller and resource check.
theorem Reading.introduction {dag : String} {r : Reading q c} (valid : r.Valid dag)
    (ok : Witness q c r.view.checked.caller.term) :
    Classes.SamplesAt c.registration q.color q.points dag r.graph r.sites r.body ∧
    ∃ (p : Classes.FoundationRows) (i : q.points.Intro),
      Classes.foundationGraph c.registration dag = some (p,r.graph,r.sites) ∧
      p.samplesAt (Classes.foundationKeys c.registration) q.color r.body r.graph i ∧
      Foundation.Samples.CorrectIntro (s := q.keys) i (Classes.foundationKeys c.registration)
        (environment c.registration) q.data.family.id r.body ∧
      Usage.run (i.flow (Classes.foundationKeys c.registration) r.view.checked.caller.flow)
        [] = some [] := by
  obtain ⟨_,expanded,p,read,footer,sites,i,packed⟩ := Classes.samples_read valid.1
  cases Option.some.inj (expanded.symm.trans valid.2.2.1)
  have moved := ok.forward
  rw [← valid.2.2.2.2] at moved
  have correct := Foundation.Samples.Intro.observable q.keys i
    (a := q.data.family.id) packed.selected.1 moved
  have usage := (Index.verifiedIn r.view.checked.verified).2
  exact ⟨⟨p,read,footer,sites,i,packed⟩,p,i,read,packed,correct,
    (congrFun (correct.usage _ usage) []).trans usage⟩

theorem checked {dag : String} (ok : check src dag = true) :
    ∃ (q : Request src) (c : Certificate q.assembly.probe) (r : Reading q c),
      RefineSource.read src = some q ∧ ModuleClassDeclarations.prepare q.assembly.probe = some c ∧
      r.Valid dag ∧ Classes.SamplesAt c.registration q.color q.points dag r.graph r.sites r.body ∧
      Witness q c r.view.checked.caller.term ∧ Legal q.assembly c 0 true r.view.checked.caller.term ∧
      Usage.run r.view.checked.caller.flow [] = some [] ∧
      (∀ xy ∈ q.keys.pairs, Forward (environment c.registration)
        (.app r.body (.atom xy.1)) (.atom xy.2)) ∧
      Foundation.Samples.Realizes q.keys (Classes.foundationKeys c.registration)
        (environment c.registration) q.data.family.id r.body := by
  obtain ⟨q,c,r,parsed,prepared,valid,yes⟩ := witness ok
  obtain ⟨shape,_,_,_,_,correct,_⟩ := Reading.introduction valid yes
  exact ⟨q,c,r,parsed,prepared,valid,shape,yes,yes.legal,
    (Index.verifiedIn r.view.checked.verified).2,correct.original.computed,correct.original⟩

#print axioms Reading.introduction
#print axioms Authorized.erased
#print axioms checked

open ModuleClassTransitions (Inventory state outer)
variable {inv : Inventory q.assembly c} {i : ModuleClassHeads.Inventory q.assembly c}

private theorem dispatched {s : PlanTree.Scope} {m d : Nat}
    (shape : ∃ dom b, f = specialized s.objects.length q.atom m d dom b)
    (hit : ∃ h, ModuleClassHeads.dispatch i s q.atom m = some h ∧ h.term = f ∧
      h.ty = .arr .one (stateTy q.atom) (stateTy q.atom)) :
    (authorize q c i s f).isSome ∧ erase s.objects.length f = command q.atom d m := by
  obtain ⟨dom,b,rfl⟩ := shape
  obtain ⟨h,found,eq,ty⟩ := hit
  constructor
  · simp [specialized,authorize,found,eq,ty]
  · simp [specialized,erase,stateTy,command]

private theorem observed {apply : Nat → Raw → Option Raw}
    (built : ModuleClassTransitions.build q c inv.policy = some inv)
    (each : ∀ p ∈ inv.samples.pairs, apply (fuelPerAction (n * inv.samples.pairs.length))
      (state inv.d p.1) = some (state inv.d p.2)) :
    observe q n apply = true := by
  obtain ⟨_,data,samples⟩ := ModuleClassTransitions.build_ok built
  apply observe_iff.mpr
  unfold Request.keys
  rw [Foundation.Samples.pairs_map,List.length_map,← data,← samples]
  intro xy mem
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
  exact each p hit

private theorem evaluated_lam (seen : ModuleClassHeads.inventory q.assembly c = some i)
    (pos : 0 < length t)
    (head : (recognize q c i t).isSome)
    (all : observe q (length t) (fun fuel x => run (environment c.registration) fuel x t)) :
    (evaluate q c (.lam .one t)).isSome := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp head
  simp [evaluate,seen,pos,hit,all]

private theorem evaluated_bare {m d : Nat}
    (seen : ModuleClassHeads.inventory q.assembly c = some i)
    (shape : ∃ dom b, f = specialized 0 q.atom m d dom b)
    (head : (authorize q c i (outer c) f).isSome)
    (all : observe q 1 (fun fuel x =>
      ClassEvaluation.reduce (environment c.registration) fuel (.app (erase 0 f) x))) :
    (evaluate q c f).isSome := by
  obtain ⟨dom,b,rfl⟩ := shape
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp head
  unfold specialized at hit all ⊢
  simp only [evaluate,seen,Option.bind_eq_bind,Option.bind_some,hit,dif_pos all]
  rfl

-- Each path gives the same typed caller. Follow the execution order
-- of its labels and carry the direct evaluation's budget unchanged.
private theorem run_path {u v : Nat} {js : List Nat} {x : Raw}
    (path : PathTape.Path inv.edges u js v)
    (built : ModuleClassTransitions.build q c inv.policy = some inv)
    (seen : ModuleClassHeads.inventory q.assembly c = some i)
    (pos : 0 < n) (size : n ≤ inv.horizon)
    (known : (recognize q c i t).isSome)
    (prior : run (environment c.registration) (fuelPerAction (n * inv.samples.pairs.length))
      x t = some (state inv.d u)) :
    let body := js.foldl (fun x j => Proof.app .one (stateTy inv.k) (inv.head j) x) t
    length body = length t + js.length ∧ (recognize q c i body).isSome ∧
      run (environment c.registration) (fuelPerAction (n * inv.samples.pairs.length))
        x body = some (state inv.d v) := by
  induction path generalizing t with
  | nil => exact ⟨rfl,known,prior⟩
  | @cons e rest stop hit _ ih =>
    have atom := (ModuleClassTransitions.build_ok built).1
    have ready := inv.dispatch built seen hit
    obtain ⟨dom,b,shape⟩ := inv.shape hit
    have step := inv.reduce hit pos size
    unfold Inventory.raw at step
    rw [atom] at ready shape step
    obtain ⟨auth,raw⟩ := dispatched (q:=q) (s:=scope c q.atom)
      (m:=e.label) (d:=inv.dict) ⟨dom,b,shape⟩ ready
    change erase 1 (inv.head e.label) = _ at raw
    let next := Proof.app .one (stateTy inv.k) (inv.head e.label) t
    have accepted : (recognize q c i next).isSome := by
      obtain ⟨_,term⟩ := Option.isSome_iff_exists.mp known
      obtain ⟨_,head⟩ := Option.isSome_iff_exists.mp auth
      simp [next,recognize,atom,head,term]
    have moved : run (environment c.registration) (fuelPerAction (n * inv.samples.pairs.length))
        x next = some (state inv.d e.dst) := by
      simp [next,run,prior,raw,step]
    obtain ⟨len,more,done⟩ := ih accepted moved
    exact ⟨by simpa [next,length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len,more,done⟩

theorem evaluates {e : Proof} {f : Raw}
    (built : ModuleClassTransitions.build q c inv.policy = some inv)
    (valid : ModuleClassPath.Valid inv e f) :
    (evaluate q c e).isSome := by
  obtain ⟨i,seen⟩ : ∃ i, ModuleClassHeads.inventory q.assembly c = some i := ⟨_,rfl⟩
  obtain ⟨one,mem⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
  rcases valid.forms with ⟨js,paths,pos,size,rfl⟩ | ⟨j,edges,rfl⟩
  · have check (p) (hit : p ∈ inv.samples.pairs) :=
      run_path (paths p hit) built seen pos size (t:=.localVar 0) (x:=state inv.d p.1)
        (by simp [recognize]) (by simp [run])
    obtain ⟨len,auth,_⟩ := check one mem
    simp only [length,Nat.zero_add] at len
    apply evaluated_lam seen _ auth
    · rw [len]
      exact observed built fun p h => (check p h).2.2
    · rwa [len]
  · obtain ⟨edge,hit,_,_,rfl⟩ := edges one mem
    have atom := (ModuleClassTransitions.build_ok built).1
    have ready := inv.closedDispatch built seen hit
    obtain ⟨dom,b,shape⟩ := inv.closedShape hit
    rw [atom] at ready shape
    have form : ∃ dom b, inv.closedHead edge.label = specialized 0 q.atom edge.label inv.dict dom b :=
      ⟨dom,b,by simpa [specialized] using shape⟩
    obtain ⟨auth,raw⟩ := dispatched (q:=q) (s:=outer c) form ready
    apply evaluated_bare seen form auth
    change erase 0 (inv.closedHead edge.label) = _ at raw
    have same : erase 0 (inv.closedHead edge.label) = inv.raw edge.label := by
      simpa [Inventory.raw,atom] using raw
    apply observed built
    intro p h
    obtain ⟨e,used,fromEdge,toEdge,label⟩ := edges p h
    rw [same,fromEdge,toEdge,label]
    exact inv.reduce used (Nat.zero_lt_succ 0) inv.positive

-- The submitted graph already passed the shared reader and was
-- projected to this exact caller. Replay it without consulting a plan.
theorem accepts {dag : String} {r : Reading q c}
    (parsed : RefineSource.read src = some q)
    (prepared : ModuleClassDeclarations.prepare q.assembly.probe = some c)
    (built : ModuleClassTransitions.build q c inv.policy = some inv)
    (valid : r.Valid dag)
    (path : ModuleClassPath.Valid inv r.view.checked.caller.term r.body) :
    check src dag = true := by
  obtain ⟨proof,hit⟩ := Option.isSome_iff_exists.mp (evaluates built path)
  simp [check,parsed,checkRequest,prepared,read_iff.mpr valid,hit]

#print axioms evaluates
#print axioms accepts
end No.RefineClosed

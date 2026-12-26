import ModuleClassPath
import FoundationClass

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
  let (g,sites) ← Classes.readFoundation c.registration q.color q.x q.y dag
  let body ← g.expand 256 g.root
  guard (ModuleClassClosed.visible q.assembly c.registration g sites body)
  let v ← Classes.view c.registration g sites
  guard (body = erase 0 v.checked.caller.term)
  return ⟨g,sites,v,body⟩

def Reading.Valid (r : Reading q c) (dag : String) :=
  Classes.readFoundation c.registration q.color q.x q.y dag = some (r.graph,r.sites) ∧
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

inductive Runs (q : Request src) (c : Certificate q.assembly.probe) :
    Proof → Raw → Prop where
  | input : Runs q c (.localVar 0) q.x
  | step {f t : Proof} {u v : Raw} :
      Authorized q c 1 f →
      Runs q c t u →
      Forward (environment c.registration) (.app (erase 1 f) u) v →
      Runs q c (.app .one (stateTy q.atom) f t) v

variable {t : Proof} {result : Raw}

theorem Runs.forward (r : Runs q c t result) :
    Forward (environment c.registration) (.app (.lam (erase 1 t)) q.x) result := by
  apply Forward.trans .beta
  induction r with
  | input => exact .refl
  | @step f t u v auth _ moved ih =>
    have fixed : instantiate [q.x] 0 (erase 1 f) = erase 1 f := by
      obtain ⟨m,d,_,eq⟩ := auth.erased
      rw [eq]
      cases h : q.atom <;> simp [command,Form.dataRaw,instantiate]
    rw [erase,instantiate,fixed]
    exact .trans (.app .refl ih) moved

theorem Runs.legal (r : Runs q c t result) :
    Legal q.assembly c 1 (ModuleClassHeads.active t) t := by
  induction r with
  | input => exact .bound (by decide)
  | step auth _ _ ih =>
    rw [ModuleClassHeads.active,auth.legal.isActive]
    exact .app auth.legal ih

private def run (q : Request src) (c : Certificate q.assembly.probe)
    (inv : ModuleClassHeads.Inventory q.assembly c) (fuel : Nat) :
    (t : Proof) → Option {v : Raw // Runs q c t v}
  | .localVar 0 => some ⟨q.x,.input⟩
  | .app .one ty f t => do
    if ok : ty = stateTy q.atom then
      let auth ← authorize q c inv (scope c q.atom) f
      let ⟨u,previous⟩ ← run q c inv fuel t
      let ⟨v,moved⟩ ← (ClassEvaluation.reduce (environment c.registration) fuel
        (.app (erase 1 f) u)).attach
      return ⟨v,by rw [ok]; exact .step auth.down previous (ClassEvaluation.forward moved)⟩
    failure
  | _ => none

def length : Proof → Nat
  | .app .one _ _ t => length t + 1
  | _ => 0

inductive Witness (q : Request src) (c : Certificate q.assembly.probe) : Proof → Prop where
  | chain {t : Proof} : 0 < length t → Runs q c t q.y → Witness q c (.lam .one t)
  | bare {f : Proof} : Authorized q c 0 f →
      Forward (environment c.registration) (.app (erase 0 f) q.x) q.y → Witness q c f

-- A bare head is evaluated directly, without introducing a lambda.
private def evaluate (q : Request src) (c : Certificate q.assembly.probe) (e : Proof) :
    Option (PLift (Witness q c e)) := do
  let inv ← ModuleClassHeads.inventory q.assembly c
  match e with
  | .lam .one t =>
    let n := length t
    if pos : 0 < n then
      let ⟨v,done⟩ ← run q c inv (ModuleClassTransitions.fuelPerAction n) t
      if ok : v = q.y then return ⟨.chain pos (ok ▸ done)⟩
    failure
  | f =>
    let auth ← authorize q c inv (ModuleClassTransitions.outer c) f
    let ⟨v,moved⟩ ← (ClassEvaluation.reduce (environment c.registration)
      (ModuleClassTransitions.fuelPerAction 1) (.app (erase 0 f) q.x)).attach
    if ok : v = q.y then
      return ⟨.bare auth.down (ClassEvaluation.forward (moved.trans (congrArg some ok)))⟩
    failure

def check (src : ModuleSource.Source) (dag : String) : Bool := (do
  let q ← RefineSource.read src
  let c ← ModuleClassDeclarations.prepare q.assembly.probe
  let r ← read q c dag
  let _ ← evaluate q c r.view.checked.caller.term
  some () : Option Unit).isSome

theorem witness {dag : String} (ok : check src dag = true) :
    ∃ (q : Request src) (c : Certificate q.assembly.probe) (r : Reading q c),
      RefineSource.read src = some q ∧ ModuleClassDeclarations.prepare q.assembly.probe = some c ∧
      r.Valid dag ∧ Witness q c r.view.checked.caller.term := by
  obtain ⟨_,yes⟩ := Option.isSome_iff_exists.mp ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at yes
  obtain ⟨q,parsed,c,prepared,r,opened,good,_,_⟩ := yes
  exact ⟨q,c,r,parsed,prepared,read_iff.mp opened,good.down⟩

theorem Witness.legal {e : Proof} (ok : Witness q c e) : Legal q.assembly c 0 true e := by
  cases ok with
  | bare auth _ => exact auth.legal
  | chain pos steps =>
    generalize q.y = out at steps
    cases steps with
    | input => simp [length] at pos
    | step auth previous _ => exact .lam (.app auth.legal previous.legal)

theorem Witness.forward {e : Proof} (ok : Witness q c e) :
    Forward (environment c.registration) (.app (erase 0 e) q.x) q.y := by
  cases ok with
  | bare _ moved => exact moved
  | chain _ steps => exact steps.forward

-- The submitted rows determine the actual introductions. Relate that
-- exact term and its usage to the same checked function and endpoints.
theorem Reading.introduction {dag : String} {r : Reading q c} (valid : r.Valid dag)
    (ok : Witness q c r.view.checked.caller.term) :
    Classes.FoundationAt c.registration q.color q.x q.y dag r.graph r.sites r.body ∧
    ∃ p, Classes.foundationGraph c.registration dag = some (p,r.graph,r.sites) ∧
      p.packedAt (Classes.foundationKeys c.registration) q.color q.x q.y r.body r.graph ∧
      Foundation.CorrectIntro p.intro (Classes.foundationKeys c.registration)
        (environment c.registration) q.data.family.id (objectKey (q.data.first+q.input))
        (objectKey (q.data.first+q.output)) r.body ∧
      Usage.run (p.intro.flow (Classes.foundationKeys c.registration) r.view.checked.caller.flow)
        [] = some [] := by
  obtain ⟨_,expanded,p,read,footer,sites,packed⟩ := Classes.foundation_read valid.1
  cases Option.some.inj (expanded.symm.trans valid.2.2.1)
  have moved := ok.forward
  rw [← valid.2.2.2.2] at moved
  have correct := p.intro.observable (a := q.data.family.id) packed.selected.1 moved
  have usage := (Index.verifiedIn r.view.checked.verified).2
  exact ⟨⟨p,read,footer,sites,packed⟩,p,read,packed,correct,
    (congrFun (correct.usage _ usage) []).trans usage⟩

theorem checked {dag : String} (ok : check src dag = true) :
    ∃ (q : Request src) (c : Certificate q.assembly.probe) (r : Reading q c),
      RefineSource.read src = some q ∧ ModuleClassDeclarations.prepare q.assembly.probe = some c ∧
      r.Valid dag ∧ Classes.FoundationAt c.registration q.color q.x q.y dag r.graph r.sites r.body ∧
      Witness q c r.view.checked.caller.term ∧ Legal q.assembly c 0 true r.view.checked.caller.term ∧
      Usage.run r.view.checked.caller.flow [] = some [] ∧
      Forward (environment c.registration) (.app r.body q.x) q.y ∧
      Foundation.Realizes (Classes.foundationKeys c.registration)
        (environment c.registration) q.color q.x q.y r.body := by
  obtain ⟨q,c,r,parsed,prepared,valid,yes⟩ := witness ok
  obtain ⟨shape,_,_,_,correct,_⟩ := Reading.introduction valid yes
  refine ⟨q,c,r,parsed,prepared,valid,shape,yes,yes.legal,
    (Index.verifiedIn r.view.checked.verified).2,?_,?_⟩
  · rw [valid.2.2.2.2]
    exact yes.forward
  obtain ⟨_,_,_,_,_,_,color,_⟩ := q.origin
  rw [color]
  exact correct.original

#print axioms Reading.introduction
#print axioms Authorized.erased

#print axioms graph_iff
#print axioms read_iff
#print axioms Witness.forward
#print axioms Witness.legal
#print axioms checked

open ModuleClassTransitions (Inventory state outer fuelPerAction)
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

private theorem run_app {fuel : Nat} {u v : Raw}
    (prior : (run q c i fuel t).map Subtype.val = some u)
    (head : (authorize q c i (scope c q.atom) f).isSome)
    (step : ClassEvaluation.reduce (environment c.registration) fuel (.app (erase 1 f) u) = some v) :
    (run q c i fuel (.app .one (stateTy q.atom) f t)).map Subtype.val = some v := by
  obtain ⟨⟨_,ok⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp prior
  obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp head
  simp [run,read,hit,step]

private theorem evaluated_lam {t : Proof} (seen : ModuleClassHeads.inventory q.assembly c = some i)
    (pos : 0 < length t)
    (result : (run q c i (fuelPerAction (length t)) t).map Subtype.val = some q.y) :
    (evaluate q c (.lam .one t)).isSome := by
  obtain ⟨⟨u,ok⟩,hit,eq⟩ := Option.map_eq_some_iff.mp result
  change u = q.y at eq
  subst u
  simp [evaluate,seen,pos,hit]

private theorem evaluated_bare {m d : Nat}
    (seen : ModuleClassHeads.inventory q.assembly c = some i)
    (shape : ∃ dom b, f = specialized 0 q.atom m d dom b)
    (head : (authorize q c i (outer c) f).isSome)
    (step : ClassEvaluation.reduce (environment c.registration) (fuelPerAction 1)
      (.app (erase 0 f) q.x) = some q.y) :
    (evaluate q c f).isSome := by
  obtain ⟨dom,b,rfl⟩ := shape
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp head
  unfold specialized at hit step ⊢
  simp only [evaluate,seen,Option.bind_eq_bind,Option.bind_some,hit]
  rw [Option.attach_eq_some _ ⟨q.y,step⟩]
  simp

-- Keep fuel fixed for the whole path. The checker evaluates the
-- innermost argument first, just as the path consumes its first edge.
private theorem run_path {u v : Nat} {js : List Nat} {n : Nat}
    (path : PathTape.Path inv.edges u js v)
    (built : ModuleClassTransitions.build q c = some inv)
    (seen : ModuleClassHeads.inventory q.assembly c = some i)
    (pos : 0 < n) (size : n ≤ inv.d.ctors.length)
    (prior : (run q c i (fuelPerAction n) t).map Subtype.val = some (state inv.d u)) :
    let body := js.foldl (fun x j => Proof.app .one (stateTy inv.k) (inv.head j) x) t
    length body = length t + js.length ∧
      (run q c i (fuelPerAction n) body).map Subtype.val = some (state inv.d v) := by
  induction path generalizing t with
  | nil => exact ⟨rfl,prior⟩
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
    rw [← raw] at step
    have next := run_app prior auth step
    rw [← atom] at next
    obtain ⟨len,done⟩ := ih next
    exact ⟨by simpa [length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len,done⟩

theorem evaluates {e : Proof} {f : Raw}
    (built : ModuleClassTransitions.build q c = some inv)
    (valid : ModuleClassPath.Valid inv e f) :
    (evaluate q c e).isSome := by
  obtain ⟨atom,data,start,stop⟩ := ModuleClassTransitions.build_ok built
  have first : q.x = state inv.d inv.start := by rw [data,start]; rfl
  have last : q.y = state inv.d inv.target := by rw [data,stop]; rfl
  obtain ⟨i,seen⟩ : ∃ i, ModuleClassHeads.inventory q.assembly c = some i := ⟨_,rfl⟩
  rcases valid.forms with ⟨js,path,pos,size,rfl⟩ | ⟨edge,hit,fromEdge,toEdge,rfl⟩
  · have prior : (run q c i (fuelPerAction js.length) (.localVar 0)).map Subtype.val =
        some (state inv.d inv.start) := by simp [run,first]
    obtain ⟨len,done⟩ := run_path path built seen pos size prior
    simp only [length,Nat.zero_add] at len
    apply evaluated_lam seen
    · rwa [len]
    · rwa [len,last]
  · have ready := inv.closedDispatch built seen hit
    obtain ⟨dom,b,shape⟩ := inv.closedShape hit
    rw [atom] at ready shape
    have form : ∃ dom b, inv.closedHead edge.label = specialized 0 q.atom edge.label inv.dict dom b :=
      ⟨dom,b,by simpa [specialized] using shape⟩
    obtain ⟨auth,raw⟩ := dispatched (q:=q) (s:=outer c) form ready
    apply evaluated_bare seen form auth
    change erase 0 (inv.closedHead edge.label) = _ at raw
    have size : 1 ≤ inv.d.ctors.length := Nat.lt_of_le_of_lt (Nat.zero_le _) inv.first
    have step := inv.reduce hit (Nat.zero_lt_succ 0) size
    unfold Inventory.raw at step
    rw [atom] at step
    rw [raw,first,last,fromEdge,toEdge]
    exact step

-- The submitted graph already passed the shared reader and was
-- projected to this exact caller. Replay it without consulting a plan.
theorem accepts {dag : String} {r : Reading q c}
    (parsed : RefineSource.read src = some q)
    (prepared : ModuleClassDeclarations.prepare q.assembly.probe = some c)
    (built : ModuleClassTransitions.build q c = some inv)
    (valid : r.Valid dag)
    (path : ModuleClassPath.Valid inv r.view.checked.caller.term r.body) :
    check src dag = true := by
  obtain ⟨proof,hit⟩ := Option.isSome_iff_exists.mp (evaluates built path)
  simp [check,parsed,prepared,read_iff.mpr valid,hit]

#print axioms evaluates
#print axioms accepts
end No.RefineClosed

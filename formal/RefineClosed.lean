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
end No.RefineClosed

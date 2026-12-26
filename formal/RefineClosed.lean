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

-- Exact typed grammar of the witness under its one linear argument.
-- Each step includes both hidden operands and the public dictionary.
private def head (k m d : Nat) (dom b : Ty) : Proof :=
  .app .many dom (.atTy b (stateTy k) (.localVar (1+m))) (.localVar (1+d))

inductive Runs (q : Request src) (c : Certificate q.assembly.probe) :
    Proof → Raw → Prop where
  | input : Runs q c (.localVar 0) q.x
  | step {m d : Nat} {dom b : Ty} {t : Proof} {u v : Raw} :
      Call q.assembly c m q.atom d →
      Runs q c t u →
      Forward (environment c.registration) (.app (command q.atom d m) u) v →
      Runs q c (.app .one (stateTy q.atom) (head q.atom m d dom b) t) v

variable {t : Proof} {result : Raw}

theorem Runs.forward (r : Runs q c t result) :
    Forward (environment c.registration) (.app (.lam (erase 1 t)) q.x) result := by
  apply Forward.trans .beta
  induction r with
  | input => exact .refl
  | @step m d dom b t u v call _ moved ih =>
    have raw : erase 1 (head q.atom m d dom b) = command q.atom d m := by
      simp [erase,head,stateTy,command]
    have fixed : instantiate [q.x] 0 (command q.atom d m) = command q.atom d m := by
      cases eq : q.atom <;> simp [command,Form.dataRaw,instantiate]
    rw [erase,instantiate,raw,fixed]
    exact .trans (.app .refl ih) moved

theorem Runs.legal (r : Runs q c t result) :
    Legal q.assembly c 1 (ModuleClassHeads.active t) t := by
  induction r with
  | input => exact .bound (by decide)
  | step call _ _ ih => exact .app (.call call) ih

-- Check precisely the requested head. Its annotation and dictionary
-- must agree with the direct provider chosen by source lookup.
private def run (q : Request src) (c : Certificate q.assembly.probe)
    (inv : ModuleClassHeads.Inventory q.assembly c) (fuel : Nat) :
    (t : Proof) → Option {v : Raw // Runs q c t v}
  | .localVar 0 => some ⟨q.x,.input⟩
  | .app .one ty (.app .many dom (.atTy b arg (.localVar i)) (.localVar j)) t => do
    let f := Proof.app .many dom (.atTy b arg (.localVar i)) (.localVar j)
    let k := q.atom
    let m := i-1
    let d := j-1
    let h ← ModuleClassHeads.dispatch inv (scope c k) k m
    if ok : ty = stateTy k ∧ f = head k m d dom b ∧ h.term = f ∧
        h.ty = .arr .one (stateTy k) (stateTy k) then
      have call : Call q.assembly c m k d := by
        have legal : Legal q.assembly c 1 h.active h.term := h.legal
        rw [ok.2.2.1,ok.2.1] at legal
        exact legal.calls (.call rfl rfl)
      let ⟨u,previous⟩ ← run q c inv fuel t
      let ⟨v,moved⟩ ← (ClassEvaluation.reduce (environment c.registration) fuel
        (.app (command k d m) u)).attach
      return ⟨v,by
        change Runs q c (.app .one ty f t) v
        rw [ok.1,ok.2.1]
        exact .step call previous (ClassEvaluation.forward moved)⟩
    failure
  | _ => none

def length : Proof → Nat
  | .app .one _ _ t => length t + 1
  | _ => 0

def Witness (q : Request src) (c : Certificate q.assembly.probe) (e : Proof) :=
  ∃ t, e = .lam .one t ∧ 0 < length t ∧ Runs q c t q.y

private def evaluate (q : Request src) (c : Certificate q.assembly.probe) :
    (e : Proof) → Option (PLift (Witness q c e))
  | .lam .one t => do
    let inv ← ModuleClassHeads.inventory q.assembly c
    let n := length t
    if pos : 0 < n then
      let ⟨v,done⟩ ← run q c inv (ModuleClassTransitions.fuelPerAction n) t
      if ok : v = q.y then return ⟨t,rfl,pos,ok ▸ done⟩
    failure
  | _ => none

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
  obtain ⟨t,rfl,pos,steps⟩ := ok
  generalize q.y = out at steps
  cases steps with
  | input => simp [length] at pos
  | step call previous moved => exact .lam (.app (.call call) previous.legal)

theorem Witness.forward {e : Proof} (ok : Witness q c e) :
    Forward (environment c.registration) (.app (erase 0 e) q.x) q.y := by
  obtain ⟨t,rfl,_,steps⟩ := ok
  exact steps.forward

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
  obtain ⟨f,expanded,shape⟩ := Classes.foundation_read valid.1
  cases Option.some.inj (expanded.symm.trans valid.2.2.1)
  have closed : Eliminators.Scoped 0 r.body := by
    intro i mem
    obtain ⟨_,_,eq,_⟩ := valid.2.2.2.1 _ mem
    contradiction
  have moved := yes.forward
  rw [← valid.2.2.2.2] at moved
  refine ⟨q,c,r,parsed,prepared,valid,shape,yes,yes.legal,
    (Index.verifiedIn r.view.checked.verified).2,moved,?_⟩
  obtain ⟨_,_,_,_,_,_,color,_⟩ := q.origin
  rw [color]
  exact Foundation.observable closed moved

#print axioms graph_iff
#print axioms read_iff
#print axioms Witness.forward
#print axioms Witness.legal
#print axioms checked
end No.RefineClosed

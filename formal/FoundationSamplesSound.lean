import FoundationSamples
import FoundationClass

/- The same live function is applied at every leaf. Pairing affects
   only the erased proof and its additive target. -/
namespace No.Foundation.Samples
set_option autoImplicit false
open Explicit (Raw)
open Usage (Flow run)
open Eliminators (Forward Prefix Scoped apps lift instantiate refs)
open EventText.Classes (Registration foundationKeys)
open ClassEvaluation (environment)

def continuationAt (s : Samples Raw) (k : Keys) (a b : Raw) : Raw :=
  .pi .one (.pi .one a b) (.pi .zero (.app (s.predicate k b) (.var 0)) (.var 2))

def churchTyAt (s : Samples Raw) (k : Keys) (a b : Raw) : Raw :=
  .pi .zero .universe (.pi .one (s.continuationAt k a b) (.var 1))

def continuation (s : Samples Raw) (k : Keys) (a : Raw) : Raw :=
  .pi .one (action a) (.pi .zero (.app (s.predicate k a) (.var 0)) (.var 2))

def churchTy (s : Samples Raw) (k : Keys) (a : Raw) : Raw :=
  .pi .zero .universe (.pi .one (s.continuation k a) (.var 1))

namespace Intro
variable {s : Samples Raw} (i : Intro s)

def proofTy (k : Keys) (a : Raw) : Raw :=
  foldProof (fun y b => (Foundation.Intro.mk false b).proofTy k a y) .both s i.choices

def proofFlow : Flow :=
  foldProof (fun _ b => (Foundation.Intro.mk false b).proofFlow) .alt s i.choices

def flow (k : Keys) (v : Flow) : Flow :=
  if i.church then .bind (.seq (.seq (.read 0) v) (.erased i.proofFlow))
  else Quotient.applied (packTy k) [.skip,.skip,v,i.proofFlow]

def observeAt (k : Keys) (a b f x : Raw) : Raw :=
  apps (i.termAt k a b f).1 [.pi .one a b,.lam (.lam (.var 1)),x]

def observe (k : Keys) (a f x : Raw) : Raw :=
  apps (i.term k a f).1 [action a,.lam (.lam (.var 1)),x]

@[simp] theorem single_proofTy (x y : Raw) (i : Foundation.Intro) (k : Keys) (a : Raw) :
    (single x y i).proofTy k a = i.proofTy k a y := rfl

@[simp] theorem single_flow (x y : Raw) (i : Foundation.Intro) (k : Keys) (v : Flow) :
    (single x y i).flow k v = i.flow k v := rfl

@[simp] theorem single_observe (x y : Raw) (i : Foundation.Intro) (k : Keys) (a f : Raw) :
    (single x y i).observe k a f x = i.observe k a x y f := rfl

end Intro

theorem predicate_closed (s : Samples Nat) (k : Keys) (a : Nat) :
    Scoped 0 ((s.map Raw.atom).predicate k (.atom a)) := by
  induction s with
  | leaf => simp [predicate,map,body,equal,apps,Scoped,refs]
  | both l r ih il =>
    simp [predicate,map,body,Scoped,refs,forall_and] at *
    exact ⟨ih,il⟩

theorem Intro.proof_closed {s : Samples Nat} (i : Intro (s.map Raw.atom)) (k : Keys) (a : Nat) :
    Scoped 0 (i.proof k (.atom a)) := by
  induction s with
  | leaf x y =>
    obtain ⟨church,b⟩ := i
    change Bool at b
    cases b <;> simp [Intro.proof,map,foldProof,Foundation.Intro.proof,witness,apps,Scoped,refs]
  | both l r ih il =>
    obtain ⟨church,b⟩ := i
    have left := ih ⟨church,b.1⟩
    have right := il ⟨church,b.2⟩
    simp [Intro.proof,map,foldProof,Scoped,refs,forall_and] at *
    exact ⟨left,right⟩

-- The same f, carrier and declaration environment occur in every
-- conjunct. A single leaf recovers the original semantics.
def Realizes (s : Samples Nat) (k : Keys) (base : Prefix) (a : Nat) (f : Raw) : Prop :=
  ∀ xy ∈ s.pairs, Foundation.Realizes k base (.atom a) (.atom xy.1) (.atom xy.2) f

variable {s : Samples Nat} {k : Keys} {p : Prefix} {a b : Nat} {f : Raw}

theorem both_iff {l r : Samples Nat} :
    Realizes (.both l r) k p a f ↔ Realizes l k p a f ∧ Realizes r k p a f :=
  List.forall_mem_append

theorem leaf_iff {x y : Nat} :
    Realizes (.leaf x y) k p a f ↔
      Foundation.Realizes k p (.atom a) (.atom x) (.atom y) f := by
  simp [Realizes,pairs]

private theorem common (h : Realizes s k p a f) :
    Scoped 0 f ∧ Installed k (extend k p) := by
  obtain ⟨xy,mem⟩ := List.exists_mem_of_ne_nil _ s.pairs_ne_nil
  exact ⟨(h xy mem).closed,(h xy mem).installed⟩

theorem Realizes.closed (h : Realizes s k p a f) : Scoped 0 f := (common h).1
theorem Realizes.installed (h : Realizes s k p a f) : Installed k (extend k p) := (common h).2
theorem Realizes.computed (h : Realizes s k p a f) :
    ∀ xy ∈ s.pairs, Forward p (.app f (.atom xy.1)) (.atom xy.2) :=
  fun xy hit => (h xy hit).computed

theorem Realizes.extended (h : Realizes s k p a f) :
    ∀ xy ∈ s.pairs, Forward (extend k p) (.app f (.atom xy.1)) (.atom xy.2) :=
  fun xy hit => (h xy hit).extended

-- This certificate relates the same payload to all the observations.
-- Typing the payload at the linear arrow is a separate premise of the
-- typing theorem. Only the output atom indexes the equality evidence.
structure CorrectIntroAt {s : Samples Nat} (i : Intro (s.map Raw.atom)) (k : Keys)
    (base : Prefix) (a b : Nat) (f : Raw) : Prop where
  computed : ∀ xy ∈ s.pairs, Forward base (.app f (.atom xy.1)) (.atom xy.2)
  uncaptured : lift 2 0 f = f
  goalType : Forward (extend k base) ((s.map Raw.atom).goalAt k (.atom a) (.atom b)).1
    ((s.map Raw.atom).churchTyAt k (.atom a) (.atom b))
  obligation : Forward (extend k base) (.app ((s.map Raw.atom).predicate k (.atom b)) f)
    (i.proofTy k (.atom b))
  projected : ∀ xy ∈ s.pairs, Forward (extend k base)
    (i.observeAt k (.atom a) (.atom b) f (.atom xy.1)) (.atom xy.2)
  usage : ∀ v, run v [] = some [] → run (i.flow k v) = run v

structure CorrectIntro {s : Samples Nat} (i : Intro (s.map Raw.atom)) (k : Keys)
    (base : Prefix) (a : Nat) (f : Raw) : Prop where
  original : Realizes s k base a f
  uncaptured : lift 2 0 f = f
  goalType : Forward (extend k base) ((s.map Raw.atom).goal k (.atom a)).1
    ((s.map Raw.atom).churchTy k (.atom a))
  obligation : Forward (extend k base) (.app ((s.map Raw.atom).predicate k (.atom a)) f)
    (i.proofTy k (.atom a))
  projected : ∀ xy ∈ s.pairs, Forward (extend k base)
    (i.observe k (.atom a) f (.atom xy.1)) (.atom xy.2)
  usage : ∀ v, run v [] = some [] → run (i.flow k v) = run v

theorem CorrectIntro.at_same {i : Intro (s.map Raw.atom)} (h : CorrectIntro i k p a f) :
    CorrectIntroAt (s := s) i k p a a f :=
  ⟨h.original.computed,h.uncaptured,h.goalType,h.obligation,h.projected,h.usage⟩

#print axioms CorrectIntro.at_same
#print axioms predicate_closed
#print axioms Intro.proof_closed

namespace Intro
theorem proof_usage {s : Samples Raw} (i : Intro s) (env : Usage.Env) :
    run i.proofFlow env = some env := by
  induction s with
  | leaf x y =>
    obtain ⟨tag,b⟩ := i
    change Bool at b
    cases b <;> rfl
  | both l r ih il =>
    obtain ⟨tag,b⟩ := i
    change run (.alt (Intro.mk (s := l) tag b.1).proofFlow
      (Intro.mk (s := r) tag b.2).proofFlow) env = _
    simp [run,ih,il]

theorem usage {s : Samples Raw} (i : Intro s) (k : Keys) (v : Flow) (closed : run v [] = some []) :
    run (i.flow k v) = run v := by
  unfold flow
  split
  · simpa [Foundation.Intro.flow,run] using
      (Foundation.Intro.mk true true).usage k v closed
  exact preserves k _ _ _ _

end Intro

private theorem substitute (s : Samples Nat) (k : Keys) (a : Nat) (f : Raw) :
    instantiate [f] 0 ((s.map Raw.atom).body k (.atom a) (.var 0)) =
      (s.map Raw.atom).body k (.atom a) f := by
  induction s <;> simp [map,body,instantiate,equal,apps,Eliminators.read, *]

private theorem all_obligations (installed : Installed k p)
    (steps : ∀ xy ∈ s.pairs, Forward p (.app f (.atom xy.1)) (.atom xy.2))
    (i : Intro (s.map Raw.atom)) :
    Forward p ((s.map Raw.atom).body k (.atom b) f) (i.proofTy k (.atom b)) := by
  induction s with
  | leaf x y =>
    obtain ⟨tag,choice⟩ := i
    change Bool at choice
    have step : Forward p (equal k (.atom b) (.app f (.atom x)) (.atom y))
        (equal k (.atom b) (.atom y) (.atom y)) :=
      .app (.app .refl (steps (x,y) List.mem_cons_self)) .refl
    cases choice
    · exact step
    · exact .trans step (expose_eq installed b y y)
  | both l r ih il =>
    obtain ⟨tag,choice⟩ := i
    obtain ⟨left,right⟩ := List.forall_mem_append.mp steps
    exact .both (ih left ⟨tag,choice.1⟩) (il right ⟨tag,choice.2⟩)

private theorem exposeAt (installed : Installed k p) :
    Forward p ((s.map Raw.atom).goalAt k (.atom a) (.atom b)).1
      ((s.map Raw.atom).churchTyAt k (.atom a) (.atom b)) := by
  let pred := (s.map Raw.atom).predicate k (.atom b)
  let args := [Raw.pi .one (.atom a) (.atom b),pred]
  have moved := applyDefinition (p := p) (key := k.refine) args
    (.pi .zero .universe (.pi .one
      (.pi .one (.var 2) (.pi .zero (.app (.var 2) (.var 0)) (.var 2))) (.var 1)))
    (installed .refine)
  have fixed : lift 2 0 pred = pred := Eliminators.lift_fixed (predicate_closed s k b).no_bound
  simpa [args,instantiate,Eliminators.read,fixed,lift] using moved

theorem Realizes.expose (h : Realizes s k p a f) :
    Forward (extend k p) ((s.map Raw.atom).goal k (.atom a)).1
      ((s.map Raw.atom).churchTy k (.atom a)) :=
  exposeAt (s := s) (a := a) (b := a) h.installed

theorem Intro.openedAt {points : Samples Raw} (i : Intro points) (installed : Installed k p)
    (a b f result cont : Raw) :
    Forward p (apps (i.termAt k a b f).1 [result,cont]) (apps cont [f,i.proof k b]) := by
  unfold termAt
  split
  · have red := betaTwo p result cont (.app (.app (.var 0) (lift 2 0 f))
      (lift 2 0 (i.proof k b)))
    have cancel (z : Raw) : instantiate [cont,result] 0 (lift 2 0 z) = z := by
      simpa [← Eliminators.serial_parallel []] using Eliminators.cancel_lift [cont,result] [] 0 z
    simpa [apps,instantiate,Eliminators.read,cancel] using red
  · let args := [Raw.pi .one a b,points.predicate k b,f,i.proof k b,result,cont]
    have red := applyDefinition (p := p) (key := k.pack) args
      (.app (.app (.var 0) (.var 3)) (.var 2)) (installed .pack)
    simpa [apps,args,instantiate,Eliminators.read] using red

theorem Intro.opened {points : Samples Raw} (i : Intro points) (installed : Installed k p)
    (a f b cont : Raw) :
    Forward p (apps (i.term k a f).1 [b,cont]) (apps cont [f,i.proof k a]) :=
  i.openedAt installed a a f b cont

theorem correctAt (i : Intro (s.map Raw.atom)) (installed : Installed k (extend k p))
    (closed : Scoped 0 f)
    (computed : ∀ xy ∈ s.pairs, Forward p (.app f (.atom xy.1)) (.atom xy.2))
    (extended : ∀ xy ∈ s.pairs, Forward (extend k p) (.app f (.atom xy.1)) (.atom xy.2)) :
    CorrectIntroAt (s := s) i k p a b f := by
  refine ⟨computed,Eliminators.lift_fixed closed.no_bound,exposeAt installed,?_,?_,i.usage k⟩
  · apply Forward.trans .beta
    rw [substitute]
    exact all_obligations installed extended i
  · intro xy hit
    have exposed := i.openedAt installed (.atom a) (.atom b) f
      (.pi .one (.atom a) (.atom b)) (.lam (.lam (.var 1)))
    have take : Forward (extend k p)
        (apps (.lam (.lam (.var 1))) [f,i.proof k (.atom b)]) f := by
      simpa [instantiate,Eliminators.read] using betaTwo (extend k p) f (i.proof k (.atom b)) (.var 1)
    exact .trans (.app (.trans exposed take) .refl) (extended _ hit)

theorem Realizes.intro (h : Realizes s k p a f) (i : Intro (s.map Raw.atom)) :
    CorrectIntro i k p a f := by
  have c := correctAt (a := a) (b := a) i h.installed h.closed h.computed h.extended
  exact ⟨h,c.uncaptured,c.goalType,c.obligation,c.projected,c.usage⟩

#print axioms Intro.openedAt
#print axioms correctAt

theorem observable (s : Samples Nat) {r : Registration} {a : Nat} {f : Raw}
    (closed : Scoped 0 f)
    (computed : ∀ xy ∈ s.pairs, Forward (environment r) (.app f (.atom xy.1)) (.atom xy.2)) :
    Realizes s (foundationKeys r) (environment r) a f :=
  fun xy hit => Foundation.observable closed (computed xy hit)

theorem Intro.observable (s : Samples Nat) (i : Intro (s.map Raw.atom))
    {r : Registration} {a : Nat} {f : Raw}
    (closed : Scoped 0 f)
    (computed : ∀ xy ∈ s.pairs, Forward (environment r) (.app f (.atom xy.1)) (.atom xy.2)) :
    CorrectIntro i (foundationKeys r) (environment r) a f :=
  (Samples.observable s closed computed).intro i

#print axioms Intro.proof_usage
#print axioms Intro.opened
#print axioms Realizes.intro
#print axioms Intro.observable

-- The package quantifies over result types and consumes the payload
-- once. Exactly one grade-zero binder contains the whole conjunction.
theorem CorrectIntro.domains {i : Intro (s.map Raw.atom)} (h : CorrectIntro i k p a f) :
    let carrier := Raw.atom a
    let pred := (s.map Raw.atom).predicate k carrier
    let args := [action carrier,pred]
    Quotient.domain (packTy k) args = some (.one,action carrier) ∧
    Quotient.domain (packTy k) (args ++ [f]) = some (.zero,.app pred f) ∧
    Quotient.result (packTy k) (args ++ [f,i.proof k carrier]) =
      ((s.map Raw.atom).goal k carrier).1 ∧
    Forward (extend k p) (.app pred f) (i.proofTy k carrier) := by
  refine ⟨rfl,?_,?_,h.obligation⟩
  · simp [Quotient.domain,packTy,Eliminators.telescope,instantiate,Eliminators.read]
  · simp [Quotient.result,packTy,goal,refined,Eliminators.telescope,instantiate,Eliminators.read,apps]

#print axioms both_iff
#print axioms leaf_iff
#print axioms CorrectIntro.domains

-- A fully explicit package is a common source for all written choices.
-- Only the package and the equalities reduce. The payload does not.
def witnesses (s : Samples Raw) (k : Keys) (a : Raw) : Raw :=
  match s with
  | .leaf _ y => witness k a y
  | .both l r => .pair (l.witnesses k a) (r.witnesses k a)

def packaged (s : Samples Raw) (k : Keys) (a f : Raw) : Inspected :=
  (apps (.atom k.pack) [action a,s.predicate k a,f,s.witnesses k a],["arrow"])

@[simp] theorem leaf_packaged (k : Keys) (a x y f : Raw) :
    (leaf x y).packaged k a f = Foundation.packaged k a x y f := rfl

theorem Intro.expand_proof {points : Samples Raw} (i : Intro points) (installed : Installed k p)
    (a : Raw) : Forward p (points.witnesses k a) (i.proof k a) := by
  induction points with
  | leaf x y => exact (Foundation.Intro.mk false i.choices).expand_proof installed a y
  | both l r ih il => exact .pair (ih ⟨i.church,i.choices.1⟩) (il ⟨i.church,i.choices.2⟩)

theorem Intro.expand {points : Samples Raw} (i : Intro points) (installed : Installed k p)
    (a f : Raw) : Forward p (points.packaged k a f).1 (i.term k a f).1 := by
  apply Forward.trans (Forward.app
    (Forward.refl (a := apps (.atom k.pack) [action a,points.predicate k a,f]))
    (i.expand_proof installed a))
  unfold term
  split
  · let args := [action a,points.predicate k a,f,i.proof k a]
    exact applyDefinition (p := p) (key := k.pack) args
      (.lam (.lam (.app (.app (.var 0) (.var 3)) (.var 2)))) (installed .pack)
  exact .refl

theorem CorrectIntro.expansion {i : Intro (s.map Raw.atom)} (h : CorrectIntro i k p a f) :
    Forward (extend k p) ((s.map Raw.atom).packaged k (.atom a) f).1
      (i.term k (.atom a) f).1 :=
  i.expand h.original.installed _ _

#print axioms Intro.expand
#print axioms CorrectIntro.expansion
end No.Foundation.Samples

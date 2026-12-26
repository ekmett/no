import Foundation
import RawFormation

/- Compute in a prefix containing the checked definitions. The erased
   obligation is validated by actual directed reduction of the same
   payload supplied to pack. No equality or quotient axiom is installed. -/
namespace No.Foundation
open Explicit (Raw)
open Eliminators
open Usage (Flow run)
set_option autoImplicit false

def extend (k : Keys) (p : Prefix) : Prefix :=
  { p with body := fun i =>
      if i = k.eq then some (decl k .eq).2.1 else
      if i = k.refl then some reflBody else
      if i = k.refine then some refineBody else
      if i = k.pack then some packBody else p.body i }

def Installed (k : Keys) (p : Prefix) :=
  ∀ op, p.body (k.key op) = some (decl k op).2.1

private def lams : Nat → Raw → Raw
  | 0,b => b
  | n+1,b => .lam (lams n b)

private theorem subst_lams (x b : Raw) (n d : Nat) :
    instantiate [x] d (lams n b) = lams n (instantiate [x] (d+n) b) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [lams,instantiate,ih,show d+1+n = d+(n+1) by omega]

private theorem under {p : Prefix} {f g : Raw} (h : Forward p f g) (xs : List Raw) :
    Forward p (apps f xs) (apps g xs) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons x xs ih => exact ih (.app h .refl)

private theorem reduce (p : Prefix) (xs : List Raw) (b : Raw) :
    Forward p (apps (lams xs.length b) xs) (instantiate xs.reverse 0 b) := by
  induction xs generalizing b with
  | nil => rw [List.reverse_nil,← serial_parallel]; exact .refl
  | cons x xs ih =>
    change Forward p (apps (.app (.lam (lams xs.length b)) x) xs) _
    apply Forward.trans (under .beta xs)
    rw [subst_lams,List.reverse_cons]
    have tail := ih (instantiate [x] (0+xs.reverse.length) b)
    rw [instantiate_last] at tail
    simpa using tail

-- Unfold a checked definition at a concrete list of operands.
-- Substitution keeps the most recent argument at mixed index zero.
theorem applyDefinition {p : Prefix} {key : Nat} (args : List Raw) (body : Raw)
    (hit : p.body key = some (lams args.length body)) :
    Forward p (apps (.atom key) args) (instantiate args.reverse 0 body) :=
  .trans (under (.delta hit) args) (reduce p args body)

theorem betaTwo (p : Prefix) (x y b : Raw) :
    Forward p (apps (.lam (.lam b)) [x,y]) (instantiate [y,x] 0 b) :=
  reduce p [x,y] b

#print axioms applyDefinition

abbrev formed := Signature.formed

def family (s : Signature) : Raw → Raw → Bool
  | .pi q a b,.lam t => family {s with locals := (q,a) :: s.locals} b t
  | .universe,t => decide (formed s t = some .object)
  | _,_ => false

def initial : Signature := ⟨⟨id,fun _ => none,fun _ => none,none⟩,fun _ => none,[],0⟩

theorem formation (k : Keys) :
    (∀ op : Op, op = .eq ∨ op = .refine →
      formed initial (decl k op).1.1 = some .kind ∧
      family initial (decl k op).1.1 (decl k op).2.1 = true) := by
  rintro op (rfl | rfl) <;>
    simp [formed,Signature.formed,family,Signature.shape,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      Signature.push,initial,decl,refineBody,refineTy,Quotient.expected,Kernel.classify,
      aliases,apps,Spine.ty,instantiate,Eliminators.read,lift]

#print axioms formation

def prior (k : Keys) (op : Op) : Signature :=
  { initial with globals := fun i => if i = k.key op then some (decl k op).1.1 else none }

theorem products (k : Keys) :
    formed (prior k .eq) (reflTy k) = some .object ∧
    formed (prior k .refine) (packTy k) = some .object := by
  simp [prior,formed,Signature.formed,Signature.shape,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
    Signature.push,initial,decl,Keys.key,reflTy,packTy,refineTy,Quotient.expected,Kernel.classify,
    aliases,equal,refined,apps,Spine.ty,instantiate,Eliminators.read,lift]

#print axioms products

-- In each introduction, the only referenced family is already
-- installed with its exact type and transparent body.
def introSig (k : Keys) (op : Op) : Signature :=
  { prior k op with fuel := 1, env :=
    ⟨id,fun i => if i = k.key op then some (decl k op).2.1 else none,fun _ => none,none⟩ }

theorem introductions (k : Keys) :
    (∃ u, (introSig k .eq).check (reflTy k) reflBody = some u ∧ run u [] = some []) ∧
    (∃ u, (introSig k .refine).check (packTy k) packBody = some u ∧ run u [] = some []) := by
  constructor
  · refine ⟨.bind (.read 0),?_,rfl⟩
    simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      introSig,prior,initial,Keys.key,decl,reflTy,reflBody,equal,
      Quotient.expected,aliases,expose,spine,apps,contract,Spine.ty,instantiate,Eliminators.read,lift,
      Quantitative.lookup,Quantitative.scope]
  · refine ⟨.bind (.bind (.seq (.seq (.read 0) (.read 1)) (.erased .blocked))),?_,rfl⟩
    simp [Signature.check,Signature.infer,Signature.push,Signature.fit,Signature.agrees,
      introSig,prior,initial,Keys.key,decl,refineBody,packTy,packBody,refined,
      aliases,expose,spine,apps,contract,Spine.ty,instantiate,Eliminators.read,lift,
      Quantitative.lookup,Quantitative.scope,Quantitative.arg,Quantitative.linear]

#print axioms introductions

variable {k : Keys} {p : Prefix} {f : Raw}

-- Instantiating the predicate with the payload must reach the type
-- of the written reflexivity witness before the argument is erased.
theorem obligation (a x y : Nat) (step : Forward p (.app f (.atom x)) (.atom y)) :
    Forward p (.app (predicate k (.atom a) (.atom x) (.atom y)) f)
      (equal k (.atom a) (.atom y) (.atom y)) := by
  apply Forward.trans .beta
  simpa [predicate,equal,apps,instantiate,Eliminators.read] using
    (Forward.app (Forward.app (Forward.refl (a := Raw.app (.atom k.eq) (.atom a))) step)
      (Forward.refl (a := Raw.atom y)))

theorem expose_eq (installed : Installed k p) (a x y : Nat) :
    Forward p (equal k (.atom a) (.atom x) (.atom y))
      (.pi .zero (.pi .many (.atom a) .universe) (.pi .one
        (.app (.var 0) (.atom x)) (.app (.var 1) (.atom y)))) := by
  apply Forward.trans (under (.delta (installed .eq)) [.atom a,.atom x,.atom y])
  exact reduce p [.atom a,.atom x,.atom y]
    (.pi .zero (.pi .many (.var 2) .universe) (.pi .one
      (.app (.var 0) (.var 2)) (.app (.var 1) (.var 2))))

theorem identity (installed : Installed k p) (a y family arg : Raw) :
    Forward p (apps (witness k a y) [family,arg]) arg := by
  apply Forward.trans (under (.delta (installed .refl)) [a,y,family,arg])
  simpa [instantiate,Eliminators.read] using reduce p [a,y,family,arg] (.var 0)

theorem unpack (installed : Installed k p) (a x y f b cont : Raw) :
    Forward p (apps (packaged k a x y f).1 [b,cont]) (apps cont [f,witness k a y]) := by
  let args := [action a,predicate k a x y,f,witness k a y,b,cont]
  apply Forward.trans (under (.delta (installed .pack)) args)
  simpa [apps,args,instantiate,Eliminators.read] using
    reduce p args (.app (.app (.var 0) (.var 3)) (.var 2))

theorem expose_refine (installed : Installed k p) (a x y : Nat) :
    Forward p (goal k (.atom a) (.atom x) (.atom y)).1
      (.pi .zero .universe (.pi .one
        (.pi .one (action (.atom a))
          (.pi .zero (.app (predicate k (.atom a) (.atom x) (.atom y)) (.var 0)) (.var 2)))
        (.var 1))) := by
  let args := [action (.atom a),predicate k (.atom a) (.atom x) (.atom y)]
  apply Forward.trans (under (.delta (installed .refine)) args)
  exact reduce p args (.pi .zero .universe (.pi .one
    (.pi .one (.var 2) (.pi .zero (.app (.var 2) (.var 0)) (.var 2))) (.var 1)))

-- Apply the package to its first projection, then to the requested input.
-- This actually uses the stored function and discards only the erased proof.
def observe (k : Keys) (a x y f : Raw) :=
  apps (packaged k a x y f).1 [action a,.lam (.lam (.var 1)),x]

theorem observed (installed : Installed k p) (a x y : Raw)
    (step : Forward p (.app f x) y) : Forward p (observe k a x y f) y := by
  have selected := unpack installed a x y f (action a) (.lam (.lam (.var 1)))
  have pick : Forward p (apps (.lam (.lam (.var 1))) [f,witness k a y]) f := by
    simpa [instantiate,Eliminators.read] using reduce p [f,witness k a y] (.var 1)
  exact .trans (.app (.trans selected pick) .refl) step

-- The equality argument does not discharge any live resource.
theorem preserves (k : Keys) (a b v e : Flow) :
    run (Quotient.applied (packTy k) [a,b,v,e]) = run v := by
  funext state
  simp [Quotient.applied,packTy,refined,apps,telescope,Quantitative.arg,run]

structure Realizes (k : Keys) (base : Prefix) (a x y f : Raw) : Prop where
  closed : Scoped 0 f
  computed : Forward base (.app f x) y
  extended : Forward (extend k base) (.app f x) y
  installed : Installed k (extend k base)
  live : Quotient.domain (packTy k) [action a,predicate k a x y] = some (.one,action a)
  erased : Quotient.domain (packTy k) [action a,predicate k a x y,f] =
    some (.zero,.app (predicate k a x y) f)
  premise : Forward (extend k base) (.app (predicate k a x y) f)
    (Quotient.result (reflTy k) [a,y])
  conclusion : Quotient.result (packTy k) [action a,predicate k a x y,f,witness k a y] =
    (goal k a x y).1
  projected : Forward (extend k base) (observe k a x y f) y
  usage : ∀ u v w e, run (Quotient.applied (packTy k) [u,v,w,e]) = run w

theorem realizes {base : Prefix} {a x y : Nat} (installed : Installed k (extend k base))
    (closed : Scoped 0 f) (computed : Forward base (.app f (.atom x)) (.atom y))
    (extended : Forward (extend k base) (.app f (.atom x)) (.atom y)) :
    Realizes k base (.atom a) (.atom x) (.atom y) f := by
  refine ⟨closed,computed,extended,installed,?_,?_,?_,?_,observed installed _ _ _ extended,preserves k⟩
  · rfl
  · simp [Quotient.domain,packTy,telescope,instantiate,Eliminators.read]
  · exact obligation a x y extended
  · simp [Quotient.result,packTy,goal,refined,telescope,instantiate,Eliminators.read,apps]

#print axioms realizes
#print axioms expose_eq
#print axioms expose_refine
#print axioms identity
#print axioms unpack
-- In a telescope containing a carrier and one of its constructors the
-- reflexivity term checks at the actual reduct of the erased premise.
theorem Realizes.witness_checked {a x y : Nat} {s : Signature}
    (h : Realizes k p (.atom a) (.atom x) (.atom y) f)
    (carrier : s.globals a = some .universe) (ctor : s.globals y = some (.atom a))
    (declared : s.globals k.refl = some (reflTy k)) :
    ∃ ty u, Forward (extend k p) (.app (predicate k (.atom a) (.atom x) (.atom y)) f) ty ∧
      s.check ty (witness k (.atom a) (.atom y)) = some u ∧ run u [] = some [] := by
  refine ⟨_,.seq (.seq .skip (.erased .skip)) (.erased .skip),h.premise,?_,rfl⟩
  simp [witness,declared,reflTy,Signature.push,
    Signature.check,Signature.infer,Signature.fit,Signature.agrees,carrier,ctor,Quantitative.arg,
    Quotient.result,Spine.ty,telescope,instantiate,Eliminators.read,equal,apps]

#print axioms Realizes.witness_checked

-- An independent expansion of either introduction preserves its
-- actual operands. Reducing under the two lambdas weakens the payload
-- and the erased argument at the same depth.
theorem Intro.expand_proof (i : Intro) (installed : Installed k p) (a y : Raw) :
    Forward p (witness k a y) (i.proof k a y) := by
  unfold Intro.proof
  split
  · apply Forward.trans (under (.delta (installed .refl)) [a,y])
    exact reduce p [a,y] (.lam (.lam (.var 0)))
  exact .refl

theorem Intro.expand (i : Intro) (installed : Installed k p) (a x y f : Raw) :
    Forward p (packaged k a x y f).1 (i.term k a x y f).1 := by
  apply Forward.trans (Forward.app
    (Forward.refl (a := apps (.atom k.pack) [action a,predicate k a x y,f]))
    (i.expand_proof installed a y))
  unfold Intro.term
  split
  · let args := [action a,predicate k a x y,f,i.proof k a y]
    apply Forward.trans (under (.delta (installed .pack)) args)
    exact reduce p args (.lam (.lam (.app (.app (.var 0) (.var 3)) (.var 2))))
  exact .refl

theorem Intro.opened (i : Intro) (installed : Installed k p) (a x y f b cont : Raw) :
    Forward p (apps (i.term k a x y f).1 [b,cont]) (apps cont [f,i.proof k a y]) := by
  unfold Intro.term
  split
  · have red := reduce p [b,cont] (.app (.app (.var 0) (lift 2 0 f))
      (lift 2 0 (i.proof k a y)))
    have cancel (z : Raw) : instantiate [cont,b] 0 (lift 2 0 z) = z := by
      simpa [← serial_parallel []] using cancel_lift [cont,b] [] 0 z
    simpa [apps,instantiate,Eliminators.read,cancel] using red
  · let args := [action a,predicate k a x y,f,i.proof k a y,b,cont]
    apply Forward.trans (under (.delta (installed .pack)) args)
    simpa [apps,args,instantiate,Eliminators.read] using
      reduce p args (.app (.app (.var 0) (.var 3)) (.var 2))

def Intro.observe (i : Intro) (k : Keys) (a x y f : Raw) :=
  apps (i.term k a x y f).1 [action a,.lam (.lam (.var 1)),x]

theorem Intro.observed (i : Intro) (installed : Installed k p) (a x y : Raw)
    (step : Forward p (.app f x) y) : Forward p (i.observe k a x y f) y := by
  have selected := i.opened installed a x y f (action a) (.lam (.lam (.var 1)))
  have pick : Forward p (apps (.lam (.lam (.var 1))) [f,i.proof k a y]) f := by
    simpa [instantiate,Eliminators.read] using reduce p [f,i.proof k a y] (.var 1)
  exact .trans (.app (.trans selected pick) .refl) step

def Intro.proofFlow (i : Intro) : Flow :=
  if i.identity then .bind (.read 0) else .seq (.seq .skip (.erased .skip)) (.erased .skip)

def Intro.flow (i : Intro) (k : Keys) (v : Flow) : Flow :=
  if i.church then .bind (.seq (.seq (.read 0) v) (.erased i.proofFlow))
  else Quotient.applied (packTy k) [.skip,.skip,v,i.proofFlow]

theorem Intro.usage (i : Intro) (k : Keys) (v : Flow) (closed : run v [] = some []) :
    run (i.flow k v) = run v := by
  unfold Intro.flow
  split
  · obtain ⟨x,used,fits⟩ := Footprint.extract closed
    have empty : x = Footprint.zero := by
      funext j
      simpa [Usage.units,Footprint.zero] using fits j
    subst x
    funext state
    simp [run,used.run_eq .skip]
  exact preserves k _ _ _ _

-- Exposure of refine introduces an erased result type b followed by
-- one linear continuation. Its type mentions b at the preceding depth.
def continuation (k : Keys) (a x y : Raw) : Raw :=
  .pi .one (action a) (.pi .zero (.app (predicate k a x y) (.var 0)) (.var 2))

def churchTy (k : Keys) (a x y : Raw) : Raw :=
  .pi .zero .universe (.pi .one (continuation k a x y) (.var 1))

def transportTy (a y : Raw) : Raw :=
  .pi .zero (.pi .many a .universe)
    (.pi .one (.app (.var 0) y) (.app (.var 1) y))

def Intro.proofTy (i : Intro) (k : Keys) (a y : Raw) :=
  if i.identity then transportTy a y else equal k a y y

theorem Intro.checked_proof (i : Intro) {a y : Nat} {s : Signature}
    (declarations : i.identity = false →
      s.globals a = some .universe ∧ s.globals y = some (.atom a) ∧
      s.globals k.refl = some (reflTy k)) :
    {s with fuel := 0}.check (i.proofTy k (.atom a) (.atom y)) (i.proof k (.atom a) (.atom y)) =
      some i.proofFlow := by
  unfold Intro.proofTy Intro.proof Intro.proofFlow
  cases eq : i.identity
  · obtain ⟨carrier,ctor,declared⟩ := declarations eq
    simp [witness,declared,reflTy,Signature.push,Signature.check,Signature.infer,
      Signature.fit,Signature.agrees,carrier,ctor,Quantitative.arg,Spine.ty,
      instantiate,Eliminators.read,equal,apps]
  · simp [transportTy,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      aliases,expose,contract,Spine.ty,instantiate,Eliminators.read,lift,
      Quantitative.lookup,Quantitative.scope]

theorem Intro.body_domains (i : Intro) (k : Keys) (a x y : Nat) (f : Raw) :
    let carrier := Raw.atom a
    let cont := lift 1 0 (continuation k carrier (.atom x) (.atom y))
    Quotient.domain cont [] = some (.one,action carrier) ∧
    Quotient.domain cont [f] = some (.zero,.app (predicate k carrier (.atom x) (.atom y)) f) ∧
    Quotient.result cont [f,i.proof k carrier (.atom y)] = .var 1 := by
  simp [continuation,action,predicate,equal,apps,Quotient.domain,Quotient.result,
    lift,telescope,instantiate,Eliminators.read]

structure CorrectIntro (i : Intro) (k : Keys) (base : Prefix) (a x y : Nat) (f : Raw) : Prop where
  original : Realizes k base (.atom a) (.atom x) (.atom y) f
  uncaptured : lift 2 0 f = f
  expansion : Forward (extend k base) (packaged k (.atom a) (.atom x) (.atom y) f).1
    (i.term k (.atom a) (.atom x) (.atom y) f).1
  goalType : Forward (extend k base) (goal k (.atom a) (.atom x) (.atom y)).1
    (churchTy k (.atom a) (.atom x) (.atom y))
  obligation : Forward (extend k base) (.app (predicate k (.atom a) (.atom x) (.atom y)) f)
    (i.proofTy k (.atom a) (.atom y))
  projected : Forward (extend k base) (i.observe k (.atom a) (.atom x) (.atom y) f) (.atom y)
  usage : ∀ v, run v [] = some [] → run (i.flow k v) = run v

theorem Realizes.intro {a x y : Nat} (h : Realizes k p (.atom a) (.atom x) (.atom y) f)
    (i : Intro) : CorrectIntro i k p a x y f := by
  refine ⟨h,lift_fixed h.closed.no_bound,i.expand h.installed _ _ _ _,
    expose_refine h.installed a x y,?_,i.observed h.installed _ _ _ h.extended,i.usage k⟩
  have reaches := obligation (k := k) a x y h.extended
  unfold Intro.proofTy
  split
  · exact .trans reaches (expose_eq h.installed a y y)
  exact reaches

#print axioms Intro.expand
#print axioms Intro.opened
#print axioms Intro.checked_proof
#print axioms Intro.body_domains
#print axioms Realizes.intro

-- Plug the separately typed closed action into the continuation's
-- spine. Its live flow is supplied only at the same term and type.
-- At the second argument we compare the inferred dependent domain
-- before checking the proof at the reduct in CorrectIntro.obligation.
def Intro.apply (i : Intro) (k : Keys) (a x y f : Raw) (v : Flow) : Signature.Action :=
  fun s goal t => do
    let .app (.app (.var 0) arg) evidence := t | failure
    let root ← s.infer (.var 0)
    let next ← Signature.push root arg fun dom => do
      guard (arg = f ∧ dom = action a)
      return v
    let body ← Signature.push next evidence fun dom => do
      guard (dom = .app (predicate k a x y) f)
      s.check (i.proofTy k a y) evidence
    guard (body.ty = goal)
    return (t,body.flow)

theorem CorrectIntro.replay {a x y : Nat} {i : Intro} {s : Signature}
    (h : CorrectIntro i k p a x y f) (expanded : i.church = true)
    (declarations : i.identity = false →
      s.globals a = some .universe ∧ s.globals y = some (.atom a) ∧
      s.globals k.refl = some (reflTy k)) (v : Flow) :
    let t := (i.term k (.atom a) (.atom x) (.atom y) f).1
    Signature.under (i.apply k (.atom a) (.atom x) (.atom y) f v) {s with fuel := 0}
      (churchTy k (.atom a) (.atom x) (.atom y)) t = some (t,i.flow k v) := by
  let inside := {s with locals := (.one,continuation k (.atom a) (.atom x) (.atom y)) ::
      (.zero,.universe) :: s.locals}
  have checked := i.checked_proof (s := inside) (k := k) (a := a) (y := y) declarations
  have fixed : lift 2 0 (i.proof k (.atom a) (.atom y)) = i.proof k (.atom a) (.atom y) := by
    unfold Intro.proof
    split <;> rfl
  simp [inside,continuation,action,predicate,equal,apps] at checked
  simp [Intro.term,Intro.flow,expanded,h.uncaptured,Signature.under,Intro.apply,
    churchTy,Signature.infer,Signature.push,guard,continuation,action,predicate,
    equal,apps,instantiate,Eliminators.read,lift,Spine.ty,
    Quantitative.lookup,Quantitative.scope,Quantitative.arg,fixed,checked]

#print axioms CorrectIntro.replay
end No.Foundation

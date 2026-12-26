import Foundation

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

-- Sort checking for just the two type families. An atomic object
-- must check against type in the actual mixed telescope. Products
-- have Kernel's restriction on the domain of a live binder.
private def shape (s : Signature) : Raw → Option Kernel.Ty
  | .universe => some .sortTy
  | .pi q a b => do
    let dom ← shape s a
    let body ← shape {s with locals := (q,a) :: s.locals} b
    return .pi q dom body
  | t => do
    let _ ← s.check .universe t
    return .atom

def formed (s : Signature) (a : Raw) := (shape s a).bind Kernel.classify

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
    simp [formed,family,shape,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
      Signature.push,initial,decl,refineBody,refineTy,Quotient.expected,Kernel.classify,
      aliases,apps,Spine.ty,instantiate,Eliminators.read,lift]

#print axioms formation

def prior (k : Keys) (op : Op) : Signature :=
  { initial with globals := fun i => if i = k.key op then some (decl k op).1.1 else none }

theorem products (k : Keys) :
    formed (prior k .eq) (reflTy k) = some .object ∧
    formed (prior k .refine) (packTy k) = some .object := by
  simp [prior,formed,shape,Signature.check,Signature.infer,Signature.fit,Signature.agrees,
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
  refine ⟨closed,computed,installed,?_,?_,?_,?_,observed installed _ _ _ extended,preserves k⟩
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

end No.Foundation

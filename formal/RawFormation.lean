import RawSpine

/- Sort formation for mixed LF products. Check atomic types in the
   original telescope. The sort checker decides which domains require
   an erased binder. No use of an operand in a type consumes a resource. -/
namespace No.Eliminators.Signature
open Explicit (Raw)
set_option autoImplicit false

def shape (s : Signature) : Raw → Option Kernel.Ty
  | .universe => some .sortTy
  | .pi q a b => do
    let dom ← shape s a
    let body ← shape {s with locals := (q,a) :: s.locals} b
    return .pi q dom body
  | t => do
    let _ ← s.check .universe t
    return .atom

def formed (s : Signature) (a : Raw) := (shape s a).bind Kernel.classify

theorem formed_pi {s : Signature} {q : Kernel.Grade} {a b : Raw} {c : Kernel.Class} :
    s.formed (.pi q a b) = some c ↔
      (∃ d, s.formed a = some d ∧ (d = .object ∨ q = .zero)) ∧
      {s with locals := (q,a) :: s.locals}.formed b = some c := by
  unfold formed
  rw [shape]
  cases s.shape a <;> cases ({s with locals := (q,a) :: s.locals}.shape b) <;>
    simp [Kernel.classify,Option.bind_eq_some_iff]
  grind

-- A live product over type is forbidden even if the result is small.
-- A product ending in type is never itself a small object type.
theorem kind_domain {s : Signature} {q : Kernel.Grade} {a b : Raw} {c : Kernel.Class}
    (pi : s.formed (.pi q a b) = some c) (large : s.formed a = some .kind) :
    q = .zero := by
  obtain ⟨⟨_,atSort,small | zero⟩,_⟩ := formed_pi.mp pi
  · rw [small,large] at atSort
    contradiction
  exact zero

theorem type_result (s : Signature) (q : Kernel.Grade) (a : Raw) :
    s.formed (.pi q a .universe) ≠ some .object := by
  intro bad
  have endSort := (formed_pi.mp bad).2
  change some Kernel.Class.kind = some Kernel.Class.object at endSort
  contradiction

#print axioms formed_pi
#print axioms kind_domain
#print axioms type_result

theorem formed_of_check {s : Signature} {t : Raw} {u : Usage.Flow}
    (hit : s.check .universe t = some u) : s.formed t = some .object := by
  cases t with
  | «universe» | pi => simp [check,infer] at hit
  | _ => simp [formed,shape,hit,Kernel.classify]

theorem formed_induction {P : Signature → Raw → Kernel.Class → Prop}
    (sort : ∀ s, P s .universe .kind)
    (leaf : ∀ s t u, check s .universe t = some u → P s t .object)
    (pi : ∀ s q a b d e, d = .object ∨ q = .zero → P s a d →
      P {s with locals := (q,a)::s.locals} b e → P s (.pi q a b) e)
    {s : Signature} {t : Raw} {c : Kernel.Class} (hit : s.formed t = some c) : P s t c := by
  induction t generalizing s c with
  | «universe» => cases hit; exact sort s
  | pi q a b ha hb =>
    obtain ⟨⟨d,dom,grade⟩,cod⟩ := formed_pi.mp hit
    exact pi s q a b d c grade (ha dom) (hb cod)
  | _ =>
    simp [formed,shape,Option.bind_eq_some_iff] at hit
    obtain ⟨_,⟨⟨u,typed⟩,rfl⟩,eq⟩ := hit
    cases eq
    exact leaf _ _ u typed

#print axioms formed_induction

-- Closure under the kernel's additive product formation rule.
-- Each leaf already has object sort in this exact telescope.
inductive Small (s : Signature) : Raw → Prop where
  | formed {t} : s.formed t = some .object → Small s t
  | both {a b} : Small s a → Small s b → Small s (.both a b)

theorem Small.not_kind {s : Signature} {t : Raw} (ok : s.Small t) :
    s.formed t ≠ some .kind := by
  cases ok with
  | formed h => simp [h]
  | both => simp [Signature.formed,shape,check,infer]

theorem Small.parts {s : Signature} {a b : Raw} (ok : s.Small (.both a b)) :
    s.Small a ∧ s.Small b := by
  cases ok with
  | formed h => simp [Signature.formed,shape,check,infer] at h
  | both l r => exact ⟨l,r⟩

#print axioms Small.not_kind
#print axioms Small.parts
end No.Eliminators.Signature

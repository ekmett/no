import LFSequenceOpen
import LFSequenceSchemaSound
import ClassEvaluation

/- A concrete instance matched before any synthesis choice was
   known still matches when the selected earlier bodies are present.
   This uses the directed steps already witnessed, without predicting
   the reduction of any later definition. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (arrayPrefix Entry InScope Derives)
open LFRelative.Sequence (History scope Matches Query Realizes named)
open Explicit (Raw)
open Eliminators (Signature Forward)
open EventText (Join)

namespace Transport
variable {σ τ : Signature} {ds : Array Entry} {past : History}
    {m t a : Raw} {u : Usage.Flow}

structure Along (σ τ : Signature) : Prop where
  same : σ.globals = τ.globals
  steps : ∀ {x y}, Forward σ.env x y → Forward τ.env x y

theorem installed (n : Nat) (size : past.size = n) :
    Along (arrayPrefix ds n) (scope ds past) := by
  subst n
  refine ⟨rfl,?_⟩
  intro x y step
  refine ClassEvaluation.forward_extend (base:=LFRelative.primitive)
    (ext:=(scope ds past).env) ?_ (by intro _ _ _ h; exact h) rfl step
  intro i body declared
  match i with
  | 0 | 1 | 2 => exact declared
  | k+3 => simp [LFRelative.primitive] at declared

theorem Along.join (le : Along σ τ) (h : Join σ.env t a) : Join τ.env t a := by
  obtain ⟨_,l,r⟩ := h
  exact ⟨_,le.steps l,le.steps r⟩

-- Captures contain only globals, numerals and applications. Thus
-- they have no binders or product-formation premises to transport.
theorem Along.rigid (le : Along σ τ) (typed : Derives σ t a u) (form : named t) :
    Derives τ t a u := by
  induction typed with
  | numeral => exact .numeral
  | global hit => exact .global (le.same ▸ hit)
  | app _ _ hf hx =>
    rw [named,Bool.and_eq_true] at form
    exact .app (hf le form.1) (hx le form.2)
  | convert _ same ih => exact .convert (ih le form) (le.join same)
  | productArg => simp [named] at form
  | _ => contradiction

theorem Along.matches {bank} (le : Along σ τ) (h : Matches σ bank m t a) :
    Matches τ bank m t a := by
  induction h with
  | literal bound => exact .literal bound
  | head seen => exact .head (le.same ▸ seen)
  | hole form fit typed =>
    obtain ⟨dom,value,hit,ty,term⟩ := fit
    exact .hole form ⟨dom,value,hit,le.join ty,le.join term⟩ (le.rigid typed form)
  | push _ step _ f x => exact .push f (le.steps step) x
  | convert _ same ih => exact .convert ih (le.join same)

theorem Along.realizes {q : Query} (le : Along σ τ) (h : Realizes σ q t) :
    Realizes τ q t := by
  unfold Realizes at *
  split at h
  · simp [*]
  rename_i openTerm
  obtain ⟨bank,size,full,hit⟩ := h
  rw [if_neg openTerm]
  exact ⟨bank,size,full,le.matches hit⟩
end Transport

theorem fitsQuery_ok {ds : Array Entry} {q : Query} {actual : Raw} {fuel : Nat}
    (hit : fitsQuery ds q actual fuel) (past : History) (size : past.size = ds.size) :
    InScope ds.size actual ∧ (scope ds past).formed actual = some .object ∧
      Realizes (scope ds past) q actual := by
  unfold fitsQuery at hit
  split at hit <;> try contradiction
  rename_i openTerm
  split at hit <;> try contradiction
  rename_i formed
  obtain ⟨⟨_,_,proof⟩,_⟩ := Option.isSome_iff_exists.mp hit
  rw [Query.selected,if_neg openTerm] at proof
  exact ⟨Schema.classify_scope formed,Schema.classify_ok formed past size,
    (Transport.installed ds.size size).realizes proof⟩

#print axioms Transport.installed
#print axioms Transport.Along.rigid
#print axioms Transport.Along.matches
#print axioms Transport.Along.realizes
#print axioms fitsQuery_ok
end No.LFSequencePlan

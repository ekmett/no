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

theorem Along.realizes {q : Query} (le : Along σ τ) (openTerm : q.arity ≠ 0)
    (h : Realizes σ q t) :
    Realizes τ q t := by
  unfold Realizes at *
  rw [if_neg openTerm] at h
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
    (Transport.installed ds.size size).realizes openTerm proof⟩

#print axioms Transport.installed
#print axioms Transport.Along.rigid
#print axioms Transport.Along.matches
#print axioms Transport.Along.realizes
#print axioms fitsQuery_ok
end No.LFSequencePlan

namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Spine instantiate)
open LFSequencePlan

private theorem Eval.natural {σ : Signature} {x : Raw} {m : Nat} (h : Eval σ x m) :
    ∃ u, σ.check .nat x = some u := by
  induction h with
  | literal => exact ⟨.skip,by simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,Spine.ty,instantiate]⟩
  | name path =>
    cases path with
    | name typed _ _ _ =>
      exact ⟨.skip,by simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,Spine.ty,instantiate,typed]⟩
  | sum _ _ _ l r | product _ _ _ l r =>
    obtain ⟨u,left⟩ := l
    obtain ⟨v,right⟩ := r
    simp [Signature.check,Signature.infer,Signature.push,Signature.fit,Signature.agrees,Spine.ty,
      instantiate,left,right]

variable {ds : Array Entry} {σ : Signature} {f x y ty : Raw}

-- A numeric operand in the actual judgment requires a natural
-- domain. Keep the original expression when checking that domain.
private theorem Field.domain (same : σ.globals = (arrayPrefix ds ds.size).globals)
    (field : Field σ x y)
    (read : Schema.residualWith ds ds.size true (.app f y) = some ty) :
    ∃ q a u, Schema.residualWith ds ds.size true f = some (.pi q a ty) ∧
      ∀ args, σ.check (instantiate args 0 a) x = some u := by
  have numeric {m} (value : Eval σ x m)
      (hit : Schema.residualWith ds ds.size true (.app f (.num m)) = some ty) :
      ∃ q a u, Schema.residualWith ds ds.size true f = some (.pi q a ty) ∧
        ∀ args, σ.check (instantiate args 0 a) x = some u := by
    rw [Schema.residualWith] at hit
    obtain ⟨a,got,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨u,checked⟩ := value.natural
    exact ⟨_,_,u,got,fun _ => checked⟩
  cases field with
  | literal small => exact numeric (.literal small) read
  | sum l r small => exact numeric (.sum l r small) read
  | product l r small => exact numeric (.product l r small) read
  | name i =>
    rw [Schema.residualWith] at read
    obtain ⟨a,got,more⟩ := Option.bind_eq_some_iff.mp read
    split at more <;> try contradiction
    obtain ⟨_,valid,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    have form := Schema.namedField_ok (by simpa [guard] using valid)
    obtain ⟨atI,sort⟩ := form
    rw [←same] at atI
    refine ⟨_,_,.skip,got,?_⟩
    intro args
    rcases sort with rfl|⟨k,rfl,_⟩ <;>
      simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,Spine.ty,instantiate,atI]

private theorem Computed.inferred (same : σ.globals = (arrayPrefix ds ds.size).globals)
    (computed : Computed σ x y) (read : Schema.residualWith ds ds.size true y = some ty) :
    ∃ args u, σ.infer x = some ⟨ty,args,u⟩ := by
  induction computed generalizing ty with
  | head i =>
    have decl : σ.globals (i+3) = some ty := same.symm ▸ Schema.prior_ok read
    exact ⟨[],.skip,by simp [Signature.infer,decl]⟩
  | push path field ih =>
    obtain ⟨q,a,v,seen,checked⟩ := field.domain same read
    obtain ⟨args,u,head⟩ := ih seen
    rw [Signature.infer,head]
    simp [Signature.push,checked]

theorem Computed.formed {past : History} {src actual : Raw}
    (computed : Computed (scope ds past) src actual)
    (typed : Schema.formed ds ds.size actual) (size : past.size = ds.size) :
    FormedObject (scope ds past) src := by
  have same : (scope ds past).globals = (arrayPrefix ds ds.size).globals := by
    rw [← size]; rfl
  have read : Schema.residualWith ds ds.size true actual = some .universe := by
    obtain ⟨_,ready⟩ := Bool.and_eq_true_iff.mp typed
    cases computed <;> simpa [Schema.objectWith] using ready
  obtain ⟨args,u,known⟩ := computed.inferred same read
  have neutral : ∀ b, src ≠ .lam b := by rintro _ rfl; simp [Signature.infer] at known
  refine .strict (Signature.formed_of_check (u:=u) ?_)
  rw [Signature.check.eq_2 _ _ _ _ neutral,known]
  simp [Signature.fit,Spine.ty,instantiate,Signature.agrees]

#print axioms Computed.formed
end No.LFRelative.Sequence

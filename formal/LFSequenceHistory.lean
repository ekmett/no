import LFRelativeChainSound
import LFSequenceSchemaSound
import ClassEvaluation

/- A partial fixed check may leave some declarations opaque. A
   completion keeps the same lexical stop and all installed bodies. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Forward)
open LFSequencePlan

structure AddsBodies (past full : History) : Prop where
  size : past.size = full.size
  keep : ∀ (i : Nat) (t : Raw), past[i]?.join = some t → full[i]?.join = some t

variable {rows : Array Entry} {past full : History} {c : Check}

theorem AddsBodies.forward (more : AddsBodies past full) {x y : Raw}
    (step : Forward (scope rows past).env x y) : Forward (scope rows full).env x y := by
  refine ClassEvaluation.forward_extend (base:=(scope rows past).env) (ext:=(scope rows full).env) ?_ (by intro _ _ _ eq; exact eq) rfl step
  intro i b found
  match i with
  | 0 | 1 | 2 => exact found
  | k+3 => exact more.keep k b found

-- Lexical assertions have no arguments of their own. Their entire
-- conversion evidence consists of positive steps in the old scope.
def Check.atomic (c : Check) : Prop :=
  c.term = .decide ∨ ∃ i, c.term = .atom i

private theorem transport {σ τ : Signature} {t a : Raw} {u : Usage.Flow}
    (same : σ.globals = τ.globals) (steps : ∀ {x y}, Forward σ.env x y → Forward τ.env x y)
    (h : Derives σ t a u) (head : t = .decide ∨ ∃ i, t = .atom i) :
    Derives τ t a u := by
  induction h with
  | global found => exact .global (same ▸ found)
  | decision valid => exact .decision valid
  | convert _ eq ih =>
    obtain ⟨b,l,r⟩ := eq
    exact .convert (ih same steps head) ⟨b,steps l,steps r⟩
  | _ => simp at head

-- Preserve the exact quantitative flow. Formation is a separate
-- premise because the strict formation check has bounded unfolding.
theorem FixedAt.extend (checked : FixedAt rows past c) (head : c.atomic)
    (more : AddsBodies past full) (formed : (scope rows full).formed c.goal = some .object) :
    FixedAt rows full c := by
  obtain ⟨u,typed,closed⟩ := checked.proof
  have same : (scope rows past).globals = (scope rows full).globals := by
    simp only [scope,more.size]
  exact ⟨checked.stop.trans more.size,more.size ▸ checked.target,.strict formed,
    more.size ▸ checked.localRefs,u,transport same more.forward typed head,closed⟩

theorem FixedAt.extend_formed (checked : FixedAt rows past c) (head : c.atomic)
    (more : AddsBodies past full) (formed : Schema.formed rows c.stop c.goal) :
    FixedAt rows full c :=
  checked.extend head more (Schema.formed_ok formed full (checked.stop.trans more.size).symm)

theorem FixedAt.extend_classified (checked : FixedAt rows past c) (head : c.atomic)
    (more : AddsBodies past full) {fuel left : Nat}
    (formed : Schema.classify rows c.stop c.goal fuel = some (.object,left)) :
    FixedAt rows full c :=
  checked.extend head more (Schema.classify_ok formed full (checked.stop.trans more.size).symm)

-- The parser has already established the head condition for every
-- mandatory check, including checks before the final declaration.
theorem Parsed.atomic {source : String} {s : Schedule}
    (ok : Parsed source s) : ∀ c ∈ s.checks, Check.atomic c := by
  have all {defs count ctx ids pending checks fields sch}
      (ord : Ordered defs count ctx ids pending checks fields sch)
      (prior : ∀ c ∈ checks, Check.atomic c) : ∀ c ∈ sch.checks, Check.atomic c := by
    induction ord with
    | done => simpa using prior
    | query _ _ ih | goal _ _ ih | decl _ _ _ ih | defined _ _ _ _ _ ih => exact ih prior
    | fixed _ read _ ih =>
      apply ih
      rw [List.forall_mem_cons]
      obtain ⟨_,_,_,_,_,_,head,_⟩ := (readCheck_ok read).2
      refine ⟨?_,prior⟩
      rcases head with ⟨_,eq⟩ | ⟨_,_,_,eq⟩
      · exact .inl eq
      · exact .inr ⟨_,eq⟩
  exact all ok.rows (by simp)

theorem AddsBodies.singletonIf {i stop : Nat} {t : Raw} (sz : full.size = stop)
    (chosen : i < stop → full[i]?.join = some t) :
    AddsBodies ((Array.replicate stop none).setIfInBounds i (some t)) full := by
  refine ⟨by simp [sz],?_⟩
  intro j b hit
  simp [Array.getElem?_setIfInBounds,Array.getElem?_replicate] at hit
  split at hit
  · rename_i same
    subst j
    split at hit <;> try contradiction
    cases hit
    exact chosen (by assumption)
  · split at hit <;> contradiction

#print axioms AddsBodies.singletonIf
#print axioms Parsed.atomic

#print axioms AddsBodies.forward
#print axioms FixedAt.extend
#print axioms FixedAt.extend_formed
#print axioms FixedAt.extend_classified

end No.LFRelative.Sequence

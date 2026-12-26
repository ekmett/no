import LFRelativeGood
import LFRelativeConvert
import CallerSpine

/- A decidable side condition for the model theorem, independent of
   the metered verifier. The checked spine supplies typing and usage.
   This traversal locates conversions and dependent operands only. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Spine lift instantiate aliases)
open EventText.Subject.Replay (instantiate_prepend)
open Usage (Flow)

-- A model may interpret an opaque function by a total relation.
-- Using its output as a dependent index requires more than existence.
private def concrete : Raw → Bool
  | .atom _ | .var _ | .num _ | .nat | .lam _ => true
  | .app f x => decide (f = widen) && concrete x
  | _ => false

mutual
  private def inspect (σ : Signature) : Raw → Option Raw
    | .atom i => σ.globals i
    | .var i => σ.locals[i]?.map fun p => lift (i+1) 0 p.2
    | .num _ => some .nat
    | .nat => some .universe
    | .app f x => do
      let .pi _ dom cod ← inspect σ f | failure
      guard (sorted σ dom x)
      let out := instantiate [x] 0 cod
      guard (concrete x || decide (cod = lift 1 0 out))
      return out
    | _ => none
  termination_by t => sizeOf t * 2
  decreasing_by all_goals simp_wf <;> omega

  -- This predicate is evaluated on already checked examples in proofs.
  -- It never participates in file admission or supplies a typing rule.
  def sorted (σ : Signature) (a : Raw) : Raw → Bool
    | .lam t => safeType a && match aliases primitive 1 a with
      | .pi q dom cod => sorted {σ with locals := (q,dom)::σ.locals} cod t
      | _ => false
    | t => safeType a && (inspect σ t).any safeType
  termination_by t => sizeOf t * 2 + 1
  decreasing_by all_goals simp_wf
end

variable {M : Model} {ρ : Env M} {σ : Signature} {a b f t x : Raw}
  {q : Kernel.Grade} {u : Flow}

private def Realized (M : Model) (ρ : Env M) (t a : Raw) : Prop :=
  Holds M ρ a ∧ (concrete t → Member M ρ a (eval M ρ t))

private theorem realized (yes : Member M ρ a (eval M ρ t)) :
    Realized M ρ t a := ⟨⟨_,yes⟩, fun _ => yes⟩

-- Without a concrete denotation, use a semantic witness only when
-- lifting the fully instantiated type restores the original codomain.
private theorem apply_member (fn : Holds M ρ (.pi q a b)) (arg : Realized M ρ x a)
    (ok : concrete x = false → b = lift 1 0 (instantiate [x] 0 b)) :
    Holds M ρ (instantiate [x] 0 b) := by
  obtain ⟨_,use⟩ := fn
  rw [Member] at use
  by_cases direct : concrete x
  · obtain ⟨y,hit⟩ := use _ (arg.2 direct)
    have plain : Plain x := by cases x <;> first | rfl | contradiction
    exact ⟨y,(member_subst M ρ x b y plain).mpr hit⟩
  · obtain ⟨v,mem⟩ := arg.1
    obtain ⟨y,hit⟩ := use v mem
    rw [ok (Bool.eq_false_iff.mpr direct)] at hit
    exact ⟨y,(member_lift M ρ [v] _ y).mp hit⟩

private def Inferred (t : Raw) :=
  ∀ {M : Model} {ρ : Env M} {σ : Signature} {p : Spine} {a : Raw},
    σ.env = primitive → σ.fuel = 1 → Good M ρ σ →
    σ.infer t = some p → inspect σ t = some a → p.ty = a ∧ Realized M ρ t a

private def Checked (t : Raw) :=
  ∀ {M : Model} {ρ : Env M} {σ : Signature} {a : Raw} {u : Flow},
    σ.env = primitive → σ.fuel = 1 → Good M ρ σ →
    σ.check a t = some u → sorted σ a t → Realized M ρ t a

private theorem cast_result (valid : Good M ρ σ)
    (head : inspect σ f = some (.pi q a b)) (arg : Realized M ρ x a)
    (direct : concrete (.app f x)) :
    Member M ρ (instantiate [x] 0 b) (eval M ρ (.app f x)) := by
  simp only [concrete,Bool.and_eq_true,decide_eq_true_eq] at direct
  obtain ⟨rfl,ok⟩ := direct
  rw [widen,inspect,valid.widen] at head
  cases head
  exact member_cast M ρ x (arg.2 ok)

private theorem application (fn : Inferred f) (arg : Checked x) : Inferred (.app f x) := by
  intro M ρ σ p a env fuel valid checked shape
  rw [Signature.infer] at checked
  obtain ⟨⟨ty,xs,v⟩,found,more⟩ := Option.bind_eq_some_iff.mp checked
  unfold Signature.push at more
  dsimp only at more
  split at more <;> try contradiction
  rename_i q dom cod
  obtain ⟨w,typed,out⟩ := Option.bind_eq_some_iff.mp more
  cases out
  rw [inspect] at shape
  obtain ⟨prior,read,rest⟩ := Option.bind_eq_some_iff.mp shape
  obtain ⟨rfl,holds⟩ := fn env fuel valid found read
  simp only [Spine.ty,instantiate] at rest read holds
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨ok,permit,rfl⟩ := rest
  have input := arg env fuel valid typed ok
  refine ⟨(instantiate_prepend xs x cod).symm,?_,?_⟩
  · exact apply_member holds.1 input permit
  · exact cast_result valid read input

private theorem neutral (inferred : Inferred t) (plain : ∀ body, t ≠ .lam body) :
    Checked t := by
  intro M ρ σ a u env fuel valid checked shape
  rw [Signature.check.eq_2 _ _ _ plain] at checked
  obtain ⟨p,found,last⟩ := Option.bind_eq_some_iff.mp checked
  unfold Signature.fit at last
  split at last <;> try contradiction
  rename_i same
  rw [Signature.agrees,env,fuel] at same
  rw [sorted.eq_2 _ _ _ plain,Bool.and_eq_true,Option.any_eq_true] at shape
  obtain ⟨target,_,read,source⟩ := shape
  obtain ⟨rfl,holds,direct⟩ := inferred env fuel valid found read
  have transport (z : Value M) (hit : Member M ρ p.ty z) : Member M ρ a z := by
    apply (member_aliases M ρ a z target).mp
    rw [← same]
    exact (member_aliases M ρ p.ty z source).mpr hit
  exact ⟨holds.imp transport, fun ok => transport _ (direct ok)⟩

private theorem abstraction (body : Checked t) : Checked (.lam t) := by
  intro M ρ σ a u env fuel valid checked shape
  obtain ⟨q,dom,cod,v,head,typed,_⟩ := Signature.lambda checked
  rw [env,fuel] at head
  rw [sorted,Bool.and_eq_true,head] at shape
  apply realized
  apply (member_aliases M ρ _ _ shape.1).mp
  rw [head,Member]
  intro x hit
  exact (body (σ:={σ with locals := (q,dom)::σ.locals}) env fuel (valid.extend q hit)
    typed shape.2).1

private theorem both (inferred : Inferred t) (plain : ∀ body, t ≠ .lam body) :
    Inferred t ∧ Checked t := ⟨inferred,neutral inferred plain⟩

private theorem mutual_sound (t : Raw) : Inferred t ∧ Checked t := by
  induction t with
  | lam t ih => exact ⟨by intro _ _ σ p _ _ _ _ h; simp [Signature.infer] at h,abstraction ih.2⟩
  | app f x hf hx => exact both (application hf.1 hx.2) (by simp)
  | atom i =>
    apply both _ (by simp)
    intro M ρ σ p a _ _ valid hit read
    rw [inspect] at read
    rw [Signature.infer,read] at hit
    cases hit
    exact ⟨(Eliminators.serial_parallel [] _).symm,realized (valid.global i a read)⟩
  | var i =>
    apply both _ (by simp)
    intro M ρ σ p a _ _ valid hit read
    rw [inspect] at read
    obtain ⟨⟨q,b⟩,slot,rfl⟩ := Option.map_eq_some_iff.mp read
    rw [Signature.infer,slot] at hit
    cases hit
    exact ⟨(Eliminators.serial_parallel [] _).symm,realized (valid.localVar i q b slot)⟩
  | nat =>
    apply both _ (by simp)
    intro M ρ σ p a _ _ _ hit read
    rw [inspect] at read
    rw [Signature.infer] at hit
    cases hit; cases read
    exact ⟨rfl,realized trivial⟩
  | num n =>
    apply both _ (by simp)
    intro M ρ σ p a _ _ _ hit read
    rw [inspect] at read
    rw [Signature.infer] at hit
    cases hit; cases read
    exact ⟨rfl,realized ⟨n,rfl⟩⟩
  | _ =>
    apply both _ (by simp)
    intro _ _ _ _ _ _ _ _ _ read
    simp [inspect] at read

theorem sorted_sound (env : σ.env = primitive) (fuel : σ.fuel = 1)
    (valid : Good M ρ σ) (check : σ.check a t = some u) (ok : sorted σ a t) :
    Holds M ρ a := ((mutual_sound t).2 env fuel valid check ok).1

-- The declared function supplies a result, which is enough for
-- widening. Using that result as an index would also require knowing
-- which natural it was. Ordinary type checking accepts all three terms.
#guard Id.run do
  let use := Raw.pi .zero .nat (.app (.atom 3) (.var 0))
  let src : Source := ⟨[⟨"out",.pi .many .nat .universe,["arrow"]⟩,⟨"seed",.nat,[]⟩,
    ⟨"step",.pi .one .nat .nat,["arrow"]⟩,⟨"pick",use,["pi"]⟩],"goal",intTy,[]⟩
  let s := src.signature
  let x := Raw.app (.atom 5) (.atom 4)
  let target := Raw.app (.atom 3)
  let pick := Raw.app (.atom 6)
  let accepted := fun a t => (s.check a t).isSome
  return accepted intTy (.app widen x) && sorted s intTy (.app widen x) &&
    accepted (target (.atom 4)) (pick (.atom 4)) && sorted s (target (.atom 4)) (pick (.atom 4)) &&
    accepted (target x) (pick x) && !sorted s (target x) (pick x)

#print axioms sorted
#print axioms sorted_sound
end No.LFRelative

import LFRelativeGood
import LFRelativeActions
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

-- The first bit allows use as an index. The second additionally
-- certifies a head or partial application with a specified action.
-- Local variables can supply indices, but never a specified action.
def precision (m : Track) : Raw → Bool × Bool
  | .atom i => (true,tracked m i)
  | .var _ | .num _ | .nat | .lam _ => (true,false)
  | .app f x =>
    let arg := (precision m x).1
    let call := (precision m f).2 && arg
    ((decide (f = widen) && arg) || call,call)
  | _ => (false,false)

def concreteWith (m : Track) (x : Raw) := (precision m x).1

variable {m : Track} {expand : Bool}

mutual
  def inspectWith (m : Track) (σ : Signature) : Raw → Option Raw
    | .atom i => σ.globals i
    | .var i => σ.locals[i]?.map fun p => lift (i+1) 0 p.2
    | .num _ => some .nat
    | .nat => some .universe
    | .app f x => do
      let .pi _ dom cod ← inspectWith m σ f | failure
      guard (sortedWith m σ dom x)
      let out := instantiate [x] 0 cod
      guard (concreteWith m x || decide (cod = lift 1 0 out))
      return out
    | _ => none
  termination_by t => sizeOf t * 2
  decreasing_by all_goals simp_wf <;> omega

  -- This predicate is evaluated on already checked examples in proofs.
  -- It never participates in file admission or supplies a typing rule.
  def sortedWith (m : Track) (σ : Signature) (a : Raw) : Raw → Bool
    | .lam t => safeType a && match aliases primitive 1 a with
      | .pi q dom cod => sortedWith m {σ with locals := (q,dom)::σ.locals} cod t
      | _ => false
    | t => safeType a && (inspectWith m σ t).any safeType
  termination_by t => sizeOf t * 2 + 1
  decreasing_by all_goals simp_wf
end

variable {M : Model} {ρ : Env M} {σ : Signature} {a b f t x : Raw}
  {q : Kernel.Grade} {u : Flow}

private def Realized (m : Track) (M : Model) (ρ : Env M) (t a : Raw) : Prop :=
  Holds M ρ a ∧ (concreteWith m t → Member M ρ a (eval M ρ t))

private theorem realized (yes : Member M ρ a (eval M ρ t)) :
    Realized m M ρ t a := ⟨⟨_,yes⟩, fun _ => yes⟩

-- Without a specified value, use a semantic witness only when
-- lifting the fully instantiated type restores the original codomain.
private theorem apply_member (fn : Holds M ρ (.pi q a b)) (arg : Realized m M ρ x a)
    (ok : concreteWith m x = false → b = lift 1 0 (instantiate [x] 0 b)) :
    Holds M ρ (instantiate [x] 0 b) := by
  obtain ⟨_,use⟩ := fn
  rw [Member] at use
  by_cases direct : concreteWith m x
  · obtain ⟨y,hit⟩ := use _ (arg.2 direct)
    have plain : Plain x := by cases x <;> first | rfl | contradiction
    exact ⟨y,(member_subst M ρ x b y plain).mpr hit⟩
  · obtain ⟨v,mem⟩ := arg.1
    obtain ⟨y,hit⟩ := use v mem
    rw [ok (Bool.eq_false_iff.mpr direct)] at hit
    exact ⟨y,(member_lift M ρ [v] _ y).mp hit⟩

private def Inferred (expand : Bool) (m : Track) (t : Raw) :=
  ∀ {M : Model} {ρ : Env M} {σ : Signature} {p : Spine} {a : Raw},
    σ.env = primitive → σ.fuel = 1 → Good M ρ σ → Tracks m M σ →
    σ.infer t expand = some p → inspectWith m σ t = some a → p.ty = a ∧ Realized m M ρ t a ∧
    ((precision m t).2 → Implements M ρ a (eval M ρ t))

private def Checked (expand : Bool) (m : Track) (t : Raw) :=
  ∀ {M : Model} {ρ : Env M} {σ : Signature} {a : Raw} {u : Flow},
    σ.env = primitive → σ.fuel = 1 → Good M ρ σ → Tracks m M σ →
    σ.check a t expand = some u → sortedWith m σ a t → Realized m M ρ t a

private theorem applied (fn : (precision m f).2 → Implements M ρ (.pi q a b) (eval M ρ f))
    (arg : Realized m M ρ x a) (ok : (precision m (.app f x)).2) :
    Implements M ρ (instantiate [x] 0 b) (eval M ρ (.app f x)) := by
  obtain ⟨head,input⟩ := Bool.and_eq_true_iff.mp
    (show ((precision m f).2 && (precision m x).1) = true from ok)
  have plain : Plain x := by cases x <;> first | rfl | contradiction
  exact (fn head).apply plain (arg.2 input)

private theorem application (fn : Inferred expand m f) (arg : Checked expand m x) :
    Inferred expand m (.app f x) := by
  intro M ρ σ p a env fuel valid tracks checked shape
  rw [Signature.infer] at checked
  obtain ⟨head,found,more⟩ := Option.bind_eq_some_iff.mp checked
  rw [inspectWith] at shape
  obtain ⟨prior,read,rest⟩ := Option.bind_eq_some_iff.mp shape
  split at rest <;> try contradiction
  obtain ⟨eq,holds,action⟩ := fn env fuel valid tracks found read
  -- Inspection already found a product after substitution. Either mode
  -- must preserve that product, including the original domain and grade.
  have same := Signature.view_pi (s:=σ) (expand:=expand) eq
  generalize σ.view expand head = viewed at more same
  obtain ⟨ty,xs,v⟩ := viewed
  unfold Signature.push at more
  dsimp only at more
  split at more <;> try contradiction
  rename_i q dom cod
  obtain ⟨w,typed,out⟩ := Option.bind_eq_some_iff.mp more
  cases out
  simp only [Spine.ty,instantiate] at same
  cases same
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨ok,permit,rfl⟩ := rest
  -- Inspection excludes literal products, so every sorted operand
  -- still has an ordinary checking derivation.
  have ordinary := (Signature.argument_cases typed).resolve_right (by
    rintro ⟨_,_,_,_,_,_,_,rfl,_⟩
    simp [sortedWith,inspectWith] at ok)
  have input := arg env fuel valid tracks ordinary ok
  have exactCall := applied action input
  refine ⟨(instantiate_prepend xs x cod).symm,⟨apply_member holds.1 input permit,?_⟩,exactCall⟩
  intro exactArg
  rw [concreteWith,precision,Bool.or_eq_true] at exactArg
  rcases exactArg with cast | call
  · obtain ⟨eq,known⟩ := Bool.and_eq_true_iff.mp cast
    obtain rfl := of_decide_eq_true eq
    rw [widen,inspectWith,valid.widen] at read
    simp only [Option.some.injEq,widenTy,Raw.pi.injEq] at read
    rw [← read.2.2]
    apply member_cast
    rw [read.2.1]
    exact input.2 known
  · exact (exactCall call).member

private theorem neutral (inferred : Inferred expand m t) (plain : ∀ body, t ≠ .lam body) :
    Checked expand m t := by
  intro M ρ σ a u env fuel valid tracks checked shape
  rw [Signature.check.eq_2 _ _ _ _ plain] at checked
  obtain ⟨p,found,last⟩ := Option.bind_eq_some_iff.mp checked
  unfold Signature.fit at last
  split at last <;> try contradiction
  rename_i same
  rw [Signature.agrees,env,fuel] at same
  rw [sortedWith.eq_2 m _ _ _ plain,Bool.and_eq_true,Option.any_eq_true] at shape
  obtain ⟨target,_,read,source⟩ := shape
  obtain ⟨rfl,⟨holds,direct⟩,_⟩ := inferred env fuel valid tracks found read
  have transport (z : Value M) (hit : Member M ρ p.ty z) : Member M ρ a z := by
    apply (member_aliases M ρ a z target).mp
    rw [← same]
    exact (member_aliases M ρ p.ty z source).mpr hit
  exact ⟨holds.imp transport, fun ok => transport _ (direct ok)⟩

private theorem abstraction (body : Checked expand m t) : Checked expand m (.lam t) := by
  intro M ρ σ a u env fuel valid tracks checked shape
  obtain ⟨q,dom,cod,v,head,typed,_⟩ := Signature.lambda checked
  rw [env,fuel] at head
  rw [sortedWith,Bool.and_eq_true,head] at shape
  apply realized
  apply (member_aliases M ρ _ _ shape.1).mp
  rw [head,Member]
  intro x hit
  exact (body (σ:={σ with locals := (q,dom)::σ.locals}) env fuel (valid.extend q hit) (tracks.extend q dom)
    typed shape.2).1

private theorem both (inferred : Inferred expand m t) (plain : ∀ body, t ≠ .lam body) :
    Inferred expand m t ∧ Checked expand m t := ⟨inferred,neutral inferred plain⟩

private theorem mutual_sound (t : Raw) : Inferred expand m t ∧ Checked expand m t := by
  induction t with
  | lam t ih => exact ⟨by intro _ _ σ p _ _ _ _ _ h; simp [Signature.infer] at h,abstraction ih.2⟩
  | app f x hf hx => exact both (application hf.1 hx.2) (by simp)
  | atom i =>
    apply both _ (by simp)
    intro M ρ σ p a _ _ valid tracks hit read
    rw [inspectWith] at read
    rw [Signature.infer,read] at hit
    cases hit
    exact ⟨(Eliminators.serial_parallel [] _).symm,realized (valid.global i a read),tracks ρ i a read⟩
  | var i =>
    apply both _ (by simp)
    intro M ρ σ p a _ _ valid tracks hit read
    rw [inspectWith] at read
    obtain ⟨⟨q,b⟩,slot,rfl⟩ := Option.map_eq_some_iff.mp read
    rw [Signature.infer,slot] at hit
    cases hit
    exact ⟨(Eliminators.serial_parallel [] _).symm,realized (valid.localVar i q b slot),by simp [precision]⟩
  | nat =>
    apply both _ (by simp)
    intro M ρ σ p a _ _ _ _ hit read
    rw [inspectWith] at read
    rw [Signature.infer] at hit
    cases hit; cases read
    exact ⟨rfl,realized trivial,by simp [precision]⟩
  | num n =>
    apply both _ (by simp)
    intro M ρ σ p a _ _ _ _ hit read
    rw [inspectWith] at read
    rw [Signature.infer] at hit
    cases hit; cases read
    exact ⟨rfl,realized ⟨n,rfl⟩,by simp [precision]⟩
  | _ =>
    apply both _ (by simp)
    intro _ _ _ _ _ _ _ _ _ _ read
    simp [inspectWith] at read

theorem sortedWith_sound (env : σ.env = primitive) (fuel : σ.fuel = 1)
    (valid : Good M ρ σ) (tracks : Tracks m M σ)
    (check : σ.check a t expand = some u) (ok : sortedWith m σ a t) :
    Holds M ρ a := ((mutual_sound t).2 env fuel valid tracks check ok).1

/-- A term used as a concrete index supplies its evaluated token.
    The weaker product rule continues to supply only inhabitation. -/
theorem sortedWith_member (env : σ.env = primitive) (fuel : σ.fuel = 1)
    (valid : Good M ρ σ) (tracks : Tracks m M σ)
    (check : σ.check a t expand = some u) (ok : sortedWith m σ a t) (index : concreteWith m t) :
    Member M ρ a (eval M ρ t) :=
  ((mutual_sound t).2 env fuel valid tracks check ok).2 index

-- With no selected declaration the only concrete application remains
-- the primitive natural-to-integer widening.
abbrev concrete := concreteWith (fun _ => false)
abbrev inspect := inspectWith (fun _ => false)
abbrev sorted := sortedWith (fun _ => false)

theorem concrete_app (f x : Raw) :
    concrete (.app f x) = (decide (f = widen) && concrete x) := by
  have absent (t : Raw) : (precision (fun _ => false) t).2 = false := by
    induction t with
    | atom i => rcases i with _ | (_|(_|i)) <;> rfl
    | app _ _ ih _ => simp [precision,ih]
    | _ => rfl
  simp [concrete,concreteWith,precision,absent]

theorem sorted_sound (env : σ.env = primitive) (fuel : σ.fuel = 1)
    (valid : Good M ρ σ) (check : σ.check a t expand = some u) (ok : sorted σ a t) :
    Holds M ρ a :=
  sortedWith_sound env fuel valid (Tracks.none _ _) check ok

#print axioms concrete_app
#print axioms sortedWith_sound
#print axioms sortedWith_member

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

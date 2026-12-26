import LFRelativeForbidden
import LFRelativeSound

/- Syntactic exclusion in the actual relative spine checker. Marking a
   user family proposes that every fiber is empty. Check every declaration
   against the same proposal. Neither a model nor the sorted profile is
   used, and blocked arguments remain obligatory even at grade zero. -/
namespace No.LFRelative.Absence
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Spine lift instantiate aliases)
open Usage (Flow)

variable {mark : Nat → Bool} {a t : Raw} {i : Nat}

theorem forbidden_void (mark : Nat → Bool) : forbidden mark voidTy = true := rfl
theorem forbidden_body (mark : Nat → Bool) : forbidden mark voidBody = true := rfl

private theorem alias_head (h : family t = some i) :
    family (aliases primitive 1 t) = some i := by
  induction t with
  | atom j =>
    rcases j with _|(_|(_|j)) <;> try contradiction
    exact h
  | app f x ih _ =>
    rw [aliases]
    specialize ih h
    cases eq : aliases primitive 1 f <;> rw [eq] at ih <;> first | exact ih | contradiction
  | _ => contradiction

private theorem safe_head (h : family t = some i) (off : mark i = false) :
    safeType mark t = true := by
  cases t with
  | atom j =>
    rcases j with _|(_|(_|j)) <;> try contradiction
    simp [safeType,h,off]
  | app => simp [safeType,h,off]
  | _ => contradiction

private theorem forbidden_head (h : family t = some i) (on : mark i = true) :
    forbidden mark t = true := by
  cases t with
  | atom j =>
    rcases j with _|(_|(_|j)) <;> try contradiction
    simp [forbidden,h,on]
  | app => simp [forbidden,h,on]
  | _ => contradiction

private theorem unavailable_forbidden (bad : unavailable mark t) : forbidden mark t := by
  simp only [unavailable,Bool.or_eq_true,decide_eq_true_eq,Option.any_eq_true] at bad
  rcases bad with (rfl|rfl)|⟨_,h,on⟩
  · rfl
  · rfl
  · exact forbidden_head h on

private theorem incompatible (yes : safeType mark t) (no : forbidden mark t) : False := by
  induction t with
  | pi q a b dom cod =>
    obtain ⟨ok,bad⟩ := Bool.and_eq_true_iff.mp no
    rcases Bool.or_eq_true_iff.mp yes with impossible | result
    · exact dom ok (unavailable_forbidden impossible)
    · exact cod result bad
  | atom j =>
    rcases j with _|(_|(_|j)) <;> try contradiction
    simp [safeType,forbidden,family] at yes no
    exact Bool.noConfusion (yes.symm.trans no)
  | app f x _ _ =>
    change (family f).any _ = true at yes no
    cases h : family f <;> simp [h] at yes no
    exact Bool.noConfusion (yes.symm.trans no)
  | _ => contradiction

private theorem subst_head (h : family t = some i) (xs : List Raw) (d : Nat) :
    family (instantiate xs d t) = some i := by
  induction t with
  | atom => exact h
  | app f _ ih _ => exact ih h
  | _ => contradiction

private theorem lift_head (h : family t = some i) (n d : Nat) :
    family (lift n d t) = some i := by
  induction t with
  | atom => exact h
  | app f _ ih _ => exact ih h
  | _ => contradiction

private theorem unavailable.map {u : Raw} (bad : unavailable mark t)
    (tag : t = voidTy → u = voidTy ∨ u = voidBody)
    (expanded : t = voidBody → u = voidBody)
    (kept : ∀ i, family t = some i → family u = some i) : unavailable mark u := by
  simp only [unavailable,Bool.or_eq_true,decide_eq_true_eq,Option.any_eq_true] at *
  rcases bad with (a|a)|⟨j,h,on⟩
  · exact .inl (tag a)
  · exact .inl (.inr (expanded a))
  · exact .inr ⟨j,kept j h,on⟩

-- Domain substitution, local weakening and alias exposure all leave
-- the same rigid terminal head. At a product only the suffix or one
-- unavailable premise must survive.
private theorem preserve (f : Nat → Raw → Raw)
    (pi : ∀ d q a b, f d (.pi q a b) = .pi q (f d a) (f (d+1) b))
    (base : ∀ d, f d .universe = .universe ∧ f d .nat = .nat ∧ f d intTy = intTy)
    (named : ∀ d t i, family t = some i → family (f d t) = some i)
    (empty : ∀ d t, unavailable mark t → unavailable mark (f d t))
    (safe : safeType mark t) (d : Nat) : safeType mark (f d t) := by
  induction t generalizing d with
  | pi q a b _ ih =>
    rw [pi,safeType,Bool.or_eq_true]
    exact (Bool.or_eq_true_iff.mp safe).imp (empty d a) (fun h => ih h _)
  | «universe» => rw [(base d).1]; rfl
  | nat => rw [(base d).2.1]; rfl
  | atom j =>
    cases j with
    | zero => rw [show f d (.atom 0) = intTy from (base d).2.2]; rfl
    | succ j =>
      obtain ⟨_,h,off⟩ := (Option.any_eq_true _ _).mp
        (show (family (.atom (j+1))).any (fun i => !mark i) from safe)
      exact safe_head (named _ _ _ h) (by simpa using off)
  | app u x _ _ =>
    obtain ⟨_,h,off⟩ := (Option.any_eq_true _ _).mp
      (show (family (.app u x)).any (fun i => !mark i) from safe)
    exact safe_head (named _ _ _ h) (by simpa using off)
  | _ => contradiction

private theorem safe_alias (h : safeType mark t) :
    safeType mark (aliases primitive 1 t) :=
  preserve (fun _ => aliases primitive 1) (by intros; rfl)
    (fun _ => ⟨rfl,rfl,rfl⟩) (fun _ _ _ head => alias_head head)
    (fun _ _ bad => unavailable.map bad (by rintro rfl; exact .inr rfl)
      (by rintro rfl; rfl) (fun _ head => alias_head head)) h 0

private theorem safe_subst (h : safeType mark t) (args : List Raw) :
    safeType mark (instantiate args 0 t) :=
  preserve (instantiate args) (by intros; rfl)
    (fun _ => ⟨rfl,rfl,rfl⟩) (fun _ _ _ head => subst_head head ..)
    (fun _ _ bad => unavailable.map bad (by rintro rfl; exact .inl rfl)
      (by rintro rfl; simp [voidBody,instantiate]) (fun _ head => subst_head head ..)) h 0

private theorem safe_lift (h : safeType mark t) (n : Nat) :
    safeType mark (lift n 0 t) :=
  preserve (lift n) (by intros; rfl)
    (fun _ => ⟨rfl,rfl,rfl⟩) (fun _ _ _ head => lift_head head ..)
    (fun _ _ bad => unavailable.map bad (by rintro rfl; exact .inl rfl)
      (by rintro rfl; simp [voidBody,lift]) (fun _ head => lift_head head ..)) h 0

private theorem forbidden_alias (h : forbidden mark t) : forbidden mark (aliases primitive 1 t) := by
  induction t with
  | pi _ a b _ ih =>
    obtain ⟨dom,cod⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨safe_alias dom,ih cod⟩
  | var => rfl
  | atom j =>
    rcases j with _|(_|(_|j)) <;> first | assumption | rfl | contradiction
  | app f x _ _ =>
    have bad : (family (.app f x)).any mark := h
    rw [Option.any_eq_true] at bad
    obtain ⟨_,named,on⟩ := bad
    exact forbidden_head (alias_head named) on
  | _ => contradiction

structure Context (mark : Nat → Bool) (σ : Signature) : Prop where
  env : σ.env = primitive
  fuel : σ.fuel = 1
  globals : ∀ i a, σ.globals i = some a → safeType mark a
  locals : ∀ p ∈ σ.locals, safeType mark p.2

-- A safe type already has a rigid head. In particular the primitive
-- alias of void and a beta redex cannot be heads of a safe application.
private theorem safe_stuck {σ : Signature} (ctx : Context mark σ)
    (safe : safeType mark t) : σ.headStep t = none := by
  induction t with
  | atom j =>
    rw [Signature.headStep,ctx.env]
    rcases j with _|(_|j) <;> first | rfl | contradiction
  | app f x ih _ =>
    obtain ⟨_,head,off⟩ := (Option.any_eq_true _ _).mp
      (show (family f).any (fun i => !mark i) from safe)
    have stuck := ih (safe_head head (by simpa using off))
    have plain : ∀ b, f ≠ .lam b := by rintro b rfl; contradiction
    rw [Signature.headStep.eq_3 _ _ _ plain,stuck]
    rfl
  | _ => rfl

private theorem safe_view {σ : Signature} {p : Spine} (ctx : Context mark σ)
    (safe : safeType mark p.rest) (expand : Bool) :
    safeType mark (σ.view expand p).rest := by
  apply σ.view_preserves expand p (fun t => safeType mark t) safe (safe_subst safe p.args)
  exact fun _ => safe_stuck ctx

private def Inferred (mark : Nat → Bool) (t : Raw) :=
  ∀ {σ : Signature} {p : Spine} {expand : Bool},
    Context mark σ → σ.infer t expand = some p → safeType mark p.rest

private def Checked (mark : Nat → Bool) (t : Raw) :=
  ∀ {σ : Signature} {a u} {expand : Bool},
    Context mark σ → forbidden mark a → σ.check a t expand ≠ some u

-- The formation rule for erased product operands only checks them
-- against the universe, which cannot be a forbidden domain.
private theorem Checked.argument {σ : Signature} {r : Raw} {expand : Bool} {u : Flow}
    (reject : Checked mark t) (ctx : Context mark σ) (bad : forbidden mark a) :
    σ.argument expand r a t ≠ some u := by
  intro hit
  rcases Signature.argument_cases hit with checked | ⟨_,_,_,_,_,_,rfl,_⟩
  · exact reject ctx bad checked
  · contradiction

private theorem neutral (infer : Inferred mark t) (plain : ∀ b, t ≠ .lam b) :
    Inferred mark t ∧ Checked mark t := by
  refine ⟨infer,?_⟩
  intro σ goal u expand ok bad hit
  rw [Signature.check.eq_2 _ _ _ _ plain] at hit
  obtain ⟨p,typed,last⟩ := Option.bind_eq_some_iff.mp hit
  unfold Signature.fit at last
  split at last <;> try contradiction
  rename_i same
  rw [Signature.agrees,ok.env,ok.fuel] at same
  have good : safeType mark p.ty := safe_subst (infer ok typed) p.args
  have norm := safe_alias good
  rw [same] at norm
  exact incompatible norm (forbidden_alias bad)

-- Partial application retains the unconsumed telescope. If its
-- safety rests on a blocked domain, checking the next argument there
-- contradicts the induction hypothesis. For a lambda a forbidden
-- product introduces a safe local and a forbidden body.
private theorem spine (mark : Nat → Bool) (t : Raw) : Inferred mark t ∧ Checked mark t := by
  induction t with
  | lam b ih =>
    refine ⟨by intro σ p _ _ hit; simp [Signature.infer] at hit,?_⟩
    intro σ a u _ ctx bad hit
    obtain ⟨q,dom,cod,v,eq,body,_⟩ := Signature.lambda hit
    rw [ctx.env,ctx.fuel] at eq
    have reject := forbidden_alias bad
    rw [eq,forbidden,Bool.and_eq_true] at reject
    have inside : Context mark {σ with locals := (q,dom)::σ.locals} :=
      ⟨ctx.env,ctx.fuel,ctx.globals,by
        intro p mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact reject.1
        · exact ctx.locals _ later⟩
    exact ih.2 inside reject.2 body
  | app f x fn arg =>
    apply neutral _ (by simp)
    intro σ p expand ctx hit
    rw [Signature.infer] at hit
    obtain ⟨head,read,rest⟩ := Option.bind_eq_some_iff.mp hit
    have ty := safe_view ctx (fn.1 ctx read) expand
    simp only [Signature.push] at rest
    split at rest <;> try contradiction
    rename_i q a b found
    obtain ⟨_,checked,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    rw [found,safeType] at ty
    rcases Bool.or_eq_true_iff.mp ty with blocked|cod
    · have domain := unavailable.map (u:=instantiate (σ.view expand head).args 0 a) blocked
        (by rintro rfl; exact .inl rfl) (by rintro rfl; rfl)
        (fun _ h => subst_head h ..)
      exact False.elim (Checked.argument arg.2 ctx (unavailable_forbidden domain) checked)
    · exact cod
  | atom i =>
    apply neutral _ (by simp)
    intro σ p _ ctx hit
    simp [Signature.infer,Option.bind_eq_some_iff] at hit
    obtain ⟨_,lookup,rfl⟩ := hit
    exact ctx.globals _ _ lookup
  | var i =>
    apply neutral _ (by simp)
    intro σ p _ ctx hit
    simp [Signature.infer,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,lookup,rfl⟩ := hit
    exact safe_lift (ctx.locals _ (List.mem_of_getElem? lookup)) _
  | _ =>
    apply neutral _ (by simp)
    intro σ p _ _ hit
    simp [Signature.infer] at hit
    all_goals cases hit; rfl

variable {s : Source} {u : Flow} {expand : Bool}

theorem reject_open {σ : Signature} (ctx : Context mark σ) (bad : forbidden mark a) :
    σ.check a t expand ≠ some u := (spine mark t).2 ctx bad

private theorem source (ok : ∀ d ∈ s.decls, safeType mark d.ty) :
    Context mark s.signature := by
  refine ⟨rfl,rfl,?_,by simp [Source.signature,Source.prefixAt]⟩
  rintro (_|(_|(_|i))) a hit
  · cases hit; rfl
  · cases hit; rfl
  · cases hit; rfl
  · rw [Source.signature,Source.prior] at hit
    split at hit <;> try contradiction
    obtain ⟨d,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ok _ (List.mem_of_getElem? mem)

theorem reject_check (safe : ∀ d ∈ s.decls, safeType mark d.ty) (bad : forbidden mark a) :
    s.signature.check a t expand ≠ some u := reject_open (source safe) bad

#print axioms reject_open
#print axioms reject_check

theorem kind_safe {σ : Signature} (formed : σ.formed a = some .kind)
    (mark : Nat → Bool) : safeType mark a := by
  refine Signature.formed_induction (P := fun _ t c => c = .kind → safeType mark t) ?_ ?_ ?_
    formed rfl
  · intro _ _; rfl
  · intro _ _ _ _ bad; contradiction
  · intro _ _ _ _ _ _ _ _ cod atKind
    exact Bool.or_eq_true_iff.mpr (.inr (cod atKind))

#print axioms kind_safe

variable {src dag path raw : String}

/-- A successful derivation at an excluded result exposes a specific
    object assumption. No kind-only entry can be this assumption. -/
theorem producer (parsed : parse src = some s)
    (accepted : verify src dag) (bad : forbidden mark s.goal) :
    ∃ (i : Nat) (d : Entry), s.decls[i]? = some d ∧
      (s.prefixAt i).formed d.ty = some .object ∧ safeType mark d.ty = false := by
  obtain ⟨_,_,_,cert⟩ := sound accepted
  cases Option.some.inj ((parse_iff.mpr cert.parsed).symm.trans parsed)
  have notAll : ¬ ∀ d ∈ s.decls, safeType mark d.ty :=
    fun safe => reject_check safe bad cert.checked
  obtain ⟨d,rest⟩ := Classical.not_forall.mp notAll
  obtain ⟨mem,off⟩ := Classical.not_forall.mp rest
  obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨sort,formed⟩ := (cert.valid.declarations atSlot).2
  cases sort with
  | kind => exact False.elim (off (kind_safe formed mark))
  | object => exact ⟨i,d,atSlot,formed,Bool.eq_false_iff.mpr off⟩

theorem reject (parsed : parse src = some s) (safe : ∀ d ∈ s.decls, safeType mark d.ty)
    (bad : forbidden mark s.goal) (dag : String) : verify src dag = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,d,atSlot,_,off⟩ := producer parsed hit bad
  exact Bool.noConfusion (off.symm.trans (safe d (List.mem_of_getElem? atSlot)))

theorem reject_file (loaded : Literate.source path raw = .ok src) (parsed : parse src = some s)
    (safe : ∀ d ∈ s.decls, safeType mark d.ty) (bad : forbidden mark s.goal)
    (dag : String) : (file path raw dag).isOk = false := by
  cases h : file path raw dag with
  | error => rfl
  | ok left =>
    obtain ⟨_,_,_,_,code,_,cert⟩ := file_sound h
    cases Except.ok.inj (loaded.symm.trans code)
    cases Option.some.inj ((parse_iff.mpr cert.parsed).symm.trans parsed)
    exact False.elim (reject_check safe bad cert.checked)

def EmptyGoal (t : Raw) := t = voidTy ∨ t = voidBody

theorem EmptyGoal.forbidden (h : EmptyGoal t) (mark : Nat → Bool) : forbidden mark t := by
  rcases h with rfl | rfl <;> rfl

theorem no_closed_void (s : Source) (empty : s.decls = []) (bad : EmptyGoal s.goal)
    (t : Raw) (u : Flow) : s.signature.check s.goal t expand ≠ some u :=
  reject_check (by simp [empty]) (bad.forbidden (fun _ => false))

theorem no_empty_void (parsed : parse src = some s)
    (empty : s.decls = []) (bad : EmptyGoal s.goal) (dag : String) :
    verify src dag = false :=
  reject parsed (by simp [empty]) (bad.forbidden (fun _ => false)) dag

theorem file_no_empty_void (loaded : Literate.source path raw = .ok src)
    (parsed : parse src = some s) (empty : s.decls = []) (bad : EmptyGoal s.goal)
    (dag : String) : (file path raw dag).isOk = false :=
  reject_file loaded parsed (by simp [empty]) (bad.forbidden (fun _ => false)) dag

theorem no_void_from_kinds (parsed : parse src = some s)
    (kinds : ∀ (i : Nat) (d : Entry), s.decls[i]? = some d →
      (s.prefixAt i).formed d.ty = some .kind)
    (bad : EmptyGoal s.goal) (dag : String) : verify src dag = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨i,d,slot,obj,_⟩ := producer parsed accepted (bad.forbidden (fun _ => false))
  rw [kinds i d slot] at obj
  contradiction

#print axioms producer
#print axioms reject
#print axioms reject_file
#print axioms no_closed_void
#print axioms no_empty_void
#print axioms file_no_empty_void
#print axioms no_void_from_kinds

-- Both cyclic families would need an initial object. All declaration
-- types and the submitted graph still pass their structural checks.
#guard Id.run do
  let text := "a : type\nb : type\nf : a -o b\ng : b -o a\ndeny : a -o void\n%synth fail : void\n"
  let graph := "NO-LF-1\ntype\nvar 0\npi 0 0 1\ndef void 0 2\nconst nat 0\nbind fail 3 4\n"
  let some s := parse text | return false
  let empty := fun i => decide (i < 2)
  return (sourceMeter s).isOk && (LFRelative.read s graph).isSome &&
    s.decls.all (fun d => safeType empty d.ty) && forbidden empty s.goal &&
    !s.decls.all (fun d => safeType (fun _ => false) d.ty) && !verify text graph

-- With an actual assumption the same empty goal can be proved, using
-- either the named type or its defining product.
#guard Id.run do
  let graph := "NO-LF-1\ntype\nvar 0\npi 0 0 1\ndef void 0 2\nconst bad 3\nbind fail 3 4\n"
  let expanded := "NO-LF-1\ntype\nvar 0\npi 0 0 1\nconst any 2\nbind fail 2 3\n"
  return verify "bad : void\n%synth fail : void\n" graph &&
    verify "any : (0 a : type. a)\n%synth fail : (0 a : type. a)\n" expanded

-- A partial application can leave the offending result binder
-- exposed. It must not be classified by its first domain alone.
#guard Id.run do
  let src := "coin : nat\ncandidate : nat -o (0 x : type. x)\n%synth fail : void\n"
  let graph := "NO-LF-1\ntype\nvar 0\npi 0 0 1\ndef void 0 2\nconst nat 0\narrow 1 4 2\nconst candidate 5\nconst coin 4\napp 6 7\nbind fail 3 8\n"
  let some s := parse src | return false
  let applied := Raw.app voidTy .nat
  return verify src graph && !s.decls.all (fun d => safeType (fun _ => false) d.ty) &&
    !safeType (fun _ => false) applied && !unavailable (fun _ => true) applied

-- A product may fill an erased universe argument. It cannot fill the
-- next erased domain, whose unavailability makes this signature safe.
#guard Id.run do
  let guardTy := Raw.pi .zero .universe (.pi .zero voidTy voidTy)
  let s : Source := ⟨[⟨"guarded",guardTy,[]⟩],"goal",voidTy,[]⟩
  let prod := Raw.pi .one .nat .nat
  let head := Raw.app (.atom 3) prod
  let mark := fun _ => false
  return safeType mark guardTy && forbidden mark s.goal &&
    (s.signature.infer head true).isSome &&
    (s.signature.check s.goal (.app head prod) true).isNone

end No.LFRelative.Absence

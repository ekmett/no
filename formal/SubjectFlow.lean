import RawFormation
import SubjectSource

/- Read the actual LF products and the application spine, including
   the additive method tuple and projections introduced by dispatch.
   No inferred type or usage is supplied in the input. -/
namespace No.EventText.Subject
open Eliminators Usage
open Explicit (Raw)
open Kernel (Grade)

def Graph.globals (g : Graph) (k : Nat) : Option Raw :=
  (g.declarations.find? (fun r => r.symbol.head == .atom k)).map (·.symbol.ty)

theorem Graph.declared {g : Graph} {k a} (hit : g.globals k = some a) :
    ∃ r ∈ g.declarations, r.symbol.head = .atom k ∧ r.symbol.ty = a := by
  obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨_,List.mem_of_find?_eq_some found,by simpa using List.find?_some found,rfl⟩

def signature (s : Source) (g : Graph) : Eliminators.Signature :=
  ⟨installed s.h.data,g.globals,[],0⟩

namespace Replay

-- Check closed arithmetic only at the outer argument positions.
-- The entire subject is retained when comparing two predicate calls.
def typeKey (σ : Eliminators.Signature) (a : Raw) :=
  let (h,xs) := spine (aliases σ.env σ.fuel a)
  apps h (xs.map indexKey)

private theorem key_forward (σ : Eliminators.Signature) (a : Raw) :
    Forward σ.env a (typeKey σ a) := by
  refine .trans (aliases_forward σ.env σ.fuel a) ?_
  generalize step : aliases σ.env σ.fuel a = t
  unfold typeKey
  rw [step]
  have fwd (h : Raw) (xs : List Raw) :
      Forward σ.env (apps h xs) (apps h (xs.map indexKey)) := by
    suffices ∀ a b, Forward σ.env a b →
        Forward σ.env (apps a xs) (apps b (xs.map indexKey)) from this h h .refl
    induction xs with
    | nil => exact fun _ _ same => same
    | cons x xs ih => exact fun _ _ same => ih _ _ (.app same (indexKey_forward _ x))
  have done := fwd (spine t).1 (spine t).2
  rw [spine_eq] at done
  exact done

-- The literal operands determine the complete arithmetic judgment.
-- A decision can be checked at this exact target but cannot infer one.
inductive Decided : Raw → Prop where
  | less {m n : Nat} : m < 2^256 → n < 2^256 → Core.Decides (.lt m n) →
      Decided (.app (.app .lt (.num m)) (.num n))
  | different {m n : Nat} : m < 2^256 → n < 2^256 → Core.Decides (.ne m n) →
      Decided (.app (.app .ne (.num m)) (.num n))

theorem Decided.evidence {a : Raw} (d : Decided a) :
    ∃ t, Explicit.readTy [] a = some t ∧ Core.Has [] .decide t ∧
      Quantitative.closed t .decide := by
  have h : ∃ t, Explicit.readTy [] a = some t ∧ Core.Decides t := by
    cases d with
    | less _ _ ok => exact ⟨_,rfl,ok⟩
    | different _ _ ok => exact ⟨_,rfl,ok⟩
  obtain ⟨t,read,ok⟩ := h
  refine ⟨t,read,.decide ok,?_⟩
  simp [Quantitative.closed,Quantitative.verify,Core.check,
    (Core.arithmetic_iff t).1.mpr ok,Quantitative.flow,Usage.run]

#print axioms Decided.evidence

-- The base rule reuses the existing quantitative spine checker.
-- Additional rules carry the actual grade through every application.
inductive Has : Eliminators.Signature → Raw → Raw → Flow → Prop where
  | spine : σ.check a t = some u → Has σ t a u
  | decision : Decided a → Has σ .decide a .skip
  -- A small product can instantiate a type parameter. Formation checks
  -- both sides in erased mode. The product is never a live term.
  | productArg : Has σ f (.pi .zero .universe b) u →
      σ.formed (.pi q a c) = some .object →
      Has σ (.app f (.pi q a c)) (instantiate [.pi q a c] 0 b) (.seq u (.erased .skip))
  -- Apply an erased family argument over a small object domain.
  -- Its body has object sort under one shared unrestricted binder.
  | familyArg : Has σ f (.pi .zero (.pi .many a .universe) b) u →
      σ.Small a → Eliminators.Signature.Small {σ with locals := (.many,a)::σ.locals} body →
      Has σ (.app f (.lam body)) (instantiate [.lam body] 0 b) (.seq u (.erased .skip))
  | pair : Has σ l a u → Has σ r b v → Has σ (.pair l r) (.both a b) (.alt u v)
  | project : Has σ t (.both a b) u →
      Has σ (.proj side t) (if side then a else b) u
  | app : Has σ f (.pi q a b) u → Has σ x a v →
      Has σ (.app f x) (instantiate [x] 0 b) (.seq u (Quantitative.arg q v))
  | lam : Has {σ with locals := (q,a)::σ.locals} t b u →
      Has σ (.lam t) (.pi q a b) (Quantitative.scope q u)
  | convert : Has σ t a u → Join σ.env a b → Has σ t b u

variable {σ : Eliminators.Signature} {a b t x : Raw} {u v : Flow}

-- The plain motive introduces only a lambda and needs no further
-- conversion. Other motives must justify their own introductions and
-- the reduction of each compared type in the very same signature.
structure Rules where
  normalize : Raw → Raw := id
  intro : Eliminators.Signature → Raw → Raw → Option Flow := fun σ a t =>
    match t with
    | .lam _ => σ.check a t
    | _ => none

structure Rules.Sound (r : Rules) (env : Prefix) : Prop where
  valid : ∀ a, ∃ mid, CaseReduction env a mid (r.normalize a)
  introduced : ∀ {σ : Eliminators.Signature} {a t u},
    r.intro σ a t = some u → Has σ t a u

theorem plain (env : Prefix) : Rules.Sound {} env := by
  refine ⟨fun a => ⟨a,⟨_,.refl,.refl⟩,.refl⟩,?_⟩
  intro σ a t u hit
  cases t <;> try contradiction
  exact .spine hit

private def fit (r : Rules) (σ : Eliminators.Signature) (a : Raw) (out : Raw × Flow) : Option Flow :=
  if r.normalize (typeKey σ out.1) = r.normalize (typeKey σ a) then some out.2 else none

private def feed (f : Raw × Flow) (x : Raw) (arg : Raw → Option Flow) : Option (Raw × Flow) := do
  let next ← Signature.push ⟨f.1,[],f.2⟩ x arg
  guard (CoreReduct.fitsFields next.rest [x])
  return (next.ty,next.flow)

-- Ordinary leaves and lambda operands use the existing signature
-- checker. A projected method inherits both arms' shared flow.
def synth (rules : Rules) (σ : Eliminators.Signature) : Raw → Option (Raw × Flow)
  | .pair l r => do
    let (a,u) ← synth rules σ l
    let (b,v) ← synth rules σ r
    guard (CoreReduct.fitsFields (.both a b) [])
    return (.both a b,.alt u v)
  | .proj side t => do
    let (.both a b,u) ← synth rules σ t | failure
    return (if side then a else b,u)
  | .app f x => do
    let head ← synth rules σ f
    feed head x fun a => match synth rules σ x with
      | none => rules.intro σ a x
      | some out => fit rules σ a out
  | t => do
    let e ← σ.infer t
    return (e.ty,e.flow)

def test (r : Rules) (σ : Eliminators.Signature) (goal t : Raw) :=
  (synth r σ t).bind (fit r σ goal)

def act (r : Rules) : Eliminators.Signature.Action := fun σ goal t => do
  return (t,← test r σ goal t)

def under (r : Rules) (σ : Eliminators.Signature) (goal t : Raw) :=
  (Signature.under (act r) σ goal t).map Prod.snd

abbrev infer := synth {}
abbrev check := test {}
abbrev action := act {}

def checkUnder (s : Source) (g : Graph) (t : Raw) := under {} (signature s g) g.goal t

private theorem Has.change (src : Has σ t a u) {x} (eq : CaseReduction σ.env a x b) :
    Has σ t b u :=
  .convert (.convert src eq.1) ⟨_,eq.2,.refl⟩

private theorem Has.meets {r : Rules} (sound : r.Sound σ.env) (src : Has σ t a u)
    (ok : fit r σ b (a,u) = some v) : Has σ t b v := by
  simp [fit] at ok
  obtain ⟨same,rfl⟩ := ok
  obtain ⟨_,lhs⟩ := sound.valid (typeKey σ a)
  obtain ⟨_,⟨_,mid,common⟩,rhs⟩ := sound.valid (typeKey σ b)
  have prior : Has σ t (typeKey σ a) u := .convert src ⟨_,key_forward σ a,.refl⟩
  have now := prior.change lhs
  rw [same] at now
  exact .convert (.convert (.convert now ⟨_,.refl,rhs⟩) ⟨_,common,mid⟩)
    ⟨_,.refl,key_forward σ b⟩

-- Even when two constructors share all normalized indices, the final
-- predicate argument retains the constructor slot. A flow carrying a
-- different method's result cannot repair that mismatch.
private theorem atom_alias (env : Prefix) (k : Nat) (xs : List Raw) :
    aliases env 0 (apps (.atom k) xs) =
      apps (.atom k) (xs.map (aliases env 0)) := by
  have fixed : ∀ a, (spine (aliases env 0 a)).1 = .atom k →
      aliases env 0 (apps a xs) = apps (aliases env 0 a) (xs.map (aliases env 0)) := by
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons x xs ih =>
      intro a h
      have eq : aliases env 0 (.app a x) = .app (aliases env 0 a) (aliases env 0 x) := by
        rw [aliases]
        cases ea : aliases env 0 a <;> try rfl
        rw [ea] at h
        contradiction
      change aliases env 0 (apps (.app a x) xs) = _
      rw [ih _ (by rw [eq]; exact h),eq]
      rfl
  exact fixed (.atom k) rfl

private theorem head_key {σ : Eliminators.Signature} (fuel : σ.fuel = 0)
    (k : Nat) (xs : List Raw) :
    typeKey σ (apps (.atom k) xs) =
      apps (.atom k) (xs.map (indexKey ∘ aliases σ.env 0)) := by
  simp only [typeKey,fuel,atom_alias,spine_apps,spine,List.nil_append,List.map_map]

private theorem subject_head (env : Prefix) (k : Nat) (xs : List Raw) :
    (spine (indexKey (aliases env 0 (apps (.atom k) xs)))).1 = .atom k := by
  rw [atom_alias]
  generalize xs.map (aliases env 0) = ys
  cases h : parseIndex (apps (.atom k) ys) with
  | none => simp [indexKey,h,spine_apps,spine]
  | some v =>
    have eq := congrArg (fun t => (spine t).1) (parseIndex_iff.mp h)
    simp only [spine_apps,spine] at eq
    cases v <;> contradiction

theorem constructor_slot {p q : Nat} {is js xs ys : List Raw} {j k}
    (fuel : σ.fuel = 0)
    (actual : infer σ t = some (.app (apps (.atom p) is) (apps (.atom j) xs),u))
    (ok : check σ (.app (apps (.atom q) js) (apps (.atom k) ys)) t = some v) :
    j = k := by
  simp only [check,test,actual,Option.bind_some,fit,id_eq] at ok
  split at ok <;> try contradiction
  rename_i same
  rw [show Raw.app (apps (.atom p) is) (apps (.atom j) xs) =
        apps (.atom p) (is ++ [apps (.atom j) xs]) by simp [apps],
      show Raw.app (apps (.atom q) js) (apps (.atom k) ys) =
        apps (.atom q) (js ++ [apps (.atom k) ys]) by simp [apps],
      head_key fuel,head_key fuel] at same
  simp only [List.map_append,List.map_singleton,apps,List.foldl_append,List.foldl_cons,
    List.foldl_nil,Function.comp_apply] at same
  have eq := congrArg (fun a => (spine a).1) (Raw.app.inj same).2
  exact Raw.atom.inj ((subject_head σ.env j xs).symm.trans (eq.trans (subject_head σ.env k ys)))

#print axioms constructor_slot

private theorem leaf {r} (step : σ.infer t = some r) : Has σ t r.ty r.flow := by
  have plain : ∀ b, t ≠ .lam b := by rintro b rfl; simp [Signature.infer] at step
  exact .spine (by rw [Signature.check.eq_2 _ _ _ _ plain,step]; simp [Signature.fit,Signature.agrees])

private theorem feed_step {z : Raw} {u result}
    (fn : Has σ z a u) {accept : Raw → Option Flow}
    (arg : ∀ {expected w}, accept expected = some w → Has σ x expected w)
    (ok : feed (a,u) x accept = some result) :
    Has σ (.app z x) result.1 result.2 := by
  cases a <;> simp [feed,Signature.push,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,⟨w,got,rfl⟩,_,rfl⟩ := ok
  rw [show instantiate [] 0 _ = _ from (serial_parallel [] _).symm] at got
  exact .app fn (arg got)

theorem synthesized {r : Rules} (sound : r.Sound σ.env) (ok : synth r σ t = some (a,u)) : Has σ t a u := by
  induction t using synth.induct generalizing a u with
  | case1 l r ih ik =>
    simp [synth,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,left,_,_,right,_,rfl,rfl⟩ := ok
    exact .pair (ih left) (ik right)
  | case2 side t ih =>
    rw [synth] at ok
    obtain ⟨⟨ty,v⟩,step,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ty <;> try contradiction
    cases ok
    exact .project (ih step)
  | case3 f y ih ik =>
    rw [synth] at ok
    obtain ⟨⟨t,v⟩,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    apply feed_step (ih first) _ rest
    intro expected w witness
    split at witness
    · exact sound.introduced witness
    · rename_i result right
      obtain ⟨_,_⟩ := result
      exact (ik right).meets sound witness
  | case4 t pair proj app =>
    rw [synth.eq_4 r σ t pair proj app] at ok
    obtain ⟨e,step,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact leaf step

theorem tested {r : Rules} (sound : r.Sound σ.env) (ok : test r σ a t = some u) : Has σ t a u := by
  obtain ⟨⟨_,_⟩,read,yes⟩ := Option.bind_eq_some_iff.mp ok
  exact (synthesized sound read).meets sound yes

theorem inferred (ok : infer σ t = some (a,u)) : Has σ t a u := synthesized (plain _) ok

theorem checked (ok : check σ a t = some u) : Has σ t a u := tested (plain _) ok

-- Record whether synthesis or the expected product established an
-- operand. A constructor application cannot be a lambda introduction.
def Origin (r : Rules) (σ : Eliminators.Signature) (x : Raw) (u : Flow) :=
  ∃ a, synth r σ x = some (a,u) ∨ r.intro σ a x = some u

-- When a non-lambda argument falls through to introduction, recover
-- the synthesizer that actually checked it.
def Rules.Recover (r : Rules) :=
  ∀ {σ a t u}, (∀ b, t ≠ .lam b) → r.intro σ a t = some u →
    ∃ s ty, Rules.Sound s σ.env ∧ synth s σ t = some (ty,u)

theorem plain_recover : Rules.Recover {} := by
  intro σ a t u neutral hit
  cases t <;> first | contradiction | exact (neutral _ rfl).elim

-- Keep the expected domain of an argument even when its synthesized
-- type had to be converted. Substitution needs that exact comparison.
theorem application_read {r : Rules}
    (ok : synth r σ (.app t x) = some (a,u)) :
    ∃ q dom cod v w, synth r σ t = some (.pi q dom cod,v) ∧
      (test r σ dom x = some w ∨ r.intro σ dom x = some w) ∧
      a = instantiate [x] 0 cod ∧ u = .seq v (Quantitative.arg q w) ∧
      ∀ h z, synth r σ h = some (.pi q dom cod,z) →
        synth r σ (.app h x) = some (a,.seq z (Quantitative.arg q w)) := by
  rw [synth] at ok
  obtain ⟨⟨ty,v⟩,head,rest⟩ := Option.bind_eq_some_iff.mp ok
  let arg := fun a => match synth r σ x with
    | none => r.intro σ a x
    | some out => fit r σ a out
  change feed (ty,v) x arg = _ at rest
  cases ty <;> simp [feed,Signature.push,guard,Option.bind_eq_some_iff] at rest
  rename_i q dom cod
  obtain ⟨_,⟨w,accepted,rfl⟩,safe,rfl,rfl⟩ := rest
  refine ⟨_,_,_,_,_,head,?_,rfl,rfl,?_⟩
  · rw [←serial_parallel [] dom] at accepted
    unfold arg at accepted
    split at accepted
    · exact .inr accepted
    · next out hit => exact .inl (by rw [test,hit]; exact accepted)
  · intro h z same
    rw [synth,same]
    change feed (.pi q dom cod,z) x arg = _
    simp [feed,Signature.push,guard,accepted,safe,Spine.ty]

-- Expose the actual open operand once. Any replacement function
-- with that same product receives the same term, grade and flow.
theorem synth_application {r : Rules} (sound : r.Sound σ.env)
    (ok : synth r σ (.app t x) = some (a,u)) :
    ∃ q dom cod v w, synth r σ t = some (.pi q dom cod,v) ∧ Has σ x dom w ∧
      Origin r σ x w ∧ a = instantiate [x] 0 cod ∧ u = .seq v (Quantitative.arg q w) ∧
      ∀ h z, synth r σ h = some (.pi q dom cod,z) →
        synth r σ (.app h x) = some (a,.seq z (Quantitative.arg q w)) := by
  obtain ⟨q,dom,cod,v,w,head,arg,out,flow,replay⟩ := application_read ok
  refine ⟨q,dom,cod,v,w,head,?_,?_,out,flow,replay⟩
  · exact arg.elim (tested sound) sound.introduced
  · rcases arg with hit|intro
    · obtain ⟨⟨ty,_⟩,read,same⟩ := Option.bind_eq_some_iff.mp hit
      simp [fit] at same
      exact ⟨ty,.inl (same.2 ▸ read)⟩
    · exact ⟨dom,.inr intro⟩

theorem check_key (ok : check σ a t = some u) :
    ∃ ty, infer σ t = some (ty,u) ∧ typeKey σ ty = typeKey σ a := by
  obtain ⟨⟨ty,v⟩,hit,same⟩ := Option.bind_eq_some_iff.mp ok
  simp [fit] at same
  obtain ⟨eq,rfl⟩ := same
  exact ⟨ty,hit,eq⟩

theorem test_result {r : Rules} (ok : test r σ a t = some u) :
    ∃ ty, synth r σ t = some (ty,u) ∧
      ∀ h z, synth r σ h = some (ty,z) → test r σ a h = some z := by
  obtain ⟨⟨ty,v⟩,hit,same⟩ := Option.bind_eq_some_iff.mp ok
  simp [fit] at same
  obtain ⟨eq,rfl⟩ := same
  exact ⟨ty,hit,fun _ _ next => by simp [test,next,fit,eq]⟩

#print axioms synth_application
#print axioms test_result

def wrap (bs : Telescope) (u : Flow) :=
  bs.foldr (fun b rest => Quantitative.scope b.1 rest) u

def slots (bs : Telescope) := (bs.map Prod.fst).count Grade.one

theorem enteredAt {r : Rules} (sound : r.Sound σ.env) {bs : Telescope} {goal out : Raw}
    (endAt : (∀ b, t ≠ .lam b) ∨ ∀ q a b, goal ≠ .pi q a b)
    (ok : Signature.under (act r) σ (products bs goal) (closeLams bs.length t) =
      some (out,u)) :
    out = closeLams bs.length t ∧ Has σ out (products bs goal) u ∧
      ∃ v, u = wrap bs v ∧
        test r {σ with locals := bs.reverse ++ σ.locals} goal t = some v := by
  induction bs generalizing σ out u with
  | nil =>
    have plain : ∀ b, t ≠ .lam b := by
      rintro b rfl
      rcases endAt with stuck|stop
      · exact stuck b rfl
      · cases goal <;> first | exact stop _ _ _ rfl | simp [products,closeLams,Signature.under] at ok
    rw [List.length_nil,closeLams,Signature.under.eq_3 _ _ _ _ plain] at ok
    obtain ⟨flow,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨rfl,tested sound read,_,rfl,read⟩
  | cons b bs ih =>
    obtain ⟨q,a⟩ := b
    simp only [List.length_cons,closeLams] at ok
    change Signature.under (act r) σ (.pi q a (products bs goal)) _ = _ at ok
    rw [Signature.under] at ok
    obtain ⟨⟨_,_⟩,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨rfl,whole,v,rfl,inner⟩ := ih (σ:={σ with locals := (q,a)::σ.locals}) sound read
    exact ⟨rfl,.lam whole,v,rfl,by simpa using inner⟩

theorem enteredWith {r : Rules} (sound : r.Sound σ.env) {bs : Telescope} {p y out : Raw}
    (ok : Signature.under (act r) σ (products bs (.app p y)) (closeLams bs.length t) =
      some (out,u)) :
    out = closeLams bs.length t ∧ Has σ out (products bs (.app p y)) u ∧
      ∃ v, u = wrap bs v ∧
        test r {σ with locals := bs.reverse ++ σ.locals} (.app p y) t = some v :=
  enteredAt sound (.inr (by simp)) ok

theorem unbind {bs : Telescope} {r s : Usage.Env} (ok : run (wrap bs u) r = some s) :
    run u (List.replicate (slots bs) true ++ r) =
      some (List.replicate (slots bs) false ++ s) := by
  induction bs generalizing r s with
  | nil => exact ok
  | cons b bs ih =>
    obtain ⟨q,a⟩ := b
    cases q
    · simpa [slots] using ih ok
    · simpa [slots,List.replicate_succ'] using ih (Usage.open_binder ok)
    · simpa [slots] using ih ok

def conclusion (s : Source) := Raw.app (apps (.atom (predicateKey s.h)) s.indices) s.subject

structure InScope (σ : Eliminators.Signature) (bs : Telescope)
    (target body : Raw) (u : Flow) : Prop where
  full : Has σ (closeLams bs.length body) (products bs target) u
  under : ∃ v, u = wrap bs v ∧
    Has {σ with locals := bs.reverse ++ σ.locals} body target v ∧
    (∀ tail, run v (List.replicate (slots bs) true ++ tail) =
      some (List.replicate (slots bs) false ++ tail)) ∧
    ∀ x, Path v x → ∀ i < slots bs, x i = 1

theorem scoped_with {r : Rules} (sound : r.Sound σ.env) {bs : Telescope} {p y body}
    (read : under r σ (products bs (.app p y)) (closeLams bs.length body) = some u)
    (paid : ∀ tail, run u tail = some tail) : InScope σ bs (.app p y) body u := by
  obtain ⟨⟨out,_⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨eq,whole,v,same,inner⟩ := enteredWith sound hit
  rw [same] at paid
  have direct := fun tail => unbind (paid tail)
  refine ⟨by rw [←eq]; exact whole,v,same,tested sound inner,direct,?_⟩
  intro x path i limit
  simpa [units,List.getElem?_replicate,limit] using balance (direct []) path i

abbrev AtScope (s : Source) (g : Graph) := InScope (signature s g) s.scope (conclusion s)

theorem scoped_check {s : Source} {g : Graph} {body}
    (goal : g.goal = s.goal)
    (read : checkUnder s g (closeLams s.scope.length body) = some u)
    (paid : ∀ tail, run u tail = some tail) : AtScope s g body u := by
  unfold checkUnder at read
  rw [goal] at read
  exact scoped_with (plain _) read paid

#print axioms synthesized
#print axioms tested
#print axioms scoped_with
#print axioms Graph.declared
#print axioms inferred
#print axioms checked
#print axioms enteredWith
#print axioms scoped_check
end Replay
end No.EventText.Subject

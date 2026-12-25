import RawSpine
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
private def key (σ : Eliminators.Signature) (a : Raw) :=
  let (h,xs) := spine (aliases σ.env σ.fuel a)
  apps h (xs.map indexKey)

private theorem key_forward (σ : Eliminators.Signature) (a : Raw) :
    Forward σ.env a (key σ a) := by
  refine .trans (aliases_forward σ.env σ.fuel a) ?_
  generalize step : aliases σ.env σ.fuel a = t
  unfold key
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

private def fit (σ : Eliminators.Signature) (a : Raw) (out : Raw × Flow) : Option Flow :=
  if key σ out.1 = key σ a then some out.2 else none

private def feed (f : Raw × Flow) (x : Raw) (arg : Raw → Option Flow) : Option (Raw × Flow) := do
  let next ← Signature.push ⟨f.1,[],f.2⟩ x arg
  guard (CoreReduct.fitsFields next.rest [x])
  return (next.ty,next.flow)

-- Ordinary leaves and lambda operands use the existing signature
-- checker. A projected method inherits both arms' shared flow.
def infer (σ : Eliminators.Signature) : Raw → Option (Raw × Flow)
  | .pair l r => do
    let (a,u) ← infer σ l
    let (b,v) ← infer σ r
    guard (CoreReduct.fitsFields (.both a b) [])
    return (.both a b,.alt u v)
  | .proj side t => do
    let (.both a b,u) ← infer σ t | failure
    return (if side then a else b,u)
  | .app f x => do
    let head ← infer σ f
    feed head x fun a => match x with
      | .lam _ => σ.check a x
      | _ => (infer σ x).bind (fit σ a)
  | t => do
    let e ← σ.infer t
    return (e.ty,e.flow)

def check (σ : Eliminators.Signature) (goal t : Raw) :=
  (infer σ t).bind (fit σ goal)

def action : Eliminators.Signature.Action := fun σ goal t => do
  return (t,← check σ goal t)

def checkUnder (s : Source) (g : Graph) (t : Raw) :=
  (Signature.under action (signature s g) g.goal t).map Prod.snd

-- The base rule reuses the existing quantitative spine checker.
-- Additional rules carry the actual grade through every application.
inductive Has : Eliminators.Signature → Raw → Raw → Flow → Prop where
  | spine : σ.check a t = some u → Has σ t a u
  | pair : Has σ l a u → Has σ r b v → Has σ (.pair l r) (.both a b) (.alt u v)
  | project : Has σ t (.both a b) u →
      Has σ (.proj side t) (if side then a else b) u
  | app : Has σ f (.pi q a b) u → Has σ x a v →
      Has σ (.app f x) (instantiate [x] 0 b) (.seq u (Quantitative.arg q v))
  | lam : Has {σ with locals := (q,a)::σ.locals} t b u →
      Has σ (.lam t) (.pi q a b) (Quantitative.scope q u)
  | convert : Has σ t a u → Join σ.env a b → Has σ t b u

variable {σ : Eliminators.Signature} {a b t x : Raw} {u v : Flow}

private theorem Has.meets (src : Has σ t a u)
    (ok : fit σ b (a,u) = some v) : Has σ t b v := by
  simp [fit] at ok
  obtain ⟨same,rfl⟩ := ok
  exact .convert src ⟨_,key_forward σ a,by rw [same]; exact key_forward σ b⟩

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
    key σ (apps (.atom k) xs) =
      apps (.atom k) (xs.map (indexKey ∘ aliases σ.env 0)) := by
  simp only [key,fuel,atom_alias,spine_apps,spine,List.nil_append,List.map_map]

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
  simp only [check,actual,Option.bind_some,fit] at ok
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
  exact .spine (by rw [Signature.check.eq_2 _ _ _ plain,step]; simp [Signature.fit,Signature.agrees])

private theorem feed_step {z : Raw} {u result}
    (fn : Has σ z a u) {accept : Raw → Option Flow}
    (arg : ∀ {expected w}, accept expected = some w → Has σ x expected w)
    (ok : feed (a,u) x accept = some result) :
    Has σ (.app z x) result.1 result.2 := by
  cases a <;> simp [feed,Signature.push,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,⟨w,got,rfl⟩,_,rfl⟩ := ok
  rw [show instantiate [] 0 _ = _ from (serial_parallel [] _).symm] at got
  exact .app fn (arg got)

theorem inferred (ok : infer σ t = some (a,u)) : Has σ t a u := by
  induction t using infer.induct generalizing a u with
  | case1 l r ih ik =>
    simp [infer,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,left,_,_,right,_,rfl,rfl⟩ := ok
    exact .pair (ih left) (ik right)
  | case2 side t ih =>
    rw [infer] at ok
    obtain ⟨⟨ty,v⟩,step,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ty <;> try contradiction
    cases ok
    exact .project (ih step)
  | case3 f y ih ik =>
    rw [infer] at ok
    obtain ⟨⟨t,v⟩,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    apply feed_step (ih first) _ rest
    intro expected w witness
    split at witness
    · exact .spine witness
    · obtain ⟨⟨_,_⟩,right,yes⟩ := Option.bind_eq_some_iff.mp witness
      exact (ik right).meets yes
  | case4 t pair proj app =>
    rw [infer.eq_4 σ t pair proj app] at ok
    obtain ⟨e,step,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact leaf step

theorem checked (ok : check σ a t = some u) : Has σ t a u := by
  obtain ⟨⟨_,_⟩,read,yes⟩ := Option.bind_eq_some_iff.mp ok
  exact (inferred read).meets yes

def wrap (bs : Telescope) (u : Flow) :=
  bs.foldr (fun b rest => Quantitative.scope b.1 rest) u

def slots (bs : Telescope) := (bs.map Prod.fst).count Grade.one

theorem entered {bs : Telescope} {p y out : Raw}
    (ok : Signature.under action σ (products bs (.app p y)) (closeLams bs.length t) =
      some (out,u)) :
    out = closeLams bs.length t ∧ Has σ out (products bs (.app p y)) u ∧
      ∃ v, u = wrap bs v ∧
        check {σ with locals := bs.reverse ++ σ.locals} (.app p y) t = some v := by
  induction bs generalizing σ out u with
  | nil =>
    have plain : ∀ b, t ≠ .lam b := by
      rintro b rfl
      simp [products,closeLams,Signature.under] at ok
    rw [List.length_nil,closeLams,Signature.under.eq_3 _ _ _ _ plain] at ok
    obtain ⟨flow,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨rfl,checked read,_,rfl,read⟩
  | cons b bs ih =>
    obtain ⟨q,a⟩ := b
    simp only [List.length_cons,closeLams] at ok
    change Signature.under action σ (.pi q a (products bs (.app p y))) _ = _ at ok
    rw [Signature.under] at ok
    obtain ⟨⟨_,_⟩,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨rfl,whole,v,rfl,inner⟩ := ih read
    exact ⟨rfl,.lam whole,v,rfl,by simpa using inner⟩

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

structure AtScope (s : Source) (g : Graph) (body : Raw) (u : Flow) : Prop where
  full : Has (signature s g) (closeLams s.scope.length body) g.goal u
  under : ∃ v, u = wrap s.scope v ∧
    Has {signature s g with locals := s.scope.reverse} body (conclusion s) v ∧
    (∀ tail, run v (List.replicate (slots s.scope) true ++ tail) =
      some (List.replicate (slots s.scope) false ++ tail)) ∧
    ∀ x, Path v x → ∀ i < slots s.scope, x i = 1

theorem scoped_check {s : Source} {g : Graph} {body}
    (goal : g.goal = s.goal)
    (read : checkUnder s g (closeLams s.scope.length body) = some u)
    (paid : ∀ tail, run u tail = some tail) : AtScope s g body u := by
  unfold checkUnder at read
  rw [goal] at read
  obtain ⟨⟨out,_⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨eq,whole,v,same,inner⟩ := entered hit
  have valid := checked inner
  rw [same] at paid
  have direct := fun tail => unbind (paid tail)
  refine ⟨by rw [goal,←eq]; exact whole,v,same,?_,direct,?_⟩
  · simpa [signature] using valid
  · intro x path i limit
    simpa [units,List.getElem?_replicate,limit] using balance (direct []) path i

#print axioms Graph.declared
#print axioms inferred
#print axioms checked
#print axioms entered
#print axioms scoped_check
end Replay
end No.EventText.Subject

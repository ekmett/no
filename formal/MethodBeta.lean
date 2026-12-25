import CoreSelection
import GradedPreservation

/- Method beta after case dispatch. Raw variables count every lexical
   binder. Term variables count objects only. Keep the graph expansion,
   including all erased arguments, on the raw side of this square. -/
namespace No.EventText.CoreReduct
open Core
open Explicit (Raw)
open Eliminators (lift instantiate)

-- A true entry binds an object. A false entry binds a type.
inductive Slot : List Bool → Nat → Nat → Prop where
  | here : Slot (true::ks) 0 0
  | term : Slot ks i j → Slot (true::ks) (i+1) (j+1)
  | type : Slot ks i j → Slot (false::ks) (i+1) j

-- Readback at Core's erasure level. The introduction and application
-- of types are visible in Raw, absent in Core.Term.
inductive Erasure : List Bool → Raw → Term → Prop where
  | var : Slot ks i j → Erasure ks (.var i) (.var j)
  | global : Erasure ks (.atom (objectKey i)) (.var (ks.count true + i))
  | lam : Erasure (true::ks) x t → Erasure ks (.lam x) (.lam t)
  | intro : Erasure (false::ks) x t → Erasure ks (.lam x) t
  | app : Erasure ks f t → Erasure ks x u → Erasure ks (.app f x) (.app t u)
  | inst : Erasure ks f t → Erasure ks (.app f x) t
  | pair : Erasure ks x t → Erasure ks y u → Erasure ks (.pair x y) (.pair t u)
  | proj : Erasure ks x t → Erasure ks (.proj side x) (.proj side t)
  | inj : Erasure ks x t → Erasure ks (.inj side x) (.inj side t)
  | cases : Erasure ks x t → Erasure ks y u → Erasure ks z v →
      Erasure ks (.cases x y z) (.cases t u v)

private theorem slot {cs : Explicit.Ctx} {i : Nat} {a} (hit : cs[i]? = some (some a)) :
    Slot (cs.map Option.isSome) i (CheckEvents.rank cs i) := by
  induction cs generalizing i with
  | nil => simp at hit
  | cons z cs ih =>
    cases i with
    | zero => simp at hit; subst z; exact .here
    | succ i =>
      cases z with
      | none => exact .type (ih hit)
      | some _ => exact .term (ih hit)

private theorem all_slots (cs : Explicit.Ctx) :
    (cs.map Option.isSome).count true = (cs.filterMap id).length := by
  induction cs with
  | nil => rfl
  | cons a cs ih => cases a <;> simp [ih]

theorem slots_under (cs : Explicit.Ctx) :
    (Explicit.under cs).map Option.isSome = false :: cs.map Option.isSome := by
  simp [Explicit.under,Function.comp_def]

variable {s : Signature} {g : Graph}

private theorem fromGraph {cs i e n t}
    (source : CheckEvents.Reads (g.statement s) cs i e) (expanded : g.expand n i = some t) :
    Erasure (cs.map Option.isSome) t (erase e) := by
  induction source generalizing n t <;> cases n <;> try contradiction
  all_goals simp only [Graph.statement] at *
  all_goals simp_all only [Graph.expand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq]

  case var.succ hit n => cases expanded; exact .var (slot hit)
  case global.succ => cases expanded; rw [← all_slots]; exact .global
  case lam.succ ih n | intro.succ ih n | fst.succ ih n | snd.succ ih n |
       inl.succ ih n | inr.succ ih n =>
    obtain ⟨_,part,rfl⟩ := expanded
    first | exact .lam (ih part) | exact .intro (slots_under _ ▸ ih part) | exact .proj (ih part)
          | exact .inj (ih part)
  case pair.succ left right n | app.succ left right n =>
    obtain ⟨_,x,_,y,rfl⟩ := expanded
    first | exact .pair (left x) (right y) | exact .app (left x) (right y)
  case inst.succ ih n =>
    obtain ⟨_,x,_,_,rfl⟩ := expanded
    exact .inst (ih x)
  case cases.succ subject left right n =>
    obtain ⟨_,x,_,y,_,z,rfl⟩ := expanded
    exact .cases (subject x) (left y) (right z)

theorem At.erasure {cs t e} (src : At s g cs t e) :
    Erasure (cs.map Option.isSome) t (erase e) := by
  induction src with
  | source expansion read => exact fromGraph read expansion
  | lam _ ih => exact .lam ih
  | intro _ ih => exact .intro (slots_under _ ▸ ih)
  | cases _ _ _ i j k => exact .cases i j k
  | fst _ ih | snd _ ih => exact .proj ih
  | app _ _ i j => exact .app i j
  | inst _ _ _ i => exact .inst i

-- Lifting and substitution use the same traversal. Only the rule for
-- reading a variable changes. Type entries shift no object addresses.
private def edit (x : Option Raw) :=
  match x with
  | none => lift 1
  | some y => instantiate [y]

private theorem Erasure.map {α : Type} (x : Option Raw) (read : α → Nat → Term)
    (step : α → α) (R : List Bool → List Bool → Nat → α → Prop)
    (entry : ∀ {ks ms d σ i j}, R ks ms d σ → Slot ks i j →
      Erasure ms (edit x d (.var i)) (read σ j))
    (const : ∀ {ks ms d σ}, R ks ms d σ → ∀ i, read σ (ks.count true + i) = .var (ms.count true + i))
    (term : ∀ {ks ms d σ}, R ks ms d σ → R (true::ks) (true::ms) (d+1) (step σ))
    (type : ∀ {ks ms d σ}, R ks ms d σ → R (false::ks) (false::ms) (d+1) σ)
    {ks a t ms d σ} (h : Erasure ks a t) (ok : R ks ms d σ) :
    Erasure ms (edit x d a) (walk read step σ t) := by
  induction h generalizing ms d σ with
  | var hit => exact entry ok hit
  | global =>
    rw [walk,const ok]
    cases x <;> exact .global
  | lam _ ih => cases x <;> exact .lam (ih (term ok))
  | intro _ ih => cases x <;> exact .intro (ih (type ok))
  | app _ _ left right => cases x <;> exact .app (left ok) (right ok)
  | inst _ ih => cases x <;> exact .inst (ih ok)
  | pair _ _ left right => cases x <;> exact .pair (left ok) (right ok)
  | proj _ ih => cases x <;> exact .proj (ih ok)
  | inj _ ih => cases x <;> exact .inj (ih ok)
  | cases _ _ _ i j k => cases x <;> exact .cases (i ok) (j ok) (k ok)

private structure Rename (ks ms : List Bool) (d : Nat) (σ : Nat → Nat) : Prop where
  entry : ∀ {i j}, Slot ks i j → ∃ k, lift 1 d (.var i) = .var k ∧ Slot ms k (σ j)
  outer : ∀ i, σ (ks.count true + i) = ms.count true + i

private theorem next_slot {d i k} (eq : lift 1 d (.var i) = .var k) :
    lift 1 (d+1) (.var (i+1)) = .var (k+1) := by
  by_cases low : i < d <;> simp [lift,low] at eq ⊢ <;> omega

private theorem Rename.term {ks ms d σ} (h : Rename ks ms d σ) :
    Rename (true::ks) (true::ms) (d+1) (liftIndex σ) := by
  constructor
  · rintro _ _ hit
    cases hit with
    | here => exact ⟨0,by simp [lift],.here⟩
    | @term _ i j found =>
      obtain ⟨k,eq,next⟩ := h.entry found
      exact ⟨k+1,next_slot eq,.term next⟩
  · intro i
    simp only [List.count_cons_self,Nat.add_right_comm _ 1 i,liftIndex,h.outer]

private theorem Rename.type {ks ms d σ} (h : Rename ks ms d σ) :
    Rename (false::ks) (false::ms) (d+1) σ := by
  constructor
  · rintro _ _ hit
    cases hit with
    | @type _ i j found =>
      obtain ⟨k,eq,next⟩ := h.entry found
      exact ⟨k+1,next_slot eq,.type next⟩
  · simpa using h.outer

private theorem Erasure.rename {ks ms a t d σ} (h : Erasure ks a t) (ren : Rename ks ms d σ) :
    Erasure ms (lift 1 d a) (walk (fun σ i => .var (σ i)) liftIndex σ t) := by
  refine Erasure.map none (fun σ i => .var (σ i)) liftIndex Rename ?_ ?_
    Rename.term Rename.type h ren
  · intro _ _ _ _ _ _ ok hit
    obtain ⟨_,eq,next⟩ := ok.entry hit
    rw [edit,eq]
    exact .var next
  · exact fun h i => congrArg Term.var (h.outer i)

theorem Erasure.weaken {ks a t} (h : Erasure ks a t) : Erasure (true::ks) (lift 1 0 a) (shift t) :=
  h.rename (σ:=Nat.succ) ⟨fun hit => ⟨_,by simp [lift], .term hit⟩,fun i => by simp [Nat.add_right_comm]⟩

theorem Erasure.weakenTy {ks a t} (h : Erasure ks a t) : Erasure (false::ks) (lift 1 0 a) t := by
  have ident (u : Term) : walk (fun σ i => .var (σ i)) liftIndex id u = u := by
    have h : liftIndex id = id := by funext i; cases i <;> rfl
    induction u <;> simp_all [walk]
  rw [← ident t]
  exact h.rename ⟨fun hit => ⟨_,by simp [lift], .type hit⟩,fun i => by simp⟩

private structure Replace (x : Raw) (ks ms : List Bool) (d : Nat) (σ : Nat → Term) : Prop where
  entry : ∀ {i j}, Slot ks i j → Erasure ms (instantiate [x] d (.var i)) (σ j)
  outer : ∀ i, σ (ks.count true + i) = .var (ms.count true + i)

private theorem next_inst (x : Raw) (i d : Nat) :
    instantiate [x] (d+1) (.var (i+1)) = lift 1 0 (instantiate [x] d (.var i)) := by
  by_cases h : i < d
  · simp [instantiate,h,lift]
  · simp only [instantiate,Nat.succ_lt_succ_iff,h,if_false,Nat.succ_sub_succ_eq_sub]
    exact (Eliminators.lift_comp _ 1 d 0 0 (by omega)).symm

private theorem Replace.term {x ks ms d σ} (h : Replace x ks ms d σ) :
    Replace x (true::ks) (true::ms) (d+1) (liftTerm σ) := by
  constructor
  · rintro _ _ hit
    cases hit with
    | here => simp only [instantiate,Nat.zero_lt_succ,if_true]; exact .var .here
    | term found => rw [next_inst]; exact (h.entry found).weaken
  · intro i
    simp only [List.count_cons_self,Nat.add_right_comm _ 1 i,liftTerm,h.outer]
    rfl

private theorem Replace.type {x ks ms d σ} (h : Replace x ks ms d σ) :
    Replace x (false::ks) (false::ms) (d+1) σ := by
  constructor
  · rintro _ _ hit
    cases hit with
    | type found => rw [next_inst]; exact (h.entry found).weakenTy
  · simpa using h.outer

-- Keep the binder prefix exposed until all fields have been consumed.
-- The role list and argument list follow application order.
inductive Formal : List Bool → List Bool → Raw → Term → Prop where
  | stop : Erasure ks b u → Formal ks [] b u
  | term : Formal (true::ks) rs b u → Formal ks (true::rs) (.lam b) (.lam u)
  | type : Formal (false::ks) rs b u → Formal ks (false::rs) (.lam b) u

inductive Actual (ks : List Bool) : List Raw → List (Option Term) → Prop where
  | nil : Actual ks [] []
  | term : Erasure ks x t → Actual ks xs ys → Actual ks (x::xs) (some t::ys)
  | type : Actual ks xs ys → Actual ks (x::xs) (none::ys)

def applyArgs (u : Term) : List (Option Term) → Term
  | [] => u
  | some t::ys => applyArgs (.app u t) ys
  | none::ys => applyArgs u ys

def betaRaw (f : Raw) : List Raw → Option Raw
  | [] => some f
  | x :: xs =>
    match f with
    | .lam b => betaRaw (instantiate [x] 0 b) xs
    | _ => none

def betaTerm (u : Term) : List (Option Term) → Option Term
  | [] => some u
  | none :: xs => betaTerm u xs
  | some x :: xs =>
    match u with
    | .lam b => betaTerm (Core.subst x b) xs
    | _ => none

-- Work under the remaining mixed binders without dropping their roles.
-- Once the prefix ends, the ordinary erasure traversal handles the body.
private theorem Formal.replace {ks rs b t x ms d σ} (head : Formal ks rs b t)
    (act : Replace x ks ms d σ) :
    Formal ms rs (instantiate [x] d b) (walk (fun σ i => σ i) liftTerm σ t) := by
  induction head generalizing ms d σ with
  | stop body =>
    exact .stop (Erasure.map (α:=Nat → Term) (some x) (fun σ i => σ i) liftTerm (Replace x)
      (fun h => h.entry) (fun h => h.outer) Replace.term Replace.type body act)
  | term _ ih => exact .term (ih act.term)
  | type _ ih => exact .type (ih act.type)

theorem Formal.subst {ks rs x u b t} (body : Formal (true::ks) rs b t) (arg : Erasure ks x u) :
    Formal ks rs (instantiate [x] 0 b) (Core.subst u t) := by
  unfold Core.subst
  refine body.replace ?_
  constructor
  · rintro i j hit
    cases hit with
    | here => simpa [instantiate,Eliminators.read] using arg
    | term hit => simpa [instantiate,Eliminators.read] using Erasure.var hit
  · intro i
    simp only [List.count_cons_self,Nat.add_right_comm _ 1 i]

-- Instantiating an erased binder changes the raw argument spine.
-- The corresponding substitution on term variables is the identity.
theorem Formal.substTy {ks rs b t} (body : Formal (false::ks) rs b t) (x : Raw) :
    Formal ks rs (instantiate [x] 0 b) t := by
  have idSub (a : Term) : walk (fun σ i => σ i) liftTerm Term.var a = a := by
    have eq : liftTerm Term.var = Term.var := by funext i; cases i <;> rfl
    induction a <;> simp_all [walk]
  rw [← idSub t]
  refine body.replace ?_
  constructor
  · rintro i j hit
    cases hit with
    | type hit => simpa [instantiate,Eliminators.read] using Erasure.var hit
  · simp

theorem Erasure.subst {ks x u b t} (body : Erasure (true::ks) b t) (arg : Erasure ks x u) :
    Erasure ks (instantiate [x] 0 b) (Core.subst u t) := by
  cases (Formal.stop body).subst arg
  assumption

theorem Erasure.substTy {ks b t} (body : Erasure (false::ks) b t) (x : Raw) :
    Erasure ks (instantiate [x] 0 b) t := by
  cases (Formal.stop body).substTy x
  assumption

private theorem through {a b} (step : Reduce a b) (ys : List (Option Term)) :
    Reduce (applyArgs a ys) (applyArgs b ys) := by
  induction ys generalizing a b with
  | nil => exact step
  | cons field ys ih =>
    cases field with
    | none => exact ih step
    | some => exact ih (.app step .same)

-- Each object argument contributes exactly one step under the later
-- applications. Type arguments consume raw binders and no object step.
theorem Formal.apply {ks ys f e xs}
    (head : Formal ks (ys.map Option.isSome) f e) (args : Actual ks xs ys) :
    ∃ x u, betaRaw f xs = some x ∧ betaTerm e ys = some u ∧
      Erasure ks x u ∧ Core.Steps (applyArgs e ys) u := by
  induction args generalizing f e with
  | nil =>
    cases head with
    | stop body => exact ⟨_,_,rfl,rfl,body,.refl⟩
  | @term x t xs ys field _ ih =>
    cases head with
    | term body =>
      obtain ⟨_,_,raw,term,erased,steps⟩ := ih (body.subst field)
      exact ⟨_,_,raw,term,erased,.more (through .beta ys) steps⟩
  | @type xs ys x _ ih =>
    cases head with
    | type body =>
      obtain ⟨_,_,raw,term,erased,steps⟩ := ih (body.substTy x)
      exact ⟨_,_,raw,term,erased,steps⟩

#print axioms Formal.apply
#print axioms At.erasure
#print axioms Erasure.subst
#print axioms Erasure.substTy
end No.EventText.CoreReduct

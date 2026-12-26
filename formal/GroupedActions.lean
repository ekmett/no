import GroupedEnvironment
import ModuleGroupedPlan
import RefineClosed

/- Check a single visible chain of linear class calls. The intermediate
   sort is read from each application and checked on both sides. Bare
   dispatches keep their original slots. No plan search is involved. -/
namespace No.GroupedActions
set_option autoImplicit false
open EventText.ModuleClassAssembly.Grouped (Assembly)
open ModuleClassDeclarations.Grouped (Certificate)
open ModuleGroupedPlan (Access Call Legal)
open ClassEvaluation.Grouped (environment)
open ModuleClassPath (erase)
open ModuleClassTransitions (stateTy fuelPerAction)
open Foundation (Samples)
open Explicit (Raw)
open Index (Proof Ty)
open Eliminators (Forward Scoped instantiate refs)
open RefineClosed (length run)

variable {a : Assembly} {c : Certificate a} {n x y : Nat} {f t : Proof}

theorem closed {m : Nat} {ts ds : List Nat} (h : ClassDispatch.Applied m ts ds f)
    (head : n ≤ m) (offset : ∀ j ∈ ds, n ≤ j) : Scoped 0 (erase n f) := by
  induction h with
  | head => simp [erase,Nat.not_lt.mpr head,Scoped,refs]
  | @carrier ts f k b _ ih =>
    have prev := ih offset
    cases k <;> simpa [erase,EventText.Form.dataRaw,Scoped,refs] using prev
  | @evidence ts ds f d _ _ ih =>
    have le := offset d (by simp)
    have prev := ih (fun j h => offset j (List.mem_append_left _ h))
    simpa [erase,Nat.not_lt.mpr le,Scoped,refs] using prev

def action (x y : Nat) := Ty.arr .one (stateTy x) (stateTy y)

structure Authorized (a : Assembly) (c : Certificate a) (n x y : Nat) (f : Proof) : Prop where
  called : ∃ row k ds, Call a c n row k ds f
  exactType : ∃ head : ModuleGroupedPlan.Specialized a c n, head.ty = action x y ∧ head.term = f
  closed : Scoped 0 (erase n f)

theorem Authorized.legal (ok : Authorized a c n x y f) : Legal a c n true f := by
  obtain ⟨_,_,_,hit⟩ := ok.called
  exact .call hit

private def authorize (index : Access a c) (n x y : Nat) (f : Proof) :
    Option (PLift (Authorized a c n x y f)) := do
  let (i,[k],_) ← ClassDispatch.trace f | failure
  guard (n ≤ i)
  let head ← index.dispatch n (i-n) k
  if eq : head.ty = action x y ∧ head.term = f then
    have chosen := eq.2 ▸ head.call
    have safe : Scoped 0 (erase n f) := by
      obtain ⟨row,carrier,ds,call⟩ := chosen
      obtain ⟨s,valid⟩ := call.direct
      exact closed (ClassDispatch.trace_iff.mp call.trace) (Nat.le_add_right ..)
        (fun _ mem => (s.allowed_iff.mp valid _ mem).1)
    return ⟨chosen,⟨head,eq⟩,safe⟩
  failure

inductive Chain (a : Assembly) (c : Certificate a) (x : Nat) : Nat → Proof → Prop where
  | input : Chain a c x x (.localVar 0)
  | step {f t : Proof} {z y : Nat} : Authorized a c 1 z y f → Chain a c x z t →
      Chain a c x y (.app .one (stateTy z) f t)

private def recognize (index : Access a c) (x : Nat) :
    (y : Nat) → (t : Proof) → Option (PLift (Chain a c x y t))
  | y,.localVar 0 =>
    if eq : x = y then some ⟨eq ▸ Chain.input⟩ else none
  | y,.app .one (.base (.atom z)) f t => do
    let ok ← authorize index 1 z y f
    let earlier ← recognize index x z t
    return ⟨.step ok.down earlier.down⟩
  | _,_ => none

theorem Chain.legal (r : Chain a c x y t) : Legal a c 1 (ModuleClassHeads.active t) t := by
  induction r with
  | input => exact .bound (by decide)
  | step auth _ ih =>
    rw [ModuleClassHeads.active,auth.legal.isActive]
    exact .app auth.legal ih

theorem Chain.forward {u : Nat} {v : Raw} {fuel : Nat} (r : Chain a c x y t)
    (result : run (environment a.bundle) fuel (.atom u) t = some v) :
    Forward (environment a.bundle) (.app (.lam (erase 1 t)) (.atom u)) v := by
  apply Forward.trans .beta
  induction r generalizing v with
  | input =>
    cases result
    exact .refl
  | @step f t z y auth _ ih =>
    obtain ⟨w,prior,moved⟩ := Option.bind_eq_some_iff.mp result
    rw [erase,instantiate,auth.closed.instantiate_fixed]
    exact .trans (.app .refl (ih prior)) (ClassEvaluation.forward moved)

-- Charge each dispatch at every leaf, including repeated observations.
def observe (samples : Samples Nat) (n : Nat) (apply : Nat → Raw → Option Raw) : Bool :=
  let points := samples.pairs
  let fuel := fuelPerAction (n * points.length)
  points.all fun xy => decide (apply fuel (.atom xy.1) = some (.atom xy.2))

variable {samples : Samples Nat} {apply : Nat → Raw → Option Raw}

theorem budget (hit : observe samples n apply) :
    ∃ fuel, fuel ≤ 256 ∧ (n * samples.pairs.length) * fuel ≤ 16384 ∧
      ∀ p ∈ samples.pairs, apply fuel (.atom p.1) = some (.atom p.2) := by
  obtain ⟨each,total⟩ := ModuleClassTransitions.fuel_budget (n * samples.pairs.length)
  exact ⟨_,each,total,by simpa [observe,List.all_eq_true] using hit⟩

inductive Observed (a : Assembly) (c : Certificate a) (x y : Nat) (samples : Samples Nat) :
    Proof → Prop where
  | chain {t : Proof} : 0 < length t → Chain a c x y t →
      observe samples (length t) (fun fuel u => run (environment a.bundle) fuel u t) →
      Observed a c x y samples (.lam .one t)
  | bare {f : Proof} : Authorized a c 0 x y f →
      observe samples 1 (fun fuel u =>
        ClassEvaluation.reduce (environment a.bundle) fuel (.app (erase 0 f) u)) →
      Observed a c x y samples f

structure Witness (a : Assembly) (c : Certificate a) (x y : Nat) (samples : Samples Nat)
    (e : Proof) : Prop where
  goal : Index.normal c.target = action x y
  typed : Index.verify (c.declarations.map Index.normal) (action x y) e
  observed : Observed a c x y samples e

theorem Observed.forward (w : Observed a c x y samples f) :
    ∀ p ∈ samples.pairs, Forward (environment a.bundle)
      (.app (erase 0 f) (.atom p.1)) (.atom p.2) := by
  intro p mem
  cases w with
  | chain _ r ok =>
    obtain ⟨_,_,_,done⟩ := budget ok
    exact r.forward (done p mem)
  | bare _ ok =>
    obtain ⟨_,_,_,done⟩ := budget ok
    exact ClassEvaluation.forward (done p mem)

theorem Observed.legal (w : Observed a c x y samples f) : Legal a c 0 true f := by
  cases w with
  | chain pos r _ =>
    cases r with
    | input => contradiction
    | step auth earlier =>
      exact .lam (by
        have h := (Chain.step auth earlier).legal
        rw [ModuleClassHeads.active,auth.legal.isActive,Bool.true_or] at h
        exact h)
  | bare auth _ => exact auth.legal

theorem Witness.forward (w : Witness a c x y samples f) :
    ∀ p ∈ samples.pairs, Forward (environment a.bundle)
      (.app (erase 0 f) (.atom p.1)) (.atom p.2) := w.observed.forward

theorem Witness.legal (w : Witness a c x y samples f) : Legal a c 0 true f :=
  w.observed.legal

private def replay (a : Assembly) (c : Certificate a) (x y : Nat) (samples : Samples Nat)
    (f : Proof) (env : Eliminators.Prefix) (fixed : env = environment a.bundle) :
    Option (PLift (Observed a c x y samples f)) := do
  let index := ModuleGroupedPlan.access a c
  match f with
  | .lam .one t =>
    let n := length t
    if pos : 0 < n then
      let h ← recognize index x y t
      if ok : observe samples n (fun fuel u => run env fuel u t) then
        return ⟨.chain pos h.down (by rwa [← fixed])⟩
    failure
  | f =>
    let auth ← authorize index 0 x y f
    if ok : observe samples 1 (fun fuel u => ClassEvaluation.reduce env fuel (.app (erase 0 f) u)) then
      return ⟨.bare auth.down (by rwa [← fixed])⟩
    failure

def evaluateUsing (a : Assembly) (c : Certificate a) (x y : Nat) (samples : Samples Nat)
    (e : Proof) (env : Eliminators.Prefix) (fixed : env = environment a.bundle) :
    Option (PLift (Witness a c x y samples e)) := do
  if ok : Index.normal c.target = action x y ∧
      Index.verify (c.declarations.map Index.normal) (action x y) e then
    return ⟨ok.1,ok.2,(← replay a c x y samples e env fixed).down⟩
  failure

def evaluate (a : Assembly) (c : Certificate a) (x y : Nat) (samples : Samples Nat)
    (e : Proof) : Option (PLift (Witness a c x y samples e)) :=
  evaluateUsing a c x y samples e (environment a.bundle) rfl

#print axioms evaluateUsing
#print axioms budget
#print axioms Witness.forward
#print axioms Witness.legal
#print axioms evaluate
end No.GroupedActions

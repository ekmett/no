import MixedPath
import MixedHead
import MixedTyping
import CallerSpine

/- An LF call is not justified solely by an indexed transition table.
   Preserve the inferred products of the registered heads as steps are
   composed under the payload and continuation binders. -/
namespace No.MixedHead
set_option autoImplicit false
open EventText (Form)
open EventText.Subject.Replay (instantiate_prepend)
open Explicit (Raw)
open Eliminators (Signature Spine Telescope instantiate)
open Usage (Flow run)
open ModuleClassPath (erase)
open MixedSource (Request)
open ModuleClassDeclarations.Grouped (Certificate)
open MixedTransitions (Label Table Inventory)
variable {σ : Signature} {f : Raw} {x y : Nat}

private inductive Flat : Raw → Prop where
  | atom (i) : Flat (.atom i)
  | app {f} : Flat f → (i : Nat) → Flat (.app f (.atom i))
  | nat {f} : Flat f → Flat (.app f .nat)

private theorem from_trace {j ts ds e} (auth : ClassDispatch.Applied j ts ds e) : Flat (erase 0 e) := by
  induction auth with
  | head => simp [erase,Flat.atom]
  | @carrier ts f k b _ ih =>
    cases k <;> simp [erase,Form.dataRaw]
    · exact .nat ih
    · exact .app ih _
  | evidence _ ih => simp [erase]; exact .app ih _

private theorem Flat.locals (h : Flat f) (σ : Signature) (ls : Telescope) :
    ({σ with locals := ls} : Signature).infer f = σ.infer f := by
  induction h with
  | atom => simp [Signature.infer]
  | app _ _ ih | nat _ ih =>
    have fit : ({σ with locals := ls} : Signature).fit = σ.fit := rfl
    simp [Signature.infer,ih,Signature.push,Signature.check,fit]

private theorem simple {ty arg u}
    (single : arg = Raw.nat ∨ ∃ i, arg = Raw.atom i)
    (hit : σ.check ty arg = some u) : u = .skip := by
  rcases single with rfl|⟨i,rfl⟩
  · simp [Signature.check,Signature.infer,Signature.fit] at hit
    exact hit.2.symm
  · rw [Signature.check.eq_2 _ _ _ _ (by simp),Signature.infer] at hit
    obtain ⟨_,found,fit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq
    unfold Signature.fit at fit
    split at fit <;> cases fit; rfl

private theorem Flat.quiet {t} (h : Flat f) (hit : σ.infer f = some t) :
    ∀ env, run t.flow env = some env := by
  induction h generalizing t with
  | atom =>
    rw [Signature.infer] at hit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact fun _ => rfl
  | app _ _ ih | nat _ ih =>
    rw [Signature.infer] at hit
    obtain ⟨head,first,next⟩ := Option.bind_eq_some_iff.mp hit
    simp only [Signature.view_strict,Signature.push,Signature.argument_strict] at next
    split at next <;> try contradiction
    rename_i q _ _ _
    obtain ⟨u,used,step⟩ := Option.bind_eq_some_iff.mp next
    cases step
    have skip := simple (by simp) used
    cases skip
    intro env
    cases q <;> simp [Quantitative.arg,run,ih first]

-- The telescope is still lazy. Prepending this *actual* argument
-- instantiates the remaining codomain at the same source key.
private theorem Checked.push (flat : Flat f) (ok : Checked σ x y f)
    (ls : Telescope) :
    let ctx := {σ with locals := ls}
    ∃ u, (∀ env, run u env = some env) ∧
      ctx.check (.pi .one (state x) (state y)) f = some u ∧
      ∀ {arg v}, ctx.check (state x) arg = some v →
        ctx.check (state y) (.app f arg) = some (.seq u v) := by
  let ctx := {σ with locals := ls}
  obtain ⟨a,b,args,u,infer,domain,codomain⟩ := ok
  have reads : ctx.infer f = some ⟨.pi .one a b,args,u⟩ := (flat.locals σ ls).trans infer
  refine ⟨u,flat.quiet infer,?_,?_⟩
  · have nonlam : ∀ t, f ≠ .lam t := by cases flat <;> simp
    change ctx.check _ _ = _
    rw [Signature.check.eq_2 _ _ _ _ nonlam,reads,Option.bind_some]
    have exactTy : (Spine.mk (.pi .one a b) args u).ty = .pi .one (state x) (state y) := by
      simp [Spine.ty,instantiate,domain,codomain]
    rw [Signature.fit,if_pos (by unfold Signature.agrees; rw [exactTy])]
  · intro arg v given
    change ctx.check _ _ = _
    rw [Signature.check.eq_2 _ _ _ _ (by simp),Signature.infer,reads]
    have final : instantiate (arg::args) 0 b = state y := by
      rw [← instantiate_prepend,codomain]
      cases y <;> rfl
    change ctx.check (state x) arg = some v at given
    simp [Signature.push,domain,given,Signature.fit,Spine.ty,Signature.agrees,final,Quantitative.arg]

variable {src : EventText.ModuleSource.Source} {q : Request src} {c : Certificate q.assembly}
    {inv : Inventory q c}

private theorem label (l : Label q c) : Flat l.raw := by
  obtain ⟨_,_,_,hit⟩ := l.outside.called
  exact from_trace (ClassDispatch.trace_iff.mp hit.trace)

-- A partial composition consumes its own linear input once. All
-- surrounding slots, even below a Church continuation, are untouched.
private def Delivers (σ : Signature) (x : Nat) (t : Raw) : Prop :=
  ∃ u, σ.check (state x) t = some u ∧ ∀ env, run u (true :: env) = some (false :: env)

private abbrev under (σ : Signature) (x : Nat) (ls : Telescope) : Signature :=
  {σ with locals := (.one,state x) :: ls}

private theorem start (σ : Signature) (x : Nat) (ls : Telescope) :
    Delivers (under σ x ls) x (.var 0) := by
  refine ⟨.read 0,?_,fun _ => rfl⟩
  cases x <;> simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,
    Spine.ty,under,state,Form.dataRaw,instantiate,Eliminators.lift,Quantitative.lookup]

private theorem advance {ls : Telescope} {l : Label q c} {t : Raw}
    (head : Checked σ l.dom l.cod l.raw)
    (input : Delivers {σ with locals := ls} l.dom t) :
    Delivers {σ with locals := ls} l.cod (.app l.raw t) := by
  obtain ⟨u,quiet,_,step⟩ := head.push (label l) ls
  obtain ⟨v,inside,consume⟩ := input
  exact ⟨_,step inside,fun env => by simp [run,quiet,consume]⟩

def Arrow (σ : Signature) (x y : Nat) (f : Raw) :=
  ∀ ls : Telescope, ∃ u,
    ({σ with locals := ls} : Signature).check (.pi .one (state x) (state y)) f = some u ∧
    ∀ env, run u env = some env

private theorem wrap (fuel : σ.fuel = 0)
    (all : ∀ ls, Delivers (under σ x ls) y f) : Arrow σ x y (.lam f) := by
  intro ls
  obtain ⟨u,body,uses⟩ := all ls
  refine ⟨.bind u,?_,fun env => by simp [run,uses]⟩
  have atom (i : Nat) : Eliminators.aliases σ.env σ.fuel (state i) = state i := by
    rw [fuel]; cases i <;> rfl
  rw [Signature.check]
  simp [Eliminators.aliases,atom,show
    ({σ with locals := (.one,state x) :: ls} : Signature).check (state y) f = some u from body,
    Quantitative.scope]

private theorem bare {l : Label q c} (head : Checked σ l.dom l.cod l.raw) :
    Arrow σ l.dom l.cod l.raw := by
  intro ls
  obtain ⟨u,quiet,typed,_⟩ := head.push (label l) ls
  exact ⟨u,typed,quiet⟩

variable {u v : Nat} {js : List Nat}

private theorem deliver (prepared : Prepared inv.table)
    (path : PathTape.Path inv.edges u js v) (ls : Telescope) {arg : Raw}
    (input : Delivers {context q with locals := ls} (inv.space.sortOf u) arg) :
    Delivers {context q with locals := ls} (inv.space.sortOf v)
      (MixedPath.expression inv arg js) := by
  induction path generalizing arg with
  | nil => exact input
  | @cons e rest _ hit _ ih =>
    obtain ⟨_,_,dom,cod⟩ := inv.sorted _ hit
    rw [MixedPath.expression]
    apply ih
    rw [cod]
    rw [dom] at input
    exact advance (prepared _ (inv.label hit)) input

-- One actual observation suffices for the chain's sorts. Its chosen
-- labels and their argument order then fix the same LF function on
-- every other observation.
theorem Prepared.arrow (prepared : Prepared inv.table)
    (paths : MixedPath.Paths inv js) (short : Bool) :
    Arrow (context q) q.input.atom q.output.atom (MixedPath.raw inv js short) := by
  obtain ⟨u,v,src,dst,path⟩ := MixedPath.witnessed paths
  unfold MixedPath.raw
  rw [← src,← dst]
  split
  · obtain ⟨e,hit,eq,rfl,rfl⟩ := MixedPath.singleton path (by rfl)
    cases List.cons.inj eq |>.1
    obtain ⟨_,_,dom,cod⟩ := inv.sorted _ hit
    rw [dom,cod]
    exact bare (prepared _ (inv.label hit))
  · apply wrap rfl
    intro ls
    exact deliver prepared path ((.one,state (inv.space.sortOf u)) :: ls)
      (start (context q) _ ls)

theorem Arrow.payload (typed : Arrow (context q) q.input.atom q.output.atom f)
    (i : q.points.Intro) : MixedClosed.Payload q i (context q) f := by
  obtain ⟨u,checked,unchanged⟩ := typed (MixedClosed.payload q i (context q)).locals
  have input : state q.input.atom = q.domain := q.input.raw
  have output : state q.output.atom = q.codomain := q.output.raw
  rw [input,output] at checked
  exact ⟨u,checked,unchanged []⟩

#print axioms Prepared.arrow
#print axioms Arrow.payload

-- The recovered observations concern this very term. They establish
-- the erased equalities, while 'arrow' supplies the independent raw
-- typing derivation at the introduction's actual binder stack.
theorem Prepared.typing (prepared : Prepared inv.table) {e}
    (valid : MixedPath.Valid inv e f) (i : q.points.Intro) :
    MixedClosed.Typed q i f := by
  apply MixedClosed.introduced valid.closed valid.forward
  obtain ⟨js,short,paths,_,_,_,_,same⟩ := valid.path
  rw [same]
  exact (prepared.arrow paths short).payload i

#print axioms Prepared.typing
end No.MixedHead

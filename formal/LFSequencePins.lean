import LFSequenceRows
import LFSequenceSchemaSound
import ClassEvaluation

namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Forward telescope)

private theorem Derives.transport {σ τ : Signature} {t a : Raw} {u : Usage.Flow}
    (typed : Derives σ t a u) (shape : Object.supported t)
    (globals : σ.globals = τ.globals) (locals : σ.locals = τ.locals)
    (steps : ∀ {x y}, Forward σ.env x y → Forward τ.env x y) : Derives τ t a u := by
  induction typed generalizing τ with
  | global found => exact .global (globals ▸ found)
  | localVar found =>
    rw [locals] at found ⊢
    exact .localVar found
  | nat => exact .nat
  | numeral => exact .numeral
  | less => exact .less
  | different => exact .different
  | add => exact .add
  | mul => exact .mul
  | app _ _ f x =>
    obtain ⟨sf,sx⟩ := Bool.and_eq_true_iff.mp shape
    exact .app (f sf globals locals steps) (x sx globals locals steps)
  | lam _ body =>
    refine .lam (body shape globals ?_ steps)
    simp [locals]
  | convert _ joined ih =>
    obtain ⟨b,l,r⟩ := joined
    exact .convert (ih shape globals locals steps) ⟨b,steps l,steps r⟩
  | _ => simp [Object.supported] at shape

-- Strict formation may cease succeeding after more definitions become
-- transparent. Carry the derivation itself, including each exact
-- argument and any lambda checked in its original mixed telescope.
theorem FormedObject.transport {σ τ : Signature} {t ty : Raw} {i n : Nat}
    (valid : FormedObject σ t) (form : Object.supported t)
    (head : Object.head t = some (i,n+1)) (decl : σ.globals (i+3) = some ty)
    (arity : (telescope ty).1.length = n+1) (family : (telescope ty).2 = .universe)
    (empty : σ.locals = []) (globals : σ.globals = τ.globals) (closed : τ.locals = [])
    (steps : ∀ {x y}, Forward σ.env x y → Forward τ.env x y) : FormedObject τ t := by
  have shape : ∃ f x, t = .app f x := by
    cases t <;> simp [Object.head] at head ⊢
    case atom a => rcases a with _|_|_|a <;> simp [Object.head] at head
  obtain ⟨f,x,rfl⟩ := shape
  have atomic (s : Signature) : s.formed (.app f x) =
      (s.check .universe (.app f x)).map (fun _ => Kernel.Class.object) := by
    simp only [Signature.formed,Signature.shape]
    cases s.check .universe (.app f x) <;> rfl
  cases hit : τ.formed (.app f x) with
  | some sort =>
    cases sort with
    | «object» => exact .strict hit
    | kind => simp [atomic] at hit
  | none =>
    obtain ⟨u,d,_⟩ := valid.application_ok
    exact .application hit closed form head (globals ▸ decl) arity family
      (d.transport form globals (empty.trans closed.symm) steps)

#print axioms FormedObject.transport
end No.LFRelative

namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Forward)
open LFRelative (FormedObject Entry)
open LFRelative.Sequence (scope History)

-- Use only certified shortcuts to opaque names during the nominal
-- formation proof. No body or declaration is added to the real history.
def shortcuts (σ : Signature) (start : Nat) (pins : Schema.Pins) : Signature :=
  {σ with env := {σ.env with body := fun k => do
    guard (start+3 ≤ k)
    let j ← pins[k-(start+3)]?.join
    guard (3 ≤ j ∧ j < start+3)
    return .atom j}}

variable {σ : Signature} {start : Nat} {pins : Schema.Pins}

theorem shortcut_pins (once : σ.fuel = 1) :
    Schema.Holds (shortcuts σ start pins) start pins := by
  intro i j known lo hi
  have a : (shortcuts σ start pins).env.body (start+3+i) = some (.atom j) := by
    simp [shortcuts,guard,known,lo,hi]
  have b : (shortcuts σ start pins).env.body j = none := by
    simp [shortcuts,guard,Nat.not_le_of_lt hi]
  change Eliminators.aliases _ σ.fuel (.atom (start+3+i)) =
    Eliminators.aliases _ σ.fuel (.atom j)
  simp [once,Eliminators.aliases,Eliminators.expose,Eliminators.spine,Eliminators.apps,a,b]

def Reached (σ : Signature) (start : Nat) (pins : Schema.Pins) : Prop :=
  ∀ i j, pins[i]? = some (some j) → 3 ≤ j → j < start+3 →
    Forward σ.env (.atom (start+3+i)) (.atom j)

theorem Reached.full (ok : Reached σ start pins) {x y}
    (step : Forward (shortcuts σ start pins).env x y) : Forward σ.env x y := by
  refine ClassEvaluation.forward_simulation (base:=(shortcuts σ start pins).env) (ext:=σ.env)
    ?_ (fun _ _ _ h => h) rfl step
  intro k a body
  simp [shortcuts,guard,Option.bind_eq_some_iff] at body
  obtain ⟨lt,j,hit,prior,rfl⟩ := body
  have same : pins[k-(start+3)]? = some (some j) := by
    cases h : pins[k-(start+3)]? with
    | none => rw [h] at hit; contradiction
    | some v => rw [h] at hit; exact congrArg some hit
  have actual := ok _ _ same prior.1 prior.2
  rwa [Nat.add_sub_of_le lt] at actual

theorem Reached.formed {ds : Array Entry} {past : History} {t : Raw}
    (size : past.size = ds.size) (ok : Reached (scope ds past) start pins)
    (shape : transportable ds t)
    (old : (shortcuts (scope ds past) start pins).formed t = some .object) :
    FormedObject (scope ds past) t := by
  rcases Bool.or_eq_true_iff.mp shape with ordinary|extended
  · exact .strict (Schema.formed_ok ordinary past size)
  obtain ⟨supported,visible⟩ := Bool.and_eq_true_iff.mp extended
  split at visible <;> try contradiction
  rename_i i n head
  cases slot : ds[i]? with
  | none => simp [slot] at visible
  | some d =>
    rw [slot] at visible
    have decl : (scope ds past).globals (i+3) = some d.ty := by
      rw [(LFRelative.Sequence.scope_at ..).1,size,if_pos (Array.getElem?_eq_some_iff.mp slot).choose,slot]
      rfl
    obtain ⟨arity,kind⟩ := of_decide_eq_true visible
    exact FormedObject.transport (σ:=shortcuts (scope ds past) start pins)
      (.strict old) supported head decl arity kind rfl rfl rfl ok.full

#print axioms Reached.formed
end No.LFSequencePlan

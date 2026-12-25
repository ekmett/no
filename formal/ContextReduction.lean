import ContextSyntax
import RawBounds
import Positivity

/- A bounded comparison of already checked LF terms. Each successful
   comparison supplies two forward reductions to a common expression.
   There is no normalization, confluence or completeness assumption. -/
namespace No.Stlc.Hoas.Contextual
open No.Coverage.Schedule.Source (Rows)
open Eliminators (Prefix Forward Scoped Earlier refs lift)
open EventText.CoreReduct (dimensions fitsFields)

-- Resolve each definition only by its graph slot. The body must be
-- closed and may refer only to earlier addresses in this same graph.
private def definitionAt (g : Rows) (i : Nat) : Option Explicit.Raw := do
  let line ← g[i]?
  let ["def",name,t,b] := line.splitOn " " | failure
  let ty ← EventText.number t
  let slot ← EventText.number b
  guard (ty < i ∧ slot < i ∧ line = s!"def {name} {ty} {slot}")
  let result ← syntaxAt g slot
  guard ((refs 0 result).all fun
    | .global j => decide (j < i)
    | .bound _ => false)
  return result

def environment (g : Rows) : Prefix :=
  ⟨id,definitionAt g,fun _ => none,none⟩

theorem definition {g i t} (known : (environment g).body i = some t) :
    i < g.length ∧ Earlier (environment g) i t ∧ Scoped 0 t ∧
    (∀ n, lift n 0 t = t) ∧
    ∃ name : String, ∃ ty slot : Nat, ty < i ∧ slot < i ∧
      g[i]? = some s!"def {name} {ty} {slot}" ∧ Occurs g slot t := by
  change definitionAt g i = _ at known
  unfold definitionAt at known
  obtain ⟨row,index,rest⟩ := Option.bind_eq_some_iff.mp known
  split at rest <;> try contradiction
  simp [guard,Option.bind_eq_some_iff,List.all_eq_true] at rest
  obtain ⟨ty,_,slot,_,⟨prior,lt,rfl⟩,read,all⟩ := rest
  have closed : Scoped 0 t := fun j hit => False.elim (Bool.false_ne_true (all (.bound j) hit))
  refine ⟨(List.getElem?_eq_some_iff.mp index).choose,?_,closed,
    fun _ => Eliminators.lift_fixed closed.no_bound,_,_,_,prior,lt,index,observed read⟩
  exact fun j hit => of_decide_eq_true (all (.global j) hit)

theorem ordered (g : Rows) : Eliminators.Ordered (environment g) g.length := by
  refine ⟨?_,by intros; contradiction,by intros; contradiction⟩
  intro i t hit
  obtain ⟨before,deps,closed,_⟩ := definition hit
  exact ⟨before,deps,closed⟩

-- Bound the result of a beta step before copying an argument. The
-- size check includes every argument, including implicit fields.
private def beta : Explicit.Raw → Explicit.Raw → Option Explicit.Raw
  | .lam b,x => if fitsFields b [x] then some (Eliminators.instantiate [x] 0 b) else none
  | _,_ => none

private theorem beta_ok {p : Prefix} {f x y} (ok : beta f x = some y) :
    Forward p (.app f x) y := by
  unfold beta at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact .beta

-- One contraction, looking under lambdas as well as applications.
private def next (p : Prefix) : Explicit.Raw → Option Explicit.Raw
  | .atom i => p.body i
  | .lam b => (next p b).map .lam
  | .app f x =>
    match beta f x with
    | some t => some t
    | none =>
      match next p f with
      | some h => some (.app h x)
      | none => (next p x).map (.app f)
  | _ => none

private theorem progress {p t u} (ok : next p t = some u) : Forward p t u := by
  induction t generalizing u with
  | atom => exact .delta ok
  | lam _ ih =>
    obtain ⟨_,step,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact .lam (ih step)
  | app _ _ fn arg =>
    rw [next] at ok
    split at ok
    · next hit => cases ok; exact beta_ok hit
    · split at ok
      · next hit => cases ok; exact .app (fn hit) .refl
      · obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact .app .refl (arg hit)
  | _ => contradiction

def advance (p : Prefix) : Nat → Explicit.Raw → Explicit.Raw
  | 0,t => t
  | fuel+1,t =>
    match next p t with
    | none => t
    | some u =>
      let sz := dimensions u
      if sz.1 ≤ 32768 ∧ sz.2 ≤ 256 then advance p fuel u else t

theorem forward (p fuel t) : Forward p t (advance p fuel t) := by
  induction fuel generalizing t with
  | zero => exact .refl
  | succ n ih =>
    rw [advance]
    split
    · exact .refl
    · next hit =>
      dsimp only
      split
      · exact .trans (progress hit) (ih _)
      · exact .refl

def agrees (p : Prefix) (fuel : Nat) (x y : Explicit.Raw) :=
  decide (x = y) || decide (advance p fuel x = advance p fuel y)

theorem agrees_zero (p x y) : agrees p 0 x y ↔ x = y := by
  simp [agrees,advance]

theorem common {p fuel x y} (ok : agrees p fuel x y) :
    ∃ t, Forward p x t ∧ Forward p y t := by
  simp only [agrees,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl|h
  · exact ⟨_,.refl,.refl⟩
  · exact ⟨_,forward p fuel x,by rw [h]; exact forward p fuel y⟩

-- An open body cannot acquire the caller's binder on unfolding.
#guard ((environment ["type","var 0","def f 0 1"]).body 2).isNone

#print axioms definition
#print axioms ordered
#print axioms common
end No.Stlc.Hoas.Contextual

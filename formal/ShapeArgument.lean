import MethodShape
import GraphOperand

/- The raw type forgets whether an erased universal binds a type or a
   nullary motive. Its shape needs only the lexical order of these
   binders. The checked argument retains the role of each occurrence. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Explicit (Raw)

private def endsKind : Raw → Bool
  | .universe => true
  | .pi _ _ b => endsKind b
  | _ => false

-- A false entry still occupies a raw position, but only erased
-- binders shift the ordinal of a parameter in the resulting shape.
private def localShape : List Bool → Nat → Shape
  | [],_ => .object
  | true::_,0 => .param 0
  | false::_,0 => .object
  | true::bs,i+1 => (localShape bs i).shift
  | false::bs,i+1 => localShape bs i

private def payload (before : List Bool) : Raw → Shape
  | .lam b => payload before b
  | .app f _ => payload before f
  | .var i => localShape before i
  | .nat => .nat
  | .both a b => .both (payload before a) (payload before b)
  | .pi _ a b =>
    if endsKind a then .all (payload (true::before) b)
    else .fn (payload (false::before) b)
  | _ => .object

def argumentShape := payload []

private theorem kind_universe (k) : endsKind (motiveKind k) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [motiveKind,List.replicate_succ]
    exact ih

private theorem not_universe (f : Form) : endsKind f.dataRaw = false := by
  induction f with
  | atom i => cases i <;> rfl
  | motive i xs =>
    suffices ∀ t : Raw, endsKind t = false →
        endsKind (Eliminators.apps t (xs.map indexRaw)) = false from this (.var i) rfl
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun t _ => ih (.app t (indexRaw x)) rfl
  | _ => simp_all [Form.dataRaw,endsKind]

private def erased : Kind → Option ErasedKind
  | .typeVar => some .typeVar
  | .motive => some .motive
  | _ => none

private def positions (ks : Roles) := ks.map fun k => (erased k).isSome

-- The rank in the original proof counts a single role. The raw
-- position also crosses ordinary binders. They identify the same
-- parameter among the universals introduced inside this payload.
private theorem local_shape {before ks : Roles} {i : Nat} (k : ErasedKind)
    (hit : (before ++ ks)[i]? = some k.kind) :
    localShape (positions before) i =
      slot k (before.filterMap erased) (((before ++ ks).take i).count k.kind) := by
  induction before generalizing i with
  | nil => rfl
  | cons j bs ih =>
    cases i with
    | zero =>
      obtain rfl : j = k.kind := Option.some.inj hit
      cases k <;> rfl
    | succ i =>
      have later := ih (i:=i) hit
      cases k <;> cases j <;>
        simp [positions,erased,localShape,slot,ErasedKind.kind,Core.cons] at later ⊢ <;>
        rw [later]

private theorem payload_apps (slots f xs) :
    payload slots (Eliminators.apps f xs) = payload slots f := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih (.app f a)

private theorem resolved {ks before : Roles} {f : Form} {args : Args} {t : Ty}
    (ok : resolve (before ++ ks) f args = some t) :
    payload (positions before) f.dataRaw = shapeAt (before.filterMap erased) t := by
  induction f generalizing before args t with
  | head => cases ok; rfl
  | atom i =>
    cases args <;> simp [resolve] at ok
    subst t
    cases i <;> rfl
  | bound i =>
    cases args <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,rfl⟩ := ok
    exact local_shape (before:=before) (ks:=ks) .typeVar hit
  | motive i xs =>
    cases args <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,_,_,rfl⟩ := ok
    rw [Form.dataRaw,payload_apps]
    exact local_shape (before:=before) (ks:=ks) .motive hit
  | natArg _ _ ih | tyArg _ _ ih _ =>
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp ok
    exact ih hit
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    cases args <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    first
    | exact congrArg Shape.all (ih (before:=.typeVar::before) hit)
    | rw [Form.dataRaw,payload,kind_universe,if_pos rfl]
      exact congrArg Shape.all (ih (before:=.motive::before) hit)
    | exact congrArg Shape.fn (ih (before:=.index::before) hit)
  | arr named q a b _ ih =>
    by_cases nat : a = .atom 0
    · subst a
      cases args <;> simp [resolve,Option.bind_eq_some_iff] at ok
      obtain ⟨_,hit,rfl⟩ := ok
      exact congrArg Shape.fn (ih (before:=.index::before) hit)
    · cases args <;> simp [resolve,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,hit,rfl⟩ := ok
      simp only [Form.dataRaw,payload,not_universe,Bool.false_eq_true,if_false]
      exact congrArg Shape.fn (ih (before:=.proof::before) hit)
  | both _ _ ih ik =>
    cases args <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    rw [Form.dataRaw,payload,shapeAt,ih left,ik right]
  | neg =>
    cases args <;> simp [resolve,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl

theorem argumentShape_eq {ks f a} (read : readTy ks f = some a) :
    argumentShape f.dataRaw = shape a := by
  simp [readTy,guard,Option.bind_eq_some_iff] at read
  exact resolved (ks:=ks) (before:=[]) read.2.1

variable {h : Header} {g : Graph} {dag : String} {n i : Nat} {ks : Roles} {x : Raw}

theorem type_argument_shape {a} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some x) (arg : typeArg g ks i = some a) :
    argumentShape x = shape a := by
  obtain ⟨_,form,read⟩ := Option.bind_eq_some_iff.mp arg
  rw [Graph.expand_type graph form exp]
  exact argumentShape_eq read

theorem motive_argument_shape {j k p} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some x) (arg : motiveArg g ks j i k = some p) :
    argumentShape x = shape p := by
  obtain ⟨_,lams,body⟩ := motiveArg_iff.mp arg
  obtain ⟨_,t,sub,rfl⟩ := Graph.expand_peel lams exp
  have peel (n) : argumentShape (closeLams n t) = argumentShape t := by
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  rw [peel]
  exact type_argument_shape graph sub body

#print axioms argumentShape_eq
#print axioms type_argument_shape
#print axioms motive_argument_shape
end No.EventText.MixedReduct

import MixedUsage
import Levels
import Footprint

/- Account for every live occurrence in a first-order object. Two
   reads are already incompatible with a single linear slot. Thus two
   copies test a reusable argument exactly, even on a partly spent
   budget. Erasing an argument suppresses its entire demand. -/
namespace No.Coverage.Schedule.Data.Live
open Kernel (Grade)
open Usage (Flow Counts run)
open Footprint (Uses)

private structure Bill (f : Flow) (x : Counts) : Prop where
  forward : ∀ {r s}, run f r = some s → Uses f x
  back : (∀ i, x i ≤ 1) → Uses f x

private theorem Bill.same {f g x} (left : Bill f x) (right : Bill g x) : run f = run g := by
  funext bits
  by_cases h : ∀ i, x i ≤ 1
  · exact congrFun ((left.back h).run_eq (right.back h)) _
  cases first : run f bits with
  | some _ => exact False.elim (h (left.forward first).bit)
  | none =>
    cases second : run g bits with
    | some _ => exact False.elim (h (right.forward second).bit)
    | none => rfl

private theorem skip : Bill .skip Footprint.zero :=
  ⟨fun _ => .skip,fun _ => .skip⟩

private theorem blocked : Bill .blocked (fun _ => 2) :=
  ⟨by intro r s h; contradiction,fun h => False.elim (by have := h 0; omega)⟩

private theorem Bill.seq {f g x y} (left : Bill f x) (right : Bill g y) :
    Bill (.seq f g) (Footprint.merge x y) := by
  constructor
  · intro r s h
    obtain ⟨mid,a,b⟩ := Option.bind_eq_some_iff.mp h
    have l := left.forward a
    have p := right.forward b
    refine .seq l p (fun i => ?_)
    have h₁ := Usage.balance a l.path i
    have h₂ := Usage.balance b p.path i
    have hi : Usage.units r i ≤ 1 := by unfold Usage.units; split <;> decide
    omega
  · intro small
    unfold Footprint.merge at small
    exact .seq (left.back (fun i => by have := small i; omega))
      (right.back (fun i => by have := small i; omega)) (fun i => by have := small i; omega)

def factor : Grade → Nat
  | .zero => 0
  | .one => 1
  | .many => 2

private theorem Bill.arg {f x} (b : Bill f x) (q : Grade) :
    Bill (Quantitative.arg q f) (fun i => factor q * x i) := by
  cases q with
  | zero => simp only [factor,Nat.zero_mul]; exact ⟨fun _ => .erased,fun _ => .erased⟩
  | one => simpa [factor,Quantitative.arg] using b
  | many =>
    have reuse (absent : ∀ i, x i = 0) :
        Uses (.many f) (fun i => factor .many * x i) := by
      have idle : Uses f Footprint.zero := by
        rw [← show x = Footprint.zero from funext absent]
        exact b.back fun i => by rw [absent]; decide
      simp only [absent,Nat.mul_zero]
      exact .many idle
    constructor
    · intro r s ok
      simp [Quantitative.arg,run] at ok
      have path := (b.forward ok.1).path
      apply reuse
      intro i
      simpa [Usage.units] using Usage.balance ok.1 path i
    · intro small
      simp only [factor] at small
      exact reuse fun i => by have := small i; omega

-- Match the argument to its original binder, including hidden fields.
def arity : P → Nat
  | .app t _ => arity t + 1
  | _ => 0

def grade (sig : Signature) (t : P) : Option Grade := do
  let op ← sig.lookup (← head t)
  return (← op.params[arity t]?).grade

def trace (sig : Signature) : P → Levels.Steps
  | .var i => .ref i
  | .symbol _ => .skip
  | .app f x => match grade sig f with
    | none => .blocked
    | some q => .seq (trace sig f) (match q with
      | .zero => .erased (trace sig x)
      | .one => trace sig x
      | .many => .many (trace sig x))

def weight (sig : Signature) (v : Nat → Nat) : P → Nat
  | .var i => v i
  | .symbol _ => 0
  | .app f x => match grade sig f with
    | none => 2
    | some q => weight sig v f + factor q * weight sig v x

-- An erased or absent binder cannot be read by a live field. Missing
-- declarations and such blocked reads both fail on every budget.
def cost (gs : List Grade) (slot i : Nat) :=
  match gs[i]? with
  | some .one => Footprint.singleton ((gs.take i).countP Quantitative.linear) slot
  | some .many => 0
  | _ => 2

private theorem bill (sig gs p) :
    Bill (Levels.compact gs (trace sig p)) (fun j => weight sig (cost gs j) p) := by
  induction p with
  | symbol => exact skip
  | var i =>
    simp only [trace,Levels.compact,Quantitative.lookup,weight,cost]
    cases h : gs[i]? with
    | none => exact blocked
    | some q =>
      cases q with
      | zero => exact blocked
      | one => exact ⟨fun _ => .read,fun _ => .read⟩
      | many => exact skip
  | app f x left right =>
    cases h : grade sig f with
    | none => simp only [trace,weight,h,Levels.compact]; exact blocked
    | some q =>
      simp only [trace,weight,h]
      have combined := left.seq (right.arg q)
      cases q <;> exact combined

theorem residual {sig a b} (eq : ∀ v, weight sig v a = weight sig v b)
    (gs : List Grade) (bits : Usage.Env) (fit : bits.length ≤ (Levels.keys gs).length) :
    Levels.exec gs (trace sig a) (Levels.live (Levels.keys gs) bits) =
      Levels.exec gs (trace sig b) (Levels.live (Levels.keys gs) bits) := by
  have right := bill sig gs b
  have same : (fun j => weight sig (cost gs j) b) = (fun j => weight sig (cost gs j) a) :=
    funext fun _ => (eq _).symm
  rw [same] at right
  rw [Levels.same _ _ _ fit,Levels.same _ _ _ fit,(bill sig gs a).same right]

#print axioms residual
end No.Coverage.Schedule.Data.Live

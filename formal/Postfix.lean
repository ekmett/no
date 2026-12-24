import Quantitative

/- The application and additive fragment exported by --term-witness.
   The top of the logical stack is the list head. Function and left
   components are evaluated last. The only external data are types,
   grades and instructions. Each next stack entry carries its typing
   invariant in Prop, erased by the Lean compiler. -/
namespace No.Postfix
open No.Core No.Usage
open No.Kernel (Grade)

inductive Op where
  | push (index : Nat)
  | apply | pair | fst | snd

structure Signature where
  types : List Ty
  context : Ctx
  grades : List Grade
  goal : Ty

structure Cell (Γ : Ctx) where
  ty : Ty
  e : Evidence
  valid : check Γ ty e = true

def step (sig : Signature) (stack : List (Cell sig.context)) (op : Op) :
    Option (List (Cell sig.context)) :=
  match op,stack with
  | .push i, xs =>
    if xs.length < 12 then
      match eq : sig.context[i]? with
      | none => none
      | some a => some (⟨a,.var i,decide_eq_true eq⟩ :: xs)
    else none
  | .apply, ⟨.arr a b q, f, hf⟩ :: ⟨t, x, hx⟩ :: xs =>
    if eq : t = a then
      some (⟨b, .app q a f x, Bool.and_eq_true_iff.mpr ⟨hf, eq ▸ hx⟩⟩ :: xs)
    else none
  | .pair, x :: y :: xs =>
    if Ty.both x.ty y.ty ∈ sig.types then
      some (⟨.both x.ty y.ty, .pair x.e y.e,
             Bool.and_eq_true_iff.mpr ⟨x.valid,y.valid⟩⟩ :: xs)
    else none
  | .fst, ⟨.both a b, p, hp⟩ :: xs => some (⟨a,.fst b p,hp⟩ :: xs)
  | .snd, ⟨.both a b, p, hp⟩ :: xs => some (⟨b,.snd a p,hp⟩ :: xs)
  | _,_ => none

def build (sig : Signature) (code : List Op) : Option (Cell sig.context) := do
  guard (code.length ≤ 65535)
  let [result] ← code.foldlM (step sig) [] | failure
  return result

def slots (sig : Signature) := sig.grades.countP Quantitative.linear

def accept (sig : Signature) (code : List Op) : Bool :=
  match build sig code with
  | none => false
  | some c =>
    decide (c.ty = sig.goal) && decide (sig.grades.length = sig.context.length) &&
    decide (run (Quantitative.flow sig.grades c.ty c.e) (List.replicate (slots sig) true) =
      some (List.replicate (slots sig) false))

/-- The certificate built from the actual instruction stream is accepted
    by the quantitative checker and exhausts its input budget. -/
theorem certificate {sig code} (pass : accept sig code = true) :
    ∃ c, build sig code = some c ∧
      Quantitative.verify sig.context sig.grades sig.goal c.e
        (List.replicate (slots sig) true) = some (List.replicate (slots sig) false) := by
  unfold accept at pass
  cases eq : build sig code with
  | none => rw [eq] at pass; contradiction
  | some c =>
    rw [eq] at pass
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨goalEq,aligned⟩,usage⟩ := pass
    refine ⟨c,rfl,?_⟩
    rw [← goalEq,Quantitative.verify,if_pos ⟨aligned,List.length_replicate,c.valid⟩]
    exact usage

theorem sound {sig code} (pass : accept sig code = true) :
    ∃ c, build sig code = some c ∧ Has sig.context (erase c.e) sig.goal ∧
    ∀ counts, Path (Quantitative.flow sig.grades sig.goal c.e) counts →
      ∀ i, i < slots sig → counts i = 1 := by
  obtain ⟨c, built, valid⟩ := certificate pass
  obtain ⟨typed,balanced⟩ := Quantitative.sound valid
  refine ⟨c,built,typed,?_⟩
  intro counts path i inside
  have eq := balanced counts path i
  simp [units, inside] at eq
  exact eq

-- Both alternatives consume the same variable, using opposite projections.
private def swap : Signature :=
  ⟨[.atom 0,.atom 1,.both (.atom 0) (.atom 1),.both (.atom 1) (.atom 0)],
   [.both (.atom 0) (.atom 1)], [.one], .both (.atom 1) (.atom 0)⟩
example : accept swap [.push 0,.fst,.push 0,.snd,.pair] = true := by decide
example : accept swap [.push 0,.snd,.push 0,.fst,.pair] = false := by decide
example : accept swap [.push 0,.fst,.push 1,.snd,.pair] = false := by decide

#print axioms certificate
#print axioms sound
end No.Postfix

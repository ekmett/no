import GoldTables
import GoldRate

/- The verifier reconstructs the public columns from the statement.
   Only base table values and a possible composition mask are opened.
   Both reserve settings use the masked rules in the staged reader. -/
namespace No.GoldMix
open Encoding GoldTables
open GoldCubic (E embed)
open GoldRate (Axis)
open EarlyRows (Column Rule Statement)
open GoldMerkle (enc point)
open EarlyGeometry (depth outer shift g h)

abbrev Spec := Statement Axis
abbrev Row := Column Axis → E
abbrev Rules := Rule Axis → E

def axis : Axis → Nat
  | .x => 0
  | .y => 1
  | .z => 2

def join (first : First) (last : Last) : Row
  | .bit i => embed (first i)
  | .late a => embed (last ⟨axis a,by cases a <;> decide⟩)
  | .acc a j => embed (last ⟨3+8*axis a+j.val,by cases a <;> simp [axis] <;> omega⟩)

-- The public specification has five selectors, eight carry corrections
-- and 24 coefficient digits. The executable uses a compressed form.
structure Public (X : Type) where
  bits : X
  helper : X
  initial : X
  live : X
  next : X
  adjust : Fin 8 → X
  weight : Axis → Fin 8 → X

variable {X : Type}

@[noinline] private def octet (f : Fin 8 → X) := Vector.ofFn f

private theorem octet_eq (f : Fin 8 → X) (i : Fin 8) : (octet f)[i] = f i := by
  simp [octet]

def publicCols (k : Nat) (s : Spec) (f : (Nat → E) → X) : Public X :=
  let live := EarlyRows.active (F:=E) (max s.bytes 231)
  let adj := octet (fun j => f (EarlyRows.adjust enc s.q j))
  let x := octet (fun j => f (EarlyRows.weight enc s .x j))
  let y := octet (fun j => f (EarlyRows.weight enc s .y j))
  let z := octet (fun j => f (EarlyRows.weight enc s .z j))
  ⟨f (EarlyRows.active s.bytes),f (EarlyRows.active 231),f (EarlyRows.active 1),
    f live,f (fun i => live ((i+1)%2^k)),fun j => adj[j],
    fun a j => match a with | .x => x[j] | .y => y[j] | .z => z[j]⟩

theorem publicCols_adjust (k : Nat) (s : Spec) (f : (Nat → E) → X) (j : Fin 8) :
    (publicCols k s f).adjust j = f (EarlyRows.adjust enc s.q j) := by
  simp only [publicCols,octet_eq]

theorem publicCols_weight (k : Nat) (s : Spec) (f : (Nat → E) → X) (a : Axis) (j : Fin 8) :
    (publicCols k s f).weight a j = f (EarlyRows.weight enc s a j) := by
  cases a <;> simp only [publicCols,octet_eq]

def evaluate (s : Spec) (p : Public E) (u v : Row) : Rules
  | .bit b => p.bits * (u (.bit b) * (u (.bit b) - 1))
  | .late a => p.helper * (u (.late a) * (u (.late a) - 1))
  | .init a j => p.initial * u (.acc a j)
  | .step a j =>
    p.next * v (.acc a j) - (p.live * u (.acc a j) +
      EarlyRows.chunk u * p.weight a j + u (.late a) * p.adjust j +
      CarryBits.bias enc s.q (s.reply a) j * p.initial)

def values (xn : E) (u : Row) (r : Rules) :=
  let inv := (xn-1)⁻¹
  GoldRate.columns.flatMap (fun j => [u j,xn*u j]) ++ GoldRate.rules.flatMap fun j =>
    let q := r j * inv
    if EarlyMasked.localOnly j then [q] else [q,xn*q]

def mixAt (n : Nat) (s : Spec) (weights : List E) (p : Public E) : Eval :=
  fun x first last next more mask =>
    let u := join first last
    let v := join next more
    let terms := values (x^n) u (evaluate s p u v)
    (terms.zip weights).foldl (fun z pair => z + pair.2 * pair.1) mask

abbrev width (r : Nat) (s : Spec) := EarlyMasked.width s.bytes r

def direct (P : Nat) (s : Spec) (ws : List E) : Eval :=
  fun x => mixAt (2^depth P) s ws
    (publicCols (depth P) s (fun v => FFT.polynomial (depth P) (h enc P) v x)) x

theorem evaluate_eq (k : Nat) (inv : E) (s : Spec) (x : E) (u v : Row) :
    evaluate s (publicCols k s (fun z => FFT.polynomial k inv z x)) u v =
      fun j => EarlyMasked.residual enc s k inv j x u v := by
  funext j
  cases j <;> simp only [evaluate,publicCols_weight,publicCols_adjust] <;> rfl

#print axioms evaluate_eq
end No.GoldMix

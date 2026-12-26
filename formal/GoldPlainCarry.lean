import GoldPlain
import GoldPlainFits
import CarryRows

/- Plain and CRT members use the canonical carry rows with all free
   cells zero. The padded profile uses the same rows with a draw. -/
namespace No.GoldPlainCarry
open Encoding (Bytes)
open Goldilocks (F encoding)
open GoldMix (Spec)
open EarlyGeometry (depth)

abbrev packed := CarryRows.packed encoding
abbrev input := CarryRows.input encoding
abbrev rows := CarryRows.rows encoding
abbrev Answers := CarryRows.Answers

def cells (b : Bytes) (s : Spec) :=
  EarlyMasked.fill s.bytes (rows b s) (fun _ _ => 0)

def trace (b : Bytes) (s : Spec) : GoldMixHonest.Trace :=
  let w := GoldMix.width 0 s
  let t := EarlyRows.interpolate (depth w) (EarlyGeometry.h encoding w) (cells b s)
  fun x c => t c x

variable {b : Bytes} {s : Spec}

theorem Answers.valid (yes : Answers b s) (room : GoldMix.width 0 s < 2^18) :
    GoldPlainEarly.Valid s (trace b s) :=
  ⟨fun _ => FFT.polynomial_degree ..,
    yes.padded encoding 0 (fun _ _ => 0) (Nat.le_trans (GoldPlainEarly.depths room).2 (by decide))⟩

theorem bit (b : Bytes) (s : Spec) (len : b.length = s.bytes) (j : Fin 8) :
    (fun x => trace b s x (.bit j)) =
      GoldSample.inputs encoding (.masked 0) b (fun _ _ => 0) j := by
  simp only [GoldSample.inputs,GoldSample.Mode.width,len]
  exact CarryRows.bit encoding b s len _ _ (fun _ _ => 0) j

theorem answers {P : Record.Plan} (d : GoldPlain.Data P) (sel : NativeProjection.Selection)
    (u : LinkedComplete.Field sel) (away : u^(GoldRequest.schedule P 0 sel).n ≠ 1) :
    Answers d.bytes (d.spec sel u) := by
  have short : sel.field.q < 2^254 := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  refine ⟨d.length,by rw [d.length]; have := d.small; omega,
    Nat.lt_trans (by decide) sel.field.prime.1,short,fun a i _ => DigitRequests.coeff_lt _ _ _,?_⟩
  intro a
  have size : (d.weights sel u a).length = d.bytes.length :=
    (GoldOpening.shape _ _ (d.count sel) (PrimeField.encoding sel.field).cast u a).1.trans d.length.symm
  exact (DigitRequests.linear sel.field d.bytes _ size).trans
    (congrArg (PrimeField.val sel.field) (d.linear sel u (by rwa [d.sized sel] at away) a))

#print axioms Answers.valid
#print axioms answers
#print axioms bit
end No.GoldPlainCarry

import SimulationCost
import GoldWriterLaw

/- Draw the simulator's field suffix from one finite byte tape after
   the selection and outside point have been fixed. The native scan
   consumes every rejected word. Only its unread suffix reaches the
   Goldilocks scan, and both exhaustion paths return none. -/
namespace No.SimulationFields
open Encoding (Bytes)
open NativeProjection (Selection)
open ProtectedSetup (Limits Chosen script)
open SimulationStep (nativeCount earlyCount)
open SimulationTape (Tape population)
open GoldWriterScan (Dist words overhead)
open GoldPaddedTape (scan)
open LinkedComplete (Field)
open ProtectedPrefix (rows)

def need (P : Record.Plan) (L : Nat) :=
  32*words (nativeCount P) L + 8*words (earlyCount P) L

variable {P : Record.Plan} {sel : Selection} {u : Field sel} (lim : Limits P) (ok : Chosen P sel u)

-- The coefficient prefix is followed by three seed values, then
-- the three native reserve columns in their original order.
def unpack (xs : List (Field sel)) (ys : List Goldilocks.F) : Option (Tape (script lim ok)) :=
  let n := 2*rows P
  let coeffs := xs.take n
  let rest := xs.drop n
  if h : coeffs.length = n then
    some ⟨⟨coeffs,h.trans (congrArg (2*·) (ProtectedSetup.count P sel).symm)⟩,
      rest.take 3,rest.drop 3,ys⟩
  else none

private def finish (xs : List (Field sel)) (bs : Bytes) : Option (Tape (script lim ok)) := do
  let (ys,_) ← scan ProverBytes.gold (earlyCount P) bs
  unpack lim ok xs ys

def run (bs : Bytes) : Option (Tape (script lim ok)) :=
  (scan (ProtectedBytes.native sel) (nativeCount P) bs).bind fun z => finish lim ok z.1 z.2

private theorem unpacked
    (cs : MaskSampler.Coeff (Field sel) (script lim ok).late.s.n)
    (ks rs : List (Field sel)) (ys : List Goldilocks.F) (keys : ks.length = 3) :
    unpack lim ok (cs.val ++ (ks ++ rs)) ys = some ⟨cs,ks,rs,ys⟩ := by
  have len : cs.val.length = 2*rows P :=
    cs.property.trans (congrArg (2*·) (ProtectedSetup.count P sel))
  simp only [unpack,List.take_left' len,List.drop_left' len,dif_pos len,
    List.take_left' keys,List.drop_left' keys]

private theorem coefficients (n : Nat) :
    (MaskSampler.coefficients sel.field n).map Subtype.val =
      Sampling.draws (List.finRange sel.field.q) (2*n) := by
  simp [MaskSampler.coefficients]
  rfl

-- All accepted lists retain their original order and multiplicity.
-- The first alphabet is split only after the rejection scan.
theorem packed :
    (Sampling.draws (List.finRange sel.field.q) (nativeCount P)).flatMap
      (fun xs => (LateMask.ideal Goldilocks.modulus (earlyCount P)).map (unpack lim ok xs)) =
      (population (script lim ok)).map some := by
  obtain ⟨size,size'⟩ := SimulationStep.tape_shape lim ok
  rw [← size,← size',Nat.add_assoc,FrameView.split_draws,
    FrameView.split_draws _ 3,← coefficients (sel:=sel)]
  simp only [population,LateMask.ideal,List.map_flatMap,List.flatMap_map,
    List.map_map,Function.comp_def]
  rw [List.flatMap_assoc,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro cs _
  rw [List.flatMap_assoc,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro ks hks
  have len : ks.length = 3 := LateMask.draw_length hks
  simp only [List.flatMap_map]
  apply congrArg (List.flatMap · _)
  funext rs
  exact congrArg (List.map · _) (funext (fun ys => unpacked lim ok cs ks rs ys len))

private theorem bind_some {A B : Type} {v : Option A} {x : A} (f : A → Option B)
    (h : v = some x) : v.bind f = f x := by rw [h]; rfl

-- Apply the Goldilocks law to the actual unused bytes after the native
-- scan, charging one tail allowance for each stage.
theorem law {L : Nat} (range : L ≤ 512) :
    Dist (need P L) (2*overhead L) ((population (script lim ok)).map some) (run lim ok) := by
  have half : (ProtectedBytes.native sel).span ≤ sel.field.q + sel.field.q := by
    change 2^254 ≤ sel.field.q + sel.field.q
    have min : 2^253 < sel.field.q := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1
    omega
  rw [← packed lim ok,Nat.two_mul]
  apply GoldWriterScan.stage (ProtectedBytes.native sel) (by decide : 0 < 32) half range
    (nativeCount P) (8*words (earlyCount P) L) (overhead L)
    (LateMask.ideal Goldilocks.modulus (earlyCount P)).length
    (fun xs => (LateMask.ideal Goldilocks.modulus (earlyCount P)).map (unpack lim ok xs))
    (finish lim ok)
  · intro xs _
    refine ⟨List.length_map ..,GoldWriterScan.gold range (earlyCount P) (unpack lim ok xs) ?_⟩
    intro bs ys rest hit
    rw [finish,hit]
    rfl
  · intro bs xs rest hit
    exact bind_some (fun z => finish lim ok z.1 z.2) hit

#print axioms packed
#print axioms law
end No.SimulationFields

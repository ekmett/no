import AdaptiveMerkle
import GoldCubic

/- Public fold challenges and raw query words. The draw lists retain
   order and multiplicity until the batch encoder orders the indices. -/
namespace No.ProtectedDraws
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch.Schedule (Roots)
open ScalarView.Script (Late Observation)
open Goldilocks (F)
open GoldCubic (E)

structure Stream (K : Type) (rounds : Nat) where
  betas : List K
  ids : List Nat
  depth : betas.length = rounds
  count : ids.length = 512

-- Keep an aborting public sampler total for the arithmetic simulation.
-- The renderer must still report failure on the missing branch.
def Stream.ofOption {K : Type} [Zero K] {rounds : Nat} (xs : Option (Stream K rounds)) :=
  xs.getD ⟨List.replicate rounds 0,List.replicate 512 0,List.length_replicate,List.length_replicate⟩

theorem Stream.present {K : Type} [Zero K] {rounds : Nat}
    {xs : Option (Stream K rounds)} {v} (hit : xs = some v) :
    Stream.ofOption xs = v := by subst xs; rfl

structure Draws (sel : Selection) (l g : Nat) where
  native : Roots → AdaptiveScaled.Head (Field sel) → (Field sel → Field sel) →
    Stream (Field sel) (l+1)
  gold : Roots → Late sel → (E → E) → Stream E (g+1)

namespace Draws
variable {sel : Selection} {l g : Nat} (d : Draws sel l g)
  (roots : Roots) (o : Observation sel F E)

def late := d.native roots (AdaptiveScaled.head o.1.1) o.1.2.1
def early := d.gold roots o.1 o.2.2.2.1
def ids := ((d.late roots o).ids, (d.early roots o).ids)
end Draws
#print axioms Stream.present
end No.ProtectedDraws

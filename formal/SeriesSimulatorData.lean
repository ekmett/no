import SeriesOverlay
import SimulationBatchRun

namespace No.SeriesSimulator
set_option autoImplicit false
open SimulationBatch (Slot lift)

abbrev Tagged := Record.Plan × Slot
abbrev Entry := List SaltedBatch.Key × Tagged

def layers (r i : Nat) (bg : SaltedOracle.Oracle) : List Tagged → List Series.Layer
  | [] => []
  | v::vs => (v.1,v.2.layer (lift r i bg)) :: layers r (i+1) bg vs

#print axioms layers
end No.SeriesSimulator

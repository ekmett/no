import GoldTables

/- The batching weights and FRI context depend on the late statement
   and roots alone. Each draw uses a separate hash input. -/
namespace No.GoldMix
open Encoding (Bytes)
open GoldTables (Roots)
open GoldCubic (E)

def seed (late : Bytes) (r : Roots) :=
  (if r.mask.isSome then "No/gold/agreement/v3" else "No/gold/agreement/v1").toUTF8.data.toList ++ late ++ r.last.val ++
    match r.mask with | none => [0] | some m => 1::m.val

def context (hash : GoldFri.Hash) (late : Bytes) (r : Roots) :=
  hash (seed late r ++ "fri".toUTF8.data.toList) 32

def weights (hash : GoldFri.Hash) (late : Bytes) (r : Roots) : Option (List E) := do
  let raw := hash (seed late r ++ "weights".toUTF8.data.toList) (8*1024)
  guard (raw.length = 8*1024)
  let ws ← GoldSampler.challenges 177 raw
  guard (ws.length = 177)
  return ws

#print axioms seed
#print axioms context
#print axioms weights
end No.GoldMix

import PairCompile
import ComponentReplay
import Lean.Data.Json

open No No.Separator No.Separator.Incidence

-- Include points outside each literal interval. Scan the small physical
-- box independently of the normalized supports and of the Rust schedule.
private def rows (p : Record.Plan) (fs : Graph) (ports : List Nat) (pins : Pins) :
    Option (List (List Nat)) := do
  let [s,t,x,y,z,k] := ports | failure
  let ids := (List.range p.slots.length).filter fun i => p.slots[i]? == some none
  guard (k = x ∧ [s,t,x,y,z].Perm ids)
  let c ← PairCompile.compile p fs s t pins
  let swapped ← PairCompile.compile p fs t s pins
  let mut out := #[]
  for a in [:3] do
    for b in [4:9] do
      for i in [:7] do
        for j in [:8] do
          for h in [:8] do
            let row := [(s,a),(t,b),(x,i),(y,j),(z,h)]
            let data ← ids.mapM fun id => row.lookup id
            let xs ← Record.prepare p data
            let v := Record.values xs
            let ok := c.accepts v
            guard (ok == swapped.accepts v)
            guard (ok == (Record.check p data && pins.all fun (id,n) => v id == n))
            if ok then out := out.push data
  return out.toList

private def comparePlan (source air : String) : Option (List Nat × List (List (List Nat))) := do
  let d ← SourceText.problemWith source air []
  guard (Source.certified d.query d.plan d.formula)
  let (ports,sites) ← ComponentReplay.declarations d
  let [s,t,x,y,_,k] := ports | failure
  let fs := sites.map ComponentReplay.Site.factor
  guard (d.plan.gates = fs.flatMap Factor.emit)
  let compile := PairCompile.compile d.plan fs s t
  -- A pin on an axis or literal, or two pins on the same original
  -- coordinate, cannot be accepted as an independent private column.
  let lit := d.plan.slots.findIdx Option.isSome
  for bad in [[(s,0)],[(lit,0)],[(x,3),(k,3)],[(x,2^d.plan.width)]] do
    guard (compile bad).isNone
  for bad in [Factor.less s t,.different x y,.equal t x,.between s t y] do
    guard (PairCompile.compile d.plan (bad :: fs) s t []).isNone
  let groups ← [[],[(k,3)],[(y,4)],[(x,0)],[(x,3)]].mapM (rows d.plan fs ports)
  return (ports,groups)

def main (paths : List String) : IO Unit := do
  let [path] := paths | throw (IO.userError "expected a natural source file")
  let source ← IO.FS.readFile path
  let air ← (← IO.getStdin).readToEnd
  let some result := comparePlan source air | throw (IO.userError "pair normalization mismatch")
  IO.println (Lean.toJson result).compress

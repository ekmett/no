import CoverTrace
import Lean.Data.Json

open No No.DynamicReplay No.DynamicReplay.Cover

private structure Observation where
  groups : List (List Nat × List Nat)
  sides : List (List Nat × List Nat)
  holes : List Row
  primary : Nat
  width : Nat
  rows : List (List Nat)
  answer : Option (List Row)
  events : List (List Nat)
  stops : List (List (List Nat))
  deriving Lean.FromJson

-- Enumerate tiny controls directly from the first group containing
-- each wire. Do not use the matrix's candidate intersections here.
private def assignments (gs : List Group) : List Nat → List Values
  | [] => [fun _ => 0]
  | i::is =>
    match gs.find? (fun g => g.free.contains i) with
    | none => []
    | some g =>
      let tail := assignments gs is
      g.pending.flatMap fun x => tail.map fun v j => if i = j then x else v j

private def event : List Nat → Option Search.Event
  | [0,c,0] => some (.column c)
  | [1,i,x] => some (.pick (i,x))
  | [2,c,0] => some (.close c)
  | [3,i,x] => some (.restored (i,x))
  | _ => none

private def closed (s : Incidence) (raw : List (List Nat)) : Option Bool := do
  let jobs ← Search.run s (← raw.mapM event)
  return jobs.isEmpty

private def check (obs : Observation) : Bool := Id.run do
  let gs := obs.groups.zipIdx.map fun ((free,used),i) =>
    Group.mk i (free.length + used.length) free used
  let s : Store := ⟨(gs.flatMap Group.free).eraseDups,gs⟩
  let sides := obs.sides.map fun (free,pins) => Resource.mk free pins
  let domains := fun i => Tally.pack 64 (Distinct.slots.filter fun x => !obs.holes.contains (i,x))
  let p : Projection := ⟨s,domains,sides⟩
  let matrix := if sides.isEmpty then s.incidence else p.incidence
  let expected := matrix.rows.map fun r => r.1 :: r.2 :: matrix.columns r
  if obs.primary != matrix.primary || obs.width != p.width ||
      !decide (obs.rows.Perm expected) then return false
  -- A secondary column can invalidate a row, but cannot start a branch.
  if obs.width > obs.primary && (closed matrix [[0,obs.width,0]]).isSome then return false
  if closed matrix obs.events != some obs.answer.isNone then return false
  if !obs.stops.all (fun stop => closed matrix stop == some false) then return false
  match obs.answer with
  | some answer => return matrix.accept answer
  | none =>
    return !(assignments gs s.wires).any fun v =>
      (gs.all fun g => decide ((g.occupied ++ g.free.map v).Perm (List.range' 1 g.size))) &&
      (sides.all fun g => decide (g.pins ++ g.free.map v).Nodup) &&
      (obs.holes.all fun (i,x) => v i != x)

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.trim.splitOn "\n" do
    let observation ← IO.ofExcept ((Lean.Json.parse line).bind Lean.fromJson?)
    unless check observation do throw (IO.userError s!"cover mismatch {line}")

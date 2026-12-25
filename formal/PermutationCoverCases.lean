import CoverTrace
import Lean.Data.Json

open No No.DynamicReplay No.DynamicReplay.Cover

private structure Observation where
  groups : List (List Nat × List Nat)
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

private def closed (s : Store) (raw : List (List Nat)) : Option Bool := do
  let jobs ← Search.run s (← raw.mapM event)
  return jobs.isEmpty

private def check (obs : Observation) : Bool := Id.run do
  let gs := obs.groups.zipIdx.map fun ((free,used),i) =>
    Group.mk i (free.length + used.length) free used
  let s : Store := ⟨(gs.flatMap Group.free).eraseDups,gs⟩
  let expected := s.rows.map fun r => r.1 :: r.2 :: s.columns r
  if obs.width != s.width || !decide (obs.rows.Perm expected) then return false
  if closed s obs.events != some obs.answer.isNone then return false
  if !obs.stops.all (fun stop => closed s stop == some false) then return false
  match obs.answer with
  | some answer => return s.accept answer
  | none =>
    return !(assignments gs s.wires).any fun v => gs.all fun g =>
      decide ((g.occupied ++ g.free.map v).Perm (List.range' 1 g.size))

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.trim.splitOn "\n" do
    let observation ← IO.ofExcept ((Lean.Json.parse line).bind Lean.fromJson?)
    unless check observation do throw (IO.userError s!"cover mismatch {line}")

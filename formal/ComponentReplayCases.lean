import ComponentReplay
import Lean.Data.Json

/- Differential driver. The Rust observations contain source text, one
   unchanged public plan, the original incidences and its candidate rows. -/
open No No.Separator No.Separator.Incidence No.Separator.ComponentReplay

private structure Row where
  pins : Pins
  key : Nat
  data : List Nat
  columns : List (List (Nat × Nat))
  deriving Lean.FromJson

private structure Line where
  source : String
  plan : String
  family : String
  index : Nat
  boundary : List Nat
  sites : List (List Nat)
  links : Links
  wire : Nat
  shared : List Nat
  ids : List (List Nat)
  rows : List Row
  deriving Lean.FromJson

private def factor : List Nat → Option Factor
  | [0,x] => some (.domain x)
  | [1,x,y,z] => some (.between x y z)
  | [2,x,y] => some (.equal x y)
  | [3,x,y] => some (.different x y)
  | [4,x,y] => some (.less x y)
  | [5,x,y] => some (.atMost x y)
  | [6,x,y,z] => some (.define ⟨.add,x,y,z⟩ true)
  | [7,x,y,z] => some (.define ⟨.mul,x,y,z⟩ true)
  | _ => none

private def site : List Nat → Option Site
  | scope :: limit :: op => return ⟨scope,limit,← factor op⟩
  | _ => none

private structure Witness where
  pins : Pins
  key : Nat
  shown : List Nat
  parts : List Child

private def controls (line : Line) : Option Nat := do
  let sites ← line.sites.mapM site
  let o : Report := ⟨line.family,line.boundary,sites,line.links,line.wire,line.shared⟩
  let build := ComponentReplay.compile line.source line.plan line.index
  let c ← build o
  if !line.shared.isEmpty then guard (build {o with shared := []}).isNone
  let first :: rest := sites | failure
  guard (build {o with links := line.links.dropLast}).isNone
  guard (build {o with sites := {first with declared := first.declared+1} :: rest}).isNone
  guard (build {o with sites := {first with level := first.level+1} :: rest}).isNone

  -- Delete a unary domain check, then rebuild every induced link.
  -- Incidence and the gate list alone still accept this forgery.
  let short := {o with sites := sites.dropLast}
  let fake := {short with links := (List.range c.plan.slots.length).map (incident short.graph)}
  guard (fake.graph.flatMap Factor.emit = c.plan.gates)
  let head :: _ := line.rows | failure
  let split := FixedPorts.condition c.plan line.shared head.pins
  guard (valid split o.wire fake.graph fake.links && (build fake).isNone)

  let d ← SourceText.problemWith line.source line.plan []
  let producer :: _ := producers o.graph | failure
  let mut seen := #[]
  let mut splices := 0
  let mut rebound := false
  for row in line.rows do
    guard (line.ids.length = row.columns.length)
    let parts := line.ids.zipWith Child.mk row.columns
    let accepts := fun parts => c.accepts row.data row.key parts row.pins
    guard (accepts parts && Record.check c.plan row.data)
    guard (accepts parts.reverse && !accepts parts.dropLast && !accepts (parts ++ parts.take 1))
    guard (!c.accepts row.data (row.key+1) parts row.pins)
    if let pin :: rest := row.pins then
      guard (!c.accepts row.data row.key parts rest)
      guard (!c.accepts row.data row.key parts (pin :: row.pins))
      guard (!c.accepts row.data row.key parts ((pin.1,pin.2+1) :: rest))
    let child :: others := parts | failure
    guard (!accepts ({child with ids := child.ids.dropLast} :: others))
    let xs ← Record.prepare c.plan row.data
    let v := Record.values xs
    -- Update the local columns to match a corrupted record. A child's
    -- equation must still reject the corresponding output.
    let changed := fun i => if i = producer.z then v i + 1 else v i
    guard (!replay c.jobs changed (ComponentReplay.children c.jobs changed))

    let shown := Source.answer d.query xs
    for prev in (seen : Array Witness) do
      if row.key == prev.key && row.pins != prev.pins then
        guard (!c.accepts row.data row.key parts prev.pins)
        rebound := true
      if row.key == prev.key && row.pins == prev.pins &&
          (shown == prev.shown || !row.pins.isEmpty) then
        for a in parts, b in prev.parts, k in [:parts.length] do
          if a.sites != b.sites then
            guard (!accepts (parts.set k b))
            splices := splices+1
    seen := seen.push ⟨row.pins,row.key,shown,parts⟩
  if !line.shared.isEmpty then guard (rebound && splices > 0)
  return splices

def main : IO Unit := do
  let text ← (← IO.getStdin).readToEnd
  let mut rows := 0
  let mut splices := 0
  let mut pinned := 0
  for line in TextRecord.lines text do
    let a : Line ← IO.ofExcept ((Lean.Json.parse line).bind Lean.fromJson?)
    let some n := controls a | throw (IO.userError s!"component replay rejected {a.family} {a.index}")
    rows := rows+a.rows.length
    if a.shared.isEmpty then splices := splices+n else pinned := pinned+n
  if splices == 0 then throw (IO.userError "missing same-answer splice control")
  if pinned == 0 then throw (IO.userError "missing same-boundary splice control")
  IO.println s!"{rows} rows, refused {splices} same-answer and {pinned} pinned splices"

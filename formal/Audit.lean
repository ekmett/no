import Lean.Util.CollectAxioms
import Lake.Build.Common

open Lean

-- Reserve *Cases.lean for standalone test programs.
private def driver (file : String) : Bool :=
  file.endsWith "Cases.lean" ||
    ["Audit.lean", "CheckRecord.lean", "Perm9Source.lean", "TrianglePlans.lean"].contains file

-- These readers have no principal theorems to print. Their definitions
-- are still included in the independent check below.
private def readers := [`CoverageText, `FindText, `PlanText, `TermText]

private def allowed := [``propext, ``Classical.choice, ``Quot.sound]

-- Use Lake's per-module diagnostics on both fresh and incremental builds.
private def checkReports (name : Name) : IO Unit := do
  let path := (← findOLean name).withExtension "trace"
  let some (.ok data) ← (Lake.readTraceFile path).toBaseIO
    | throw <| IO.userError s!"Missing or invalid build trace for {name}.lean at {path}"
  let mut reported := false
  for entry in data.log.entries do
    unless entry.level == .info && entry.message.startsWith s!"{name}.lean:" do continue
    if entry.message.endsWith "' does not depend on any axioms" then
      reported := true
    else if let [_, report] := entry.message.splitOn "' depends on axioms: " then
      for ax in (report.stripPrefix "[" |>.stripSuffix "]").splitOn "," do
        unless allowed.contains ax.trim.toName do
          throw <| IO.userError s!"Unexpected axiom in {entry.message}"
      reported := true
  unless reported || readers.contains name do
    throw <| IO.userError s!"Missing #print axioms report for {name}.lean"

private def audit : IO Unit := do
  let inventory ← (← IO.getStdin).readToEnd
  let result : Except String (Array Name) := Json.parse inventory >>= fromJson?
  let names ← IO.ofExcept (result.mapError fun e => s!"Invalid lake query No:modules output: {e}")
  if names.isEmpty then throw <| IO.userError "Empty No library"
  for entry in ← System.FilePath.readDir "." do
    if entry.fileName.endsWith ".lean" && !driver entry.fileName then
      let name := (entry.fileName.stripSuffix ".lean").toName
      unless names.contains name do
        throw <| IO.userError s!"Register {entry.fileName} in the No roots in lakefile.toml"

  -- Traverse every declaration, including private and unprinted ones, using
  -- the same collector as #print axioms. Share visited dependencies.
  initSearchPath (← findSysroot)
  let env ← importModules (names.map fun name => { module := name }) {}
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  for name in names do
    checkReports name
    let some idx := env.getModuleIdx? name
      | throw <| IO.userError s!"Missing module {name}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      count := count + 1
      let (_, next) := ((CollectAxioms.collect c.name).run env).run state
      for ax in next.axioms do
        unless allowed.contains ax do
          throw <| IO.userError s!"{name}.lean: {c.name} depends on unexpected axiom {ax}"
      state := next
  IO.println s!"Checked {count} declarations from {names.size} modules"

def main : IO UInt32 := do
  try
    audit
    return 0
  catch e =>
    IO.eprintln s!"Axiom audit failed: {e}"
    return 1

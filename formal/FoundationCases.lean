import Foundation
import LFSyntax

/- Audit the names installed by the bundled source on every run,
   independent of Lake's module cache. The Rust graph comparisons
   in tests/spine.py check the four elaborated types and bodies
   against Foundation.decl, including grades and product tags. -/
open No No.Foundation

private def compatible (text : String) : Bool :=
  let rows := (LFSyntax.tokens text).foldr (fun x (rows : List (List String)) =>
    if x = ";" then [] :: rows else (x :: rows.headD []) :: rows.tail) []
  let names := rows.filterMap List.head?
  decide names.Nodup && names.all reserved.contains &&
    supported.all fun op => rows.any fun
      | name :: ":" :: fields => name == op.name && fields.contains "="
      | _ => false

def main : IO Unit := do
  let text ← IO.FS.readFile "../src/core/foundation.no"
  unless compatible text do
    throw (IO.userError "missing foundation definition or unreserved foundation name")

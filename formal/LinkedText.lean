import TermLink
import TermText
import CoreText

namespace No.TermLink

-- NO-TERM-1 uses the full type-table position of each sort. NO-CORE-1
-- normally numbers atoms by first occurrence. Align names, including
-- when arrow declarations occur between sort declarations.
structure Decoded where
  sig : Postfix.Signature
  code : List Postfix.Op
  claim : Explicit.Raw
  term : Explicit.Raw

def decode (graph plan witness : String) : Option Decoded := do
  let sig ← TermText.signature plan
  let lines := (TextRecord.lines plan).drop 1
  guard (!lines.any (fun s => s.startsWith "object "))
  let sorts := lines.zipIdx.filterMap fun (s,i) =>
    match s.splitOn " " with
    | ["sort",name] => some (name,i)
    | _ => none
  let (a,t) ← Explicit.decodeWith (fun name _ => sorts.lookup name) graph
  guard (witness.utf8ByteSize ≤ 1048576)
  let code ← (TextRecord.lines witness).mapM TermText.instruction
  return ⟨sig,code,a,t⟩

def validate (graph plan witness : String) : Bool :=
  (decode graph plan witness).any fun d => linked d.sig d.code d.claim d.term

theorem sound {graph plan witness} (ok : validate graph plan witness = true) :
    ∃ d, decode graph plan witness = some d ∧
    ∃ c, Postfix.build d.sig d.code = some c ∧
      Explicit.readTy [] d.claim = some (proposition d.sig) ∧
      Explicit.corresponds [] d.term (binders d.sig.grades c.e) = true ∧
      Levels.accepts (proposition d.sig) (binders d.sig.grades c.e) = true := by
  cases read : decode graph plan witness with
  | none => simp [validate,read] at ok
  | some d =>
    refine ⟨d,rfl,exact_graph ?_⟩
    simpa [validate,read] using ok

#print axioms sound

end No.TermLink

import SubjectTagProof

/- Compare successful roots to an independently expected observation
   of the closed constructor tree, including the order and original
   grade of each direct recursive field. -/
open No No.EventText

private def grade : Kernel.Grade → String
  | .zero => "0"
  | .one => "1"
  | .many => "w"

private def labels (d : DataBlock) : Nat → IndexPositive.Subject → Option (List String)
  | 0,_ => none
  | fuel+1,.node family slot fields => do
    guard (family = d.family.id ∧ d.first ≤ slot)
    let (name,_) ← d.ctors[slot-d.first]?
    let parts ← fields.mapM fun field => do
      match field with
      | .natural q x => return [s!"n{grade q}={x}"]
      | .child q _ v => return s!"c{grade q}" :: (← labels d fuel v)
      | _ => failure
    return name :: parts.flatten

-- An open selector retains all tags in constructor order. At a
-- closed subject, read its tree and compute the selected tag.
private def tag (text dag : String) (m : Eliminators.Rule) : Option String := do
  if !Subject.Tag.accept text dag m then return "reject"
  let s ← Subject.Tag.source text m
  if !s.scope.isEmpty then return "tags " ++ String.intercalate " " (s.labels.map toString)
  let g ← Subject.read s.h s.extra dag
  let r ← Subject.Tag.request s g
  let (ns,v) ← IndexPositive.Subject.read s.d r.subject
  let n := Subject.Tag.compute s.d s.labels (IndexPositive.address ns) v
  let .node _ _ fs := v
  let children ← (IndexPositive.Subject.requests m fs).mapM fun req => do
    let k := Subject.Tag.compute s.d s.labels req.index req.value
    return s!"{grade req.grade}={k}" :: (← labels s.d 256 req.value)
  return String.intercalate " " (s!"tag {n}" :: children.flatten)

private def observe (kind text dag : String) : Option String := do
  let m ← match kind with
    | "caseDep" => some Eliminators.Rule.dependent
    | "ind" => some Eliminators.Rule.induction
    | _ => none
  if !Subject.accept text dag m then return ← tag text dag m
  let s ← Subject.source text m
  if !s.scope.isEmpty then return "open"
  let (ns,v) ← IndexPositive.Subject.read s.d s.subject
  guard (s.indices.mapM IndexPositive.Subject.natural = some ns)
  return String.intercalate " " (← labels s.d 256 v)

def main : IO Unit := do
  let chunks := (← (← IO.getStdin).readToEnd).trim.splitOn "\n\n"
  for chunk in chunks do
    let kind :: lines := chunk.splitOn "\n" | throw (IO.userError "missing subject case")
    let (source, graph) := lines.span (· != "NO-LF-1")
    if graph.isEmpty then throw (IO.userError "missing subject graph")
    let src := String.intercalate "\n" source
    let some result := observe kind src (String.intercalate "\n" graph ++ "\n") |
      throw (IO.userError "invalid subject readback")
    IO.println result

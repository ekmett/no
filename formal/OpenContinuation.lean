import ScheduleCursor
import ScheduleReplay

/- Opening a single binding at a linear continuation. Use the bounded
   LF graph reader to propose the context and instantiation. Acceptance
   always checks those terms again at the actual graph addresses. -/
namespace No.Coverage.Schedule.Data.Live
open Explicit (Raw)
open RuleTree (Term)

private def payload (n depth : Nat) : Raw → Option P
  | .var i => do
    guard (i < depth ∧ depth ≤ n+i)
    return .var (n+i-depth)
  | .atom k => some (.symbol k)
  | .app f x => return .app (← payload n depth f) (← payload n depth x)
  | _ => none

private def peel (seen : List (Kernel.Grade × Raw)) : Raw → Option (Context × P × P)
  | .pi .one (.pi .many (.app (.app _ x) y) (.pi .one _ _)) _ => do
      let n := seen.length
      let ctx ← seen.zipIdx.mapM fun ((q,t),i) => do return (q,← payload n (n-1-i) t)
      return (ctx,← payload n n x,← payload n n y)
  | .pi q a b => peel ((q,a)::seen) b
  | _ => none

private def supplied (n : Nat) : Nat → Raw → Option P
  | 0,.lam (.app (.app (.var 0) proof) _) => payload n (n+1) proof
  | i+1,.lam e => supplied n i e
  | _,_ => none

private def decode (d : Checked) (g : Source.Rows) : Option (Array Explicit.Entry) := do
  let names := Source.required d
  let mut nodes : Array Explicit.Entry := #[]
  for row in g do
    let node ← match row.splitOn " " with
      | ["const",name,t] => do
        guard ((← EventText.number t) < nodes.size ∧ name ∈ names)
        pure ⟨.atom (2 * names.idxOf name),1,1⟩
      | tag :: fields =>
        let op := if tag == "implicit" || tag == "arrow" then "pi" else tag
        Explicit.node nodes [] (fun _ _ => none) (op :: fields)
      | [] => failure
    guard (nodes.size < 16384 ∧ node.size ≤ 32768 ∧ node.depth ≤ 256)
    nodes := nodes.push node
  return nodes

-- Propose an input from the checked goal alone. The cursor still
-- checks the full type and the supplied term on replay.
def goalAt (d : Checked) (g : Source.Rows) (i : Nat) : Option (Context × P × P) := do
  let nodes ← decode d g
  peel [] (← nodes[i]?).raw

private def recover (d : Checked) (g : Source.Rows) (footer : String) : Option Frame := do
  let ["bind",_,ty,term] := footer.splitOn " " | failure
  let nodes ← decode d g
  let a ← nodes[← EventText.number ty]?
  let b ← nodes[← EventText.number term]?
  let (ctx,x,y) ← peel [] a.raw
  return ⟨ctx,x,y,← supplied ctx.length ctx.length b.raw⟩

def full (a : Frame) : Usage.Env :=
  List.replicate (Levels.keys (a.ctx.map Prod.fst)).length true

-- A typed derivation and a live answer are necessary but the actual
-- continuation might still receive an unrelated value. Only checkOpen
-- below checks the binding's type and implementation against one answer.
def proposal (d : Checked) (g : Source.Rows) (footer : String) : Option (Frame × Term) := do
  let p ← d.group.members.find? (·.family == d.group.root)
  guard (Source.Replay.declarations d g)
  let a ← recover d g footer
  let n := a.ctx.length
  guard (inScope n a.input && inScope n a.answer && inScope n a.proof)
  guard (admits d a.ctx p && typed d a.ctx p.family a.input a.answer)
  let t ← replay d a.ctx 256 p.family [a.input] a.answer a.proof
  guard (execute d a.ctx (full a) a.answer = some [])
  return (a,t)

def checkOpen (metadata headers : List String) (frozen plan name dag : String) :
    Option (Frame × Term) := do
  let d ← check metadata headers frozen plan
  let footer :: rest := (← EventText.tableBody "NO-LF-1" dag 1048576).reverse | failure
  let g := rest.reverse
  let (a,t) ← proposal d g footer
  let (ty,term) ← roots d g a 0 a.ctx.reverse
  guard (footer = s!"bind {name} {ty} {term}")
  return (a,t)

theorem checked_open {metadata headers frozen plan name dag a t}
    (ok : checkOpen metadata headers frozen plan name dag = some (a,t)) :
    ∃ d p g, ∃ ty term : Nat,
      check metadata headers frozen plan = some d ∧
      p ∈ d.group.members ∧ p.family = d.group.root ∧
      EventText.tableBody "NO-LF-1" dag 1048576 = some (g ++ [s!"bind {name} {ty} {term}"]) ∧
      Source.Replay.declarations d g ∧ Cursor d g a 0 a.ctx.reverse ty term ∧
      inScope a.ctx.length a.input ∧ inScope a.ctx.length a.answer ∧ inScope a.ctx.length a.proof ∧
      admits d a.ctx p ∧
      typed d a.ctx p.family a.input a.answer ∧
      replay d a.ctx 256 p.family [a.input] a.answer a.proof = some t ∧
      Presents d a.proof t ∧ Fold.Execution d.group (argument d a.ctx) Fold.anyClause p.family [a.input] a.answer t ∧
      execute d a.ctx (full a) a.input = some [] ∧ execute d a.ctx (full a) a.answer = some [] ∧
      ∀ bits : Usage.Env, bits.length ≤ (Levels.keys (a.ctx.map Prod.fst)).length →
        execute d a.ctx bits a.input = execute d a.ctx bits a.answer := by
  unfold checkOpen at ok
  obtain ⟨d,built,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨lines,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  case h_2 => cases ok
  next footer rest layout =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨a,t,prepared,ty,term,read,final,rfl,rfl⟩ := ok
    simp [proposal,guard,Option.bind_eq_some_iff] at prepared
    obtain ⟨p,member,decls,a,_,⟨x,y,w⟩,⟨world,typed⟩,_,run,live,rfl,rfl⟩ := prepared
    have contains := List.mem_of_find?_eq_some member
    obtain ⟨tree,exec⟩ := replayed run
    have fields := linked built contains world (bits:=full a) (by simp [full]) typed exec
    refine ⟨d,p,rest.reverse,ty,term,built,contains,by simpa using List.find?_some member,
      ?_,decls,cursor read,x,y,w,world,typed,run,tree,exec,fields.2.2.2.2.2.trans live,live,?_⟩
    · rw [body,← List.reverse_reverse lines,layout,final]; simp
    · intro bits fit
      exact (linked built contains world fit typed exec).2.2.2.2.2

#print axioms checked_open
end No.Coverage.Schedule.Data.Live

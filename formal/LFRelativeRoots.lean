import LFRelativeSequence
import LFRelativeGraph

/- Bindings and terminal queries share one postorder syntax table.
   Neither kind of judgment occupies a syntax address. Only a bind
   installs a name which can be referenced by a later definition. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
open EventText (number postorder)
open EventText.Subject (State Symbol)

structure Root where
  ordinal : Nat
  goal : Nat
  value : Nat
  term : Raw
  frontier : Nat
  actual : Raw

namespace Roots

structure Buffer where
  graph : State := {}
  previous : List Root := []
  pending : List Nat
  remaining : Nat := Eliminators.Signature.revealLimit
  known : {m : Std.HashMap Nat Root // ∀ (i : Nat) (r : Root), m[i]? = some r →
    r ∈ previous ∧ r.ordinal = i} := ⟨∅,by simp⟩

def remember (st : Buffer) (r : Root) (more : List Nat) (left : Nat) (install : Bool) : Buffer :=
  ⟨st.graph,r::st.previous,more,left,
    if install then st.known.val.insert r.ordinal r else st.known.val,by
    intro i p hit
    split at hit
    case isFalse =>
      obtain ⟨mem,eq⟩ := st.known.property i p hit
      exact ⟨List.mem_cons_of_mem _ mem,eq⟩
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    next eq =>
      cases hit
      exact ⟨List.mem_cons_self,by simpa using eq⟩
    obtain ⟨mem,eq⟩ := st.known.property i p hit
    exact ⟨List.mem_cons_of_mem _ mem,eq⟩⟩

private def increasing (start : Nat) : List Nat → Bool
  | [] => true
  | i::rest => if start ≤ i then increasing (i+1) rest else false

structure Context where
  symbols : SymbolTable
  targets : Std.HashSet Nat
  entries : Array Entry
  queries : Array Query

def source (s : Schedule) : Source := ⟨s.decls,"",.universe,[]⟩

def earlier (i : Nat) (sym : Symbol) :=
  match sym.head with
  | .atom k => decide (k < i+3)
  | .nat | .lt | .ne => true
  | _ => false

def ordinary (ctx : Context) (sym : Symbol) :=
  match sym.head with
  | .atom (k+3) => !ctx.targets.contains k
  | _ => true

-- A synthesized global in the original graph must be spelled as a
-- definition with the very same two roots as its earlier binding.
def extra (ctx : Context) (state : Buffer) (sym : Symbol) (name : String)
    (ty : Nat) : Option Nat → Option (List Nat)
  | none => do
    guard (name ≠ "void" ∧ ordinary ctx sym)
    return []
  | some body => do
    guard (body < state.graph.nodes.size)
    if name = "void" then
      guard (state.graph.inspect body = some (voidBody,["pi"]))
    else
      let .atom (i+3) := sym.head | failure
      let root ← state.known.val[i]?
      guard (root.goal = ty ∧ root.value = body)
    return [body+1]

def declare (ctx : Context) (st : Buffer) (i : Nat) (text name : String) (ty : Nat)
    (body : Option Nat) : Option State := do
  let sym ← ctx.symbols[name]?
  guard (earlier i sym)
  let deps ← extra ctx st sym name ty body
  st.graph.declare ctx.symbols text name ty [] deps

-- A decision is a single syntax node. Its expected comparison and
-- truth are checked in the judgment, never inferred from a graph edge.
def decision (s : State) : State :=
  {s with
    seen := s.seen.insert "decide"
    nodes := s.nodes.push ⟨.decide,1,1⟩
    tags := s.tags.push id
    order := s.order.push ⟨[],true⟩}

def node (ctx : Context) (st : Buffer) (i : Nat) (text : String) : Option State := do
  guard (!st.graph.seen.contains text)
  if text = "decide" then pure (decision st.graph) else
  match text.splitOn " " with
  | ["const",name,a] => declare ctx st i text name (← number a) none
  | ["def",name,a,b] => declare ctx st i text name (← number a) (some (← number b))
  | fields => st.graph.syntaxRow text fields

def frontier (st : Buffer) :=
  (st.previous.head?.map Root.frontier).getD 0

-- The graph supplies the goal separately from the public query
-- template. A ground query, like a binding, must match it exactly.
-- Open queries are instantiated and checked at the completed prefix.
def finish (ctx : Context) (st : Buffer) (i a b : Nat) (goal : Raw) (binders : List String) (arity : Nat) :
    Option Root := do
  guard (st.graph.nodes.size = max (frontier st) (max (a+1) (b+1)))
  let (actual,shape) ← st.graph.inspect a
  guard (shape = binders ∧ (arity = 0 → actual = goal))
  let (term,tags) ← st.graph.inspect b
  guard (consumeTags term tags = some [])
  guard (Syntax.closedComparisons ctx.entries i actual && Syntax.closedComparisons ctx.entries i term)
  return ⟨i,a,b,term,st.graph.nodes.size,actual⟩

def close (ctx : Context) (st : Buffer) (i : Nat) (name : String) (a b : Nat) :
    Option Root := do
  let e ← ctx.entries[i]?
  guard (e.name = name ∧ LFSyntax.constantName name)
  finish ctx st i a b e.ty e.binders 0

def answer (ctx : Context) (st : Buffer) (i : Nat) (line : String) (a b : Nat) :
    Option Root := do
  guard (ctx.entries.size ≤ i)
  let q ← ctx.queries[i-ctx.entries.size]?
  guard (line = q.pattern)
  finish ctx st i a b q.goal [] q.arity

-- Parse an annotation and the immediately following check as one
-- event. The physical line limit is checked before pairing.
structure Item where
  text : String
  annotation : Option String := none

def Item.lines (e : Item) :=
  match e.annotation with
  | none => [e.text]
  | some name => [name,e.text]

def items : List String → List Item → Option (List Item)
  | [],rev => some rev.reverse
  | line::more,rev =>
    if line.startsWith "query " then
      match more with
      | [] => none
      | check::rest => items rest (⟨check,some line⟩::rev)
    else items more (⟨line,none⟩::rev)

-- Inspection expands each root's binder tags. Charge its tree size
-- before expansion, even for repeated references to a shared root.
-- A definition's body is checked by address, except for built-in void.
private def cost (st : Buffer) (x : String) : Option Nat := do
  return (← st.graph.nodes[← number x]?).size

def debit (st : Buffer) (fields : List String) : Option Nat := do
  let count ← match fields with
    | ["bind",_,a,b] | ["check",a,b] | ["def","void",a,b] => do pure ((← cost st a) + (← cost st b))
    | ["const",_,a] | ["def",_,a,_] => cost st a
    | _ => pure 0
  guard (count ≤ st.remaining)
  return st.remaining - count

def step (ctx : Context) (st : Buffer) (item : Item) : Option Buffer := do
  let i::more := st.pending | failure
  let fields := item.text.splitOn " "
  let left ← debit st fields
  match item.annotation,fields with
  | none,["bind",name,a,b] =>
    let root ← close ctx st i name (← number a) (← number b)
    return remember st root more left true
  | some line,["check",a,b] =>
    let root ← answer ctx st i line (← number a) (← number b)
    return remember st root more left false
  | none,_ =>
    let g ← node ctx st (min i ctx.entries.size) item.text
    return {st with graph := g, remaining := left}
  | _,_ => failure

def order (roots : List Root) :=
  roots.flatMap fun r => [r.goal+1,r.value+1]

-- These two constants have dedicated Raw constructors. They have
-- declaration rows in a graph but no index in the source signature.
def comparison (op : Raw) : Symbol := ⟨op,Eliminators.comparisonType,["arrow","arrow"]⟩

def withComparisons (table : SymbolTable) : SymbolTable :=
  (table.insert "lt" (comparison .lt)).insert "ne" (comparison .ne)

def context (s : Schedule) (symbols : SymbolTable) : Context :=
  ⟨withComparisons symbols,Std.HashSet.ofList s.targets,s.decls.toArray,s.queries.toArray⟩

end Roots
open Roots

def readState (s : Schedule) (dag : String) : Option Buffer := do
  let lines ← EventText.tableBody "NO-LF-1" dag 262144
  let pending := s.slots
  let stop := s.decls.length
  guard (lines.length ≤ 16384 ∧ (2 ≤ pending.length ∨ 0 < s.queries.length) ∧
    increasing 0 pending ∧ s.targets.all (fun i => decide (i < stop)))
  let events ← items lines []
  let symbols ← dictionary (source s)
  let done ← events.foldlM (step (context s symbols)) {pending}
  guard (done.pending = [] ∧ postorder done.graph.order (order done.previous.reverse))
  return done

def read (s : Schedule) (dag : String) : Option (List Root) :=
  (readState s dag).map fun st => st.previous.reverse

-- The syntax slots are shared across binds. Prior bodies can only
-- reappear under their definition with the original type and term.
#guard Id.run do
  let some s := parse "a : type\nx : a\n%synth u : a\n%synth v : a\n" | return false
  let start := "NO-LF-1\ntype\nconst a 0\nconst x 1\nbind u 1 2\n"
  let via := fun line => (read s (start ++ line ++ "\nbind v 1 3\n")).isSome
  return (read s (start ++ "bind v 1 2\n")).isSome && via "def u 1 2" &&
    !via "def u 1 1" && !via "const u 1" && !via "def v 1 2"

-- A graph can have the right final postorder but put the second
-- binding's new syntax before the first binding. Check each boundary.
#guard Id.run do
  let some s := parse "a : type\nx : a\ny : a\n%synth u : a\n%synth v : a\n" | return false
  let start := "NO-LF-1\ntype\nconst a 0\nconst x 1\n"
  let good := "bind u 1 2\nconst y 1\nbind v 1 3\n"
  let bad := "const y 1\nbind u 1 2\nbind v 1 3\n"
  return (read s (start ++ good)).isSome && (read s (start ++ bad)).isNone

#guard Id.run do
  let some s := parse "a : type\n%synth u : a -o a\n%synth v : a -o a\n" | return false
  let valid := fun op => (read s ("NO-LF-1\ntype\nconst a 0\n" ++ op ++
    " 1 1\nvar 0\nlam 3\nbind u 2 4\nbind v 2 4\n")).isSome
  return valid "arrow 1" && !valid "pi 1" && !valid "arrow w"

-- Two query judgments may share both roots. Each needs its own
-- adjacent annotation and check, even when the spelling is identical.
#guard Id.run do
  let some s := parse "a : type\nx : a\n%query a\n%query a\n" | return false
  let start := "NO-LF-1\ntype\nconst a 0\nconst x 1\n"
  let head := "query (a)\n"
  let check := "check 1 2\n"
  let valid := fun rest => (read s (start ++ rest)).isSome
  return valid (head ++ check ++ head ++ check) &&
    !valid (head ++ head ++ check ++ check) && !valid (head ++ check ++ check) &&
    !valid (head ++ check ++ "query (x)\n" ++ check) && !valid (head ++ check ++ head)

-- The primitive type and the decision are independent syntax rows.
-- Neither a different grade nor a different written binder can stand
-- in for either erased arrow.
#guard Id.run do
  let some s := parse "a : type\nstep : ne 1 0 -o a\n%query a" | return false
  let valid := fun tag cmp proof =>
    let dag := "NO-LF-1\ntype\nconst a 0\nconst nat 0\n" ++ tag ++ " 2 0\narrow 0 2 3\n" ++
      cmp ++ "\nnum 1\napp 5 6\nnum 0\napp 7 8\narrow 1 9 1\nconst step 10\n" ++
      proof ++ "\napp 11 12\nquery (a)\ncheck 1 13\n"
    match read s dag with
    | some [r] => r.term == .app (.atom 4) .decide
    | _ => false
  return valid "arrow 0" "const ne 4" "decide" &&
    ["pi 0","implicit 0","arrow 1"].all (fun tag => !valid tag "const ne 4" "decide") &&
    ["const ne 3","const lt 4","def ne 4 0"].all (fun row => !valid "arrow 0" row "decide") &&
    !valid "arrow 0" "const ne 4" "decide 9"

#print axioms read
end No.LFRelative.Sequence

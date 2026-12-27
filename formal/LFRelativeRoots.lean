import LFRelativeSequence
import LFRelativeGraph

/- All bindings share the original postorder syntax table. A bind
   records roots but does not occupy a syntax address. The current
   source slot limits global visibility at every declaration row. -/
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

namespace Roots

structure Buffer where
  graph : State := {}
  previous : List Root := []
  pending : List Nat
  remaining : Nat := Eliminators.Signature.revealLimit
  known : {m : Std.HashMap Nat Root // ∀ (i : Nat) (r : Root), m[i]? = some r →
    r ∈ previous ∧ r.ordinal = i} := ⟨∅,by simp⟩

def remember (st : Buffer) (r : Root) (more : List Nat) (left : Nat) : Buffer :=
  ⟨st.graph,r::st.previous,more,left,st.known.val.insert r.ordinal r,by
    intro i p hit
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

def source (s : Schedule) : Source := ⟨s.decls,"",.universe,[]⟩

def earlier (i : Nat) (sym : Symbol) :=
  match sym.head with
  | .atom k => decide (k < i+3)
  | .nat => true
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

def node (ctx : Context) (st : Buffer) (i : Nat) (text : String) : Option State := do
  guard (!st.graph.seen.contains text)
  match text.splitOn " " with
  | ["const",name,a] => declare ctx st i text name (← number a) none
  | ["def",name,a,b] => declare ctx st i text name (← number a) (some (← number b))
  | fields => st.graph.syntaxRow text fields

def frontier (st : Buffer) :=
  (st.previous.head?.map Root.frontier).getD 0

def close (ctx : Context) (st : Buffer) (i : Nat) (name : String) (a b : Nat) :
    Option Root := do
  let e ← ctx.entries[i]?
  guard (e.name = name ∧ LFSyntax.constantName name)
  guard (st.graph.nodes.size = max (frontier st) (max (a+1) (b+1)))
  guard (st.graph.inspect a = some (e.ty,e.binders))
  let (term,tags) ← st.graph.inspect b
  guard (consumeTags term tags = some [])
  return ⟨i,a,b,term,st.graph.nodes.size⟩

-- Inspection expands each root's binder tags. Charge its tree size
-- before expansion, even for repeated references to a shared root.
-- A definition's body is checked by address, except for built-in void.
private def cost (st : Buffer) (x : String) : Option Nat := do
  return (← st.graph.nodes[← number x]?).size

def debit (st : Buffer) (fields : List String) : Option Nat := do
  let count ← match fields with
    | ["bind",_,a,b] | ["def","void",a,b] => do pure ((← cost st a) + (← cost st b))
    | ["const",_,a] | ["def",_,a,_] => cost st a
    | _ => pure 0
  guard (count ≤ st.remaining)
  return st.remaining - count

def step (ctx : Context) (st : Buffer) (text : String) : Option Buffer := do
  let i::more := st.pending | failure
  let left ← debit st (text.splitOn " ")
  match text.splitOn " " with
  | ["bind",name,a,b] =>
    let root ← close ctx st i name (← number a) (← number b)
    return remember st root more left
  | _ => return {st with graph := ← node ctx st i text, remaining := left}

def order (roots : List Root) :=
  roots.flatMap fun r => [r.goal+1,r.value+1]

def context (s : Schedule) (symbols : SymbolTable) : Context :=
  ⟨symbols,Std.HashSet.ofList s.targets,s.decls.toArray⟩

end Roots
open Roots

def readState (s : Schedule) (dag : String) : Option Buffer := do
  let lines ← EventText.tableBody "NO-LF-1" dag 262144
  guard (lines.length ≤ 16384 ∧ 2 ≤ s.targets.length ∧ increasing 0 s.targets)
  let symbols ← dictionary (source s)
  let done ← lines.foldlM (step (context s symbols)) {pending := s.targets}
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

#print axioms read
end No.LFRelative.Sequence

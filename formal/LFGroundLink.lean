import LFGroundTape
import LFRelativeSolve
import LFRelativeReadback

/- The selected forest belongs to the public source. Only solve
   chooses arms. A supplied graph or record fixes its own caller. -/
namespace No.LFRelative.Ground
set_option autoImplicit false

-- Mark the root, then the children of the first arm at each reached
-- site. Child addresses follow the parent. Inactive sites use OFF.
def First.step (seen : Std.HashSet Nat) (i : Nat) (s : Site) : Std.HashSet Nat :=
  if i ∈ seen then
    match s.arms with
    | [] => seen
    | a::_ => a.kids.foldl (fun acc j => acc.insert j) seen
  else seen

def First.visit : Table → Nat → Std.HashSet Nat → Std.HashSet Nat
  | [],_,seen => seen
  | s::ss,i,seen => First.visit ss (i+1) (First.step seen i s)

def First.active (ss : Table) := First.visit ss 0 ((∅ : Std.HashSet Nat).insert 0)

def first (ss : Table) : Select.Pick :=
  let active := First.active ss
  ⟨0,0 :: (List.range ss.length).map fun i => if i ∈ active then 1 else 0⟩

namespace Target
variable {source path : String} (t : Target source path)

-- The authenticated graph has to match the decoded term exactly,
-- including every occurrence of a repeated argument.
def inputs (dag : String) : Option (List Nat) := do
  let (g,_) ← (checkGraph t.s dag t.left).toOption
  let words ← (encode t.ss g.term).bind t.block.encode
  guard (Record.check t.tape words)
  guard (t.read words = some g.term)
  return words

-- GoldValues.record proves roundtrip for these checked words.
def record (dag : String) : Option String :=
  (t.inputs dag).map (fun words => Compare.words words ++ "\n")

def link (plan record : String) (dag : Option String) : Bool :=
  plan == t.text && (Boundary.record t.tape record).any fun words =>
    match dag with
    | none => Record.check t.tape words
    | some graph => t.inputs graph == some words

def display (words : List Nat) : Option String :=
  (t.read words).bind (Readback.render t.s)

def render (words : List Nat) : Option String :=
  if Record.check t.tape words then t.display words else none

-- The encoding is total on these targets (Target.solved_some).
def solve : Except SolveFailure (List Nat) :=
  match t.block.encode (first t.ss) with
  | some words => .ok words
  | none => .error .exhausted

#print axioms inputs
#print axioms record
#print axioms link
#print axioms display
#print axioms render
#print axioms solve
end Target
end No.LFRelative.Ground

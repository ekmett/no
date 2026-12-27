import LFRelativeSource

/- Ground LF query arguments. Allocate in left-to-right postorder.
   Names occupy fresh positions, while a literal or a computation on
   the very same operand positions can reuse an earlier address. -/
namespace No.LFRelative.Sequence.Anf
set_option autoImplicit false
open Explicit (Raw)

inductive Op
  | add
  | mul
  deriving DecidableEq, Hashable

def Op.head : Op → Raw
  | .add => .add
  | .mul => .mul

def operation : Raw → Option Op
  | .add => some .add
  | .mul => some .mul
  | _ => none

structure Ref where
  index : Nat
  text : String

def temp (i : Nat) : Ref := ⟨i,s!"%{i}"⟩

structure Binding where
  out : Nat
  op : Op
  lhs : Ref
  rhs : Ref

def Binding.row (d : Binding) : String :=
  let name := match d.op with | .add => "+" | .mul => "*"
  s!"%{d.out} := ({name} {d.lhs.text} {d.rhs.text})"

structure Builder where
  next : Nat := 0
  literals : Std.HashMap Nat Nat := ∅
  terms : Std.HashMap (Op × Nat × Nat) Nat := ∅
  rows : Array Binding := #[]

def emit (s : Builder) (op : Op) (x y : Ref) : Builder :=
  {s with next := s.next+3
          terms := s.terms.insert (op,x.index,y.index) s.next
          rows := s.rows.push ⟨s.next,op,x,y⟩}

def lower (c : Context) (numeric : Bool) : Raw → Builder → Option (Ref × Builder)
  | .atom (i+3), s => do
    let d ← c.decls[i]?
    guard (c.names[d.name]? = some (i,[]) ∧ (numeric → d.ty = .nat))
    return (⟨s.next,"(" ++ d.name ++ ")"⟩,{s with next := s.next+1})
  | .num n, s => do
    guard (n < 2^256)
    match s.literals[n]? with
    | some i => return (⟨i,toString n⟩,s)
    | none => return (⟨s.next,toString n⟩,
        {s with next := s.next+1, literals := s.literals.insert n s.next})
  | .app (.app f a) b, s => do
    let op ← operation f
    let (x,u) ← lower c true a s
    let (y,v) ← lower c true b u
    match v.terms[(op,x.index,y.index)]? with
    | some i => return (temp i,v)
    | none => return (temp v.next,emit v op x y)
  | _,_ => none

def fields (c : Context) : List Raw → Builder → Option (List Ref × Builder)
  | [],s => some ([],s)
  | t::ts,s => do
    let (r,b) ← lower c false t s
    let (refs,out) ← fields c ts b
    return (r::refs,out)

def display (name : String) (refs : List Ref) (rows : List Binding) :=
  let goal := "(" ++ String.intercalate " " (name :: refs.map Ref.text) ++ ")"
  String.intercalate "\nquery " (rows.map Binding.row ++ [goal])

-- The source reader bounds the complete tree before this traversal.
-- Include the final judgment when checking the event line limit.
def render (c : Context) (name : String) (args : List Raw) : Option String := do
  let (refs,s) ← fields c args {}
  guard (0 < s.rows.size ∧ s.rows.size < 16384)
  return display name refs s.rows.toList

#print axioms operation
#print axioms emit
#print axioms lower
#print axioms fields
#print axioms display
#print axioms render
end No.LFRelative.Sequence.Anf

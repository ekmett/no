import LFSequenceSpine
import RawDistinct

/- A template retains its complete fixed term, including any dependent
   prefix. Each additional application selects one visible global by
   ordinal. Equality of labels or bodies never identifies names. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)

structure Template where
  head : Raw
  args : List (List Nat)

namespace Template

def fixed (t : Raw) : Template := ⟨t,[]⟩

def sizes (t : Template) := t.args.map List.length

def Valid (t : Template) : Prop := ∀ xs ∈ t.args, xs ≠ [] ∧ xs.Nodup

def valid (t : Template) : Bool :=
  t.args.all fun xs => !xs.isEmpty && RawDistinct.fresh xs {}

def plug (head : Raw) (args : List Nat) : Raw :=
  args.foldl (fun f j => .app f (.atom j)) head

def select : List (List Nat) → List Nat → Option (List Nat)
  | [],[] => some []
  | xs::rest,j::js => do return (← xs[j]?) :: (← select rest js)
  | _,_ => none

def render (t : Template) (js : List Nat) : Option Raw :=
  (select t.args js).map (plug t.head)

def anchor (t : Template) := t.render (List.replicate t.args.length 0)

-- Remove exactly the selected suffix. The remaining term must be
-- syntactically identical to the declared head and its fixed operands.
def peel : Nat → Raw → List Nat → Option (Raw × List Nat)
  | 0,t,acc => some (t,acc)
  | n+1,.app f (.atom i),acc => peel n f (i::acc)
  | _,_,_ => none

def indices : List (List Nat) → List Nat → Option (List Nat)
  | [],[] => some []
  | xs::rest,i::is => do return (← xs.idxOf? i) :: (← indices rest is)
  | _,_ => none

def locate (t : Template) (term : Raw) : Option (List Nat) := do
  let (f,args) ← peel t.args.length term []
  guard (f = t.head)
  indices t.args args

-- For comparison only, expose any fixed trailing globals as singleton
-- domains. This catches overlaps between templates with different cuts.
def split : Raw → List Nat → Raw × List Nat
  | .app f (.atom i),acc => split f (i::acc)
  | h,acc => (h,acc)

def domains (t : Template) : Raw × List (List Nat) :=
  let (head,fixed) := split t.head []
  (head,fixed.map (fun i => [i]) ++ t.args)

def apart : List (List Nat) → List (List Nat) → Bool
  | [],[] => false
  | xs::as,ys::bs =>
    let keys := Std.HashSet.ofList ys
    xs.all (fun i => !keys.contains i) || apart as bs
  | _,_ => true

def disjoint (t u : Template) : Bool :=
  let (h,xs) := t.domains
  let (k,ys) := u.domains
  h != k || apart xs ys

#print axioms render
#print axioms locate
#print axioms disjoint
end Template
end No.LFSequencePlan

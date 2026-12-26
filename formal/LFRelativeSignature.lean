import SubjectGraph
import RawFormation

/- A source-ordered signature for relative LF checking. Addresses of
   graph nodes have no bearing on the identity of a declaration. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open EventText.Subject (Symbol)

structure Entry where
  name : String
  ty : Raw
  binders : List String

structure Source where
  decls : List Entry
  name : String
  goal : Raw
  binders : List String

def intTy := Raw.atom 0
def voidTy := Raw.atom 1
def widen := Raw.atom 2
def voidBody := Raw.pi .zero .universe (.var 0)
def widenTy := Raw.pi .one .nat intTy

def builtinSymbols : List (String × Symbol) :=
  [("nat",⟨.nat,.universe,[]⟩), ("int",⟨intTy,.universe,[]⟩),
   ("void",⟨voidTy,.universe,[]⟩), ("of_nat",⟨widen,widenTy,["arrow"]⟩)]

def Source.symbols (s : Source) : List (String × Symbol) :=
  builtinSymbols ++ s.decls.zipIdx.map fun (d,i) => (d.name,⟨.atom (i+3),d.ty,d.binders⟩)

def primitive : Eliminators.Prefix :=
  ⟨id,fun i => if i = 1 then some voidBody else none,fun _ => none,none⟩

def Source.prefixAt (s : Source) (stop : Nat) : Eliminators.Signature where
  env := primitive
  globals := fun
    | 0 | 1 => some .universe
    | 2 => some widenTy
    | i+3 => if i < stop then s.decls[i]?.map Entry.ty else none
  locals := []
  fuel := 1

def Source.signature (s : Source) := s.prefixAt s.decls.length

theorem Source.prior (s : Source) (stop i : Nat) :
    (s.prefixAt stop).globals (i+3) =
      if i < stop then s.decls[i]?.map Entry.ty else none := rfl

-- A single conversion before traversing the header lets all prefixes
-- share the same constant-time lookup table.
def arrayPrefix (rows : Array Entry) (stop : Nat) : Eliminators.Signature where
  env := primitive
  globals := fun
    | 0 | 1 => some .universe
    | 2 => some widenTy
    | i+3 => if i < stop then rows[i]?.map Entry.ty else none
  locals := []
  fuel := 1

theorem Source.array_eq (s : Source) (stop : Nat) :
    arrayPrefix s.decls.toArray stop = s.prefixAt stop := by
  simp only [arrayPrefix,prefixAt,List.getElem?_toArray]

#print axioms Source.prior
#print axioms Source.array_eq
end No.LFRelative

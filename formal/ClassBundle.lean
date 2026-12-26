import ClassLower
import ClassDispatch
namespace No.EventText.Classes.Grouped
set_option autoImplicit false
open Explicit (Raw)

structure Block where
  name : String
  block : DataBlock
  unpack : Nat
  methods : List (Nat × Raw)

structure Action where
  slot : Nat
  body : Raw
  keys : List Nat

structure Evidence where
  family : Nat
  carrier : Nat
  slot : Nat
  body : Raw

structure Bundle where
  header : Header
  first : Nat
  classes : List Block
  helpers : List Action
  instances : List Evidence

def Block.key (b : Block) := b.block.family.id

def Bundle.methods (b : Bundle) : List Action :=
  b.classes.flatMap fun d => d.methods.map fun e => ⟨e.1,e.2,[d.key]⟩

def Bundle.functions (b : Bundle) := b.methods ++ b.helpers

def Bundle.entries (b : Bundle) : List (Nat × Raw) :=
  b.methods.map (fun e => (e.slot,e.body)) ++ b.instances.map (fun e => (e.slot,e.body)) ++
    b.helpers.map (fun e => (e.slot,e.body))

def Action.contract (a : Action) : ClassDispatch.Contract :=
  ⟨1,a.keys.map (·,0)⟩

def Bundle.calls (b : Bundle) : ClassDispatch.Catalog.Calls :=
  b.functions.map fun f => (f.slot,f.contract)

def Bundle.providers (b : Bundle) : ClassDispatch.Catalog.Providers :=
  b.instances.map fun d => ((d.family,d.carrier),d.slot)

#print axioms Bundle.entries
#print axioms Bundle.calls
#print axioms Bundle.providers
end No.EventText.Classes.Grouped

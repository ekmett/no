import ClassEvaluation

/- Keep the actual object slots of every class. Ordinary eliminators
   and bodies share an index. A private case uses the owning class's
   position in the dense suffix, just as in the graph reader. -/
namespace No.ClassEvaluation.Grouped
set_option autoImplicit false
open EventText (objectKey Form DataBlock)
open EventText.Classes (unpackFor)
open EventText.Classes.Grouped (Bundle Block hiddenKey)
open Explicit (Raw)
open Eliminators (Prefix Rule)

def keys (b : Bundle) : Foundation.Keys :=
  let n := b.header.objects.length + b.classes.length
  ⟨objectKey n,objectKey (n+1),objectKey (n+2),objectKey (n+3)⟩

def unpack (b : Bundle) (d : Block) (index : Nat) : Option Raw := do
  let [(_, .all true (.arr false .one fields _))] := d.block.ctors | failure
  return unpackFor (hiddenKey b index) fields

inductive Role where
  | body (value : Option Raw)
  | simple (d : DataBlock)

def rows (b : Bundle) : List (Nat × Role) :=
  b.header.data.map (fun d => (d.caseSlot,.simple d)) ++
    b.classes.zipIdx.map (fun p => (p.1.unpack,.body (unpack b p.1 p.2))) ++
    b.entries.map (fun e => (e.1,.body (some e.2)))

def environment (b : Bundle) : Prefix :=
  let table := ClassDispatch.Catalog.slotIndex (rows b)
  let blocks := b.classes.toArray
  let n := b.header.objects.length
  let ordinary (i : Nat) := if i % 3 = 2 ∧ i/3 < n then table[i/3]? else none
  let generated (i : Nat) := if i % 3 = 2 ∧ n ≤ i/3 then blocks[i/3-n]? else none
  let rank (i : Nat) :=
    match generated i with
    | some d => objectKey d.unpack - 1
    | none => i
  let body (i : Nat) := do
    let .body value ← ordinary i | failure
    value
  let elim (i : Nat) :=
    match generated i with
    | some d => some (d.block.family,Rule.dependent)
    | none => do
      let .simple d ← ordinary i | failure
      return (d.family,Rule.simple)
  ⟨rank,body,elim,none⟩

#print axioms environment
#print axioms keys
end No.ClassEvaluation.Grouped

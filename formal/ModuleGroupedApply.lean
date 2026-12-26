import ClassBundle
import ModuleClassHeads

/- Specialize one grouped action at a carrier and supply its dictionaries
   in contract order. The planner checks the residual type and usage. -/
namespace No.ModuleGroupedApply
set_option autoImplicit false
open EventText.Classes.Grouped (Action)
open ClassDispatch (Catalog)
open Index (Ty Proof)

structure Applied (c : Catalog) (n k : Nat) (f : Action) where
  ty : Ty
  term : Proof
  ds : List Nat
  trace : ClassDispatch.trace term = some (n+f.slot,[k],ds)
  slots : ClassDispatch.expected c n [k] f.contract.demands = some ds
  contract : c.functions f.slot = some f.contract
  active : ModuleClassHeads.active term = true

structure Spine (m k : Nat) (ds : List Nat) where
  ty : Ty
  term : Proof
  trace : ClassDispatch.trace term = some (m,[k],ds)
  active : ModuleClassHeads.active term = true

-- Track the consumed prefix only in the proof.
private def supply {m k : Nat} {ds : List Nat}
    (rest : List Nat) (ty : Ty) (term : Proof)
    (spine : ∃ done, done ++ rest = ds ∧ ClassDispatch.Applied m [k] done term)
    (active : ModuleClassHeads.active term = true) : Option (Spine m k ds) :=
  match rest with
  | [] => some ⟨ty,term,ClassDispatch.trace_iff.mpr (by
      obtain ⟨done,order,h⟩ := spine
      simpa [← order] using h),active⟩
  | d :: tail => do
    let .arr .many dom ret := ty | failure
    supply tail ret (.app .many dom term (.localVar d)) (by
      obtain ⟨done,order,h⟩ := spine
      exact ⟨done ++ [d],by simpa using order,.evidence h⟩)
      (by simp [ModuleClassHeads.active,active])

-- Both the function slot and the dictionary slots already include the local offset.
def instantiate (m k : Nat) (ds : List Nat) (body : Ty) : Option (Spine m k ds) :=
  let a := Ty.base (.atom k)
  supply ds (Index.normal (Index.instTy body a))
    (.atTy body a (.localVar m)) ⟨[],rfl,.carrier .head⟩ rfl

def specialize (c : Catalog) (n k : Nat) (f : Action) (decl : Ty) :
    Option (Applied c n k f) := do
  let .allTy body := decl | failure
  if contract : c.functions f.slot = some f.contract then
    let ⟨ds,slots⟩ ← (ClassDispatch.expected c n [k] f.contract.demands).attach
    let x ← instantiate (n+f.slot) k ds body
    return ⟨x.ty,x.term,ds,x.trace,slots,contract,x.active⟩
  else failure

#print axioms specialize
end No.ModuleGroupedApply

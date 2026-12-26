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

-- The consumed prefix is proof-only. Keep the original shifted slots
-- for the result, without retracing the term or rebuilding the list.
private def supply {c : Catalog} {n k : Nat} {f : Action} {ds : List Nat}
    (contract : c.functions f.slot = some f.contract)
    (slots : ClassDispatch.expected c n [k] f.contract.demands = some ds)
    (rest : List Nat) (ty : Ty) (term : Proof)
    (spine : ∃ done, done ++ rest = ds ∧ ClassDispatch.Applied (n+f.slot) [k] done term)
    (active : ModuleClassHeads.active term = true) : Option (Applied c n k f) :=
  match rest with
  | [] => some ⟨ty,term,ds,ClassDispatch.trace_iff.mpr (by
      obtain ⟨done,order,h⟩ := spine
      simpa [← order] using h),slots,contract,active⟩
  | d :: tail => do
    let .arr .many dom ret := ty | failure
    supply contract slots tail ret (.app .many dom term (.localVar d)) (by
      obtain ⟨done,order,h⟩ := spine
      exact ⟨done ++ [d],by simpa using order,.evidence h⟩)
      (by simp [ModuleClassHeads.active,active])

def specialize (c : Catalog) (n k : Nat) (f : Action) (decl : Ty) :
    Option (Applied c n k f) := do
  let .allTy body := decl | failure
  if contract : c.functions f.slot = some f.contract then
    let ⟨ds,slots⟩ ← (ClassDispatch.expected c n [k] f.contract.demands).attach
    let a := Ty.base (.atom k)
    supply contract slots ds (Index.normal (Index.instTy body a))
      (.atTy body a (.localVar (n+f.slot))) ⟨[],rfl,.carrier .head⟩ rfl
  else failure

#print axioms specialize
end No.ModuleGroupedApply

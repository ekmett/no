import ModuleGroupedApply

namespace No.ClassSpecialization
set_option autoImplicit false
open Index (Proof Ty)
open ClassDispatch (Catalog)

structure Result (c : Catalog) (n j k : Nat) where
  ty : Ty
  term : Proof
  call : ClassDispatch.Call c n term
  trace : ∃ ds, ClassDispatch.trace term = some (n+j,[k],ds)

-- Whether written or inferred, the carrier fills the sole parameter.
-- Looking up each demand in [k] rejects every other parameter index.
def specialize (c : Catalog) (n j k : Nat) (decl : Ty) : Option (Result c n j k) := do
  let .allTy body := decl | failure
  let ⟨d,found⟩ ← (c.functions j).attach
  if unary : d.arity = 1 then
    let ⟨ds,slots⟩ ← (ClassDispatch.expected c n [k] d.demands).attach
    let x ← ModuleGroupedApply.instantiate (n+j) k ds body
    return ⟨x.ty,x.term,⟨j,[k],ds,d,x.trace,found,unary.symm,slots⟩,⟨ds,x.trace⟩⟩
  else failure

#print axioms specialize
end No.ClassSpecialization

import Quantitative

/- Certificates for the polymorphic fragment of examples/Modal.no.
   Abstract over the box type u and its constructor box : n → u.
   The indexed datatype and the reductions for its cases are outside Core. -/
namespace No.Modal
open No.Core No.Core.Ty No.Quantitative
open No.Kernel (Grade)

def whyBy (n : Ty) := allTy (arr (raiseTy n) (atom 0) .many)
def parBy (a na b nb : Ty) := both (arr nb a) (arr na b)
def exclusion (a na : Ty) := allTy (arr (raiseTy a) (arr (raiseTy na) (atom 0)))

-- For all a, na, (∀ r, a ⊸ na ⊸ r) ⊸ a ⊸ (∀ r, na → r).
def returnType :=
  allTy (allTy (arr (exclusion (atom 1) (atom 0)) (arr (atom 1) (whyBy (atom 0)))))
def returnTerm : Evidence :=
  .introTy (.introTy (.lam (.lam (.introTy (.lam
    (.app .one (atom 1)
      (.app .one (atom 2)
        (.elimTy (arr (atom 3) (arr (atom 2) (atom 0))) (atom 0) (.var 2))
        (.var 1))
      (.var 0)))))))

theorem return_checked : closed returnType returnTerm = true := by decide

-- At a fresh result type r, the context is [n, q, box], with
-- type indices r = 0, u = 1, n = 2. Only q is linear.
def boxed : Evidence := .app .many (atom 2) (.var 2) (.var 0)
def applyWhy (n : Ty) (q x : Evidence) : Evidence :=
  .app .many n (.elimTy (arr (raiseTy n) (atom 0) .many) (atom 0) q) x

def joinType := allTy (allTy (arr (arr (atom 1) (atom 0) .many)
    (arr (whyBy (atom 0)) (whyBy (atom 1))) .many))
def wrap (body : Evidence) : Evidence :=
  .introTy (.introTy (.lam (.lam (.introTy (.lam body)))))
def joinTerm := wrap (applyWhy (atom 1) (.var 1) boxed)
theorem join_checked : closed joinType joinTerm = true := by decide

def contractType (q : Grade) :=
  let branch := arr (atom 0) (whyBy (atom 1))
  allTy (allTy (arr (arr (atom 1) (atom 0) .many)
    (arr (both branch branch) (allTy (arr (atom 2) (atom 0) q))) .many))
def contractBody : Evidence :=
  let branch := arr (atom 1) (whyBy (atom 2))
  applyWhy (atom 2) (.app .one (atom 1) (.snd branch (.var 1)) boxed) (.var 0)
def contractTerm := wrap contractBody

open No.Usage
theorem contract_once {counts}
    (p : Path (flow [.many,.one,.many] (atom 0) contractBody) counts) : counts 0 = 1 := by
  have ok : run (flow [.many,.one,.many] (atom 0) contractBody) [true] =
      some [false] := by decide
  simpa [units] using balance ok p 0

theorem contract_checked : closed (contractType .many) contractTerm = true := by decide
-- Vary only the grade of the final input n. Both terms still type-check
-- without grades. Only the unrestricted version satisfies the budget.
theorem contract_linear : check [] (contractType .one) contractTerm = true ∧
    closed (contractType .one) contractTerm = false := by decide

def swapType :=
  let a := atom 3
  let na := atom 2
  let b := atom 1
  let nb := atom 0
  allTy (allTy (allTy (allTy (arr (parBy a na b nb) (parBy b nb a na)))))
def swapTerm : Evidence :=
  .introTy (.introTy (.introTy (.introTy (.lam
    (.pair (.snd (arr (atom 0) (atom 3)) (.var 0))
           (.fst (arr (atom 2) (atom 1)) (.var 0)))))))
theorem swap_checked : closed swapType swapTerm = true := by decide

#print axioms return_checked
#print axioms join_checked
#print axioms contract_checked
#print axioms contract_linear
#print axioms contract_once
#print axioms swap_checked
end No.Modal

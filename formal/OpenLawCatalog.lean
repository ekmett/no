import OpenLawObservation

/- One catalog supplies one open result component in the original
   telescope. Its order is the ordinal order encoded on the tape. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)

structure Catalog {q : Request} (s : Service q) (a : Raw) where
  terms : List Raw
  nonempty : terms ≠ []
  distinct : terms.Nodup
  typed : ∀ t ∈ terms, s.Branch a t

#print axioms Catalog
end No.OpenLaw

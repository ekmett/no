import Quotient

/- The equality and refinement fragment of src/core/foundation.no.
   A declaration has two independent inspections, each retaining the
   product tags erased by Raw. Keys are assigned by the source reader. -/
namespace No.Foundation
open Explicit (Raw)
open Eliminators (apps)

inductive Op where
  | eq | refl | refine | pack
  deriving DecidableEq, Repr, BEq, Hashable

def Op.name : Op → String
  | .eq => "eq"
  | .refl => "refl"
  | .refine => "refine"
  | .pack => "pack"

def parse : String → Option Op
  | "eq" => some .eq
  | "refl" => some .refl
  | "refine" => some .refine
  | "pack" => some .pack
  | _ => none

def supported : List Op := [.eq,.refl,.refine,.pack]

-- The other library names are reserved in this scope but have no graph meaning.
def reserved := supported.map Op.name ++
  ["sym","trans","cong","value","quot","classOf","sound","lift"]

structure Keys where
  eq : Nat
  refl : Nat
  refine : Nat
  pack : Nat
  deriving DecidableEq, Repr

def Keys.key (k : Keys) : Op → Nat
  | .eq => k.eq
  | .refl => k.refl
  | .refine => k.refine
  | .pack => k.pack

def equal (k : Keys) (a x y : Raw) := apps (.atom k.eq) [a,x,y]
def refined (k : Keys) (a p : Raw) := apps (.atom k.refine) [a,p]

def reflTy (k : Keys) : Raw :=
  .pi .zero .universe (.pi .zero (.var 0) (equal k (.var 1) (.var 0) (.var 0)))
def reflBody : Raw := .lam (.lam (.lam (.lam (.var 0))))
def refineTy : Raw := .pi .zero .universe (.pi .zero (.pi .many (.var 0) .universe) .universe)
def refineBody : Raw :=
  .lam (.lam (.pi .zero .universe (.pi .one
    (.pi .one (.var 2) (.pi .zero (.app (.var 2) (.var 0)) (.var 2))) (.var 1))))
def packTy (k : Keys) : Raw :=
  .pi .zero .universe (.pi .zero (.pi .many (.var 0) .universe)
    (.pi .one (.var 1) (.pi .zero (.app (.var 1) (.var 0))
      (refined k (.var 3) (.var 2)))))
def packBody : Raw := .lam (.lam (.lam (.lam (.lam (.lam (.app (.app (.var 0) (.var 3)) (.var 2)))))))

abbrev Inspected := Raw × List String

def decl (k : Keys) : Op → Inspected × Inspected
  | .eq =>
    let s := Quotient.expected ⟨k.eq,0,0,0⟩
    ((s.equality,["pi","pi","pi"]),(s.transport,["pi","arrow","arrow"]))
  | .refl => ((reflTy k,["pi","pi"]),(reflBody,[]))
  | .refine => ((refineTy,["pi","pi","arrow"]),(refineBody,["pi","arrow","pi","pi"]))
  | .pack => ((packTy k,["pi","pi","arrow","pi","pi"]),(packBody,[]))

-- The carrier, probe and expected answer are closed atoms. The
-- payload is the only live argument. Its own product tags are empty
-- in this fragment of the class language.
def action (a : Raw) : Raw := .pi .one a a

def predicate (k : Keys) (a x y : Raw) : Raw :=
  .lam (equal k a (.app (.var 0) x) y)

def goal (k : Keys) (carrier x y : Raw) : Inspected :=
  (refined k (action carrier) (predicate k carrier x y),["arrow"])

def witness (k : Keys) (carrier y : Raw) : Raw := apps (.atom k.refl) [carrier,y]

def packaged (k : Keys) (carrier x y f : Raw) : Inspected :=
  (apps (.atom k.pack) [action carrier,predicate k carrier x y,f,witness k carrier y],["arrow"])


theorem parse_name (op : Op) : parse op.name = some op := by cases op <;> rfl

theorem authorized (op : Op) : op.name ∈ reserved := by
  apply List.mem_append_left
  exact List.mem_map_of_mem (by cases op <;> simp [supported])

#print axioms parse_name
#print axioms authorized
end No.Foundation

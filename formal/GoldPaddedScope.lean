import GoldPaddedCursor
import GoldLocal
import GoldSelection

/- Fix the private draws independently of the public table. Only the
   response for the actually selected field is used. -/
namespace No.GoldPaddedScope
open NativeWorld (Tape hashes)
open NativeProjection (Selection)
open GoldPaddedTape (Prior)
open SingleRelease (Source)
open ProtectedPrefix (pin word binding outside)
open LinkedComplete (Field)

variable {P : Record.Plan} (src : Source P) (words : List Nat) (prior : Prior)
  (f : (s : Selection) → List (Field s)) (sel : Selection) (x : Tape)

def ctx := GoldPaddedWriter.context (hashes x) src prior

def first := GoldPaddedWriter.start (ctx src prior x) P words prior

def key := pin (ctx src prior x) P (word (first src words prior x).root)

def late := GoldPaddedWriter.native (ctx src prior x) P prior words sel (f sel)

def table :=
  let n := late src words prior f sel x
  binding (ctx src prior x) P (key src words prior x) (word n.trace) (word n.aux)

def selected := NativeProjection.select (hashes x) (key src words prior x) = some sel

def point :=
  let n := late src words prior f sel x
  outside (ctx src prior x) P sel (first src words prior x).root n.trace n.aux

def Miss := NativeProjection.select (hashes x) (key src words prior x) = none

def Outside :=
  ∃ a, selected src words prior a x ∧ point src words prior f a x = none

-- The remaining random bytes start just after the native scan. Its
-- stopping position can depend on the selected field.
noncomputable def ideal (tail : Selection → List Goldilocks.F) (x : Tape) :=
  (NativeProjection.select (hashes x) (key src words prior x)).bind fun a =>
    GoldPaddedWriter.ideal (hashes x) src words prior f (tail a)

theorem ideal_eq (tail : Selection → List Goldilocks.F) (ok : selected src words prior sel x) :
    ideal src words prior f tail x =
      GoldPaddedWriter.ideal (hashes x) src words prior f (tail sel) := by
  rw [ideal,show NativeProjection.select _ _ = some sel from ok,Option.bind_some]

#print axioms ideal_eq
end No.GoldPaddedScope

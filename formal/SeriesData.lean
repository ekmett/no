import GoldWriterBatch

namespace No.Series
set_option autoImplicit false
open Encoding (Bytes)
open SingleRelease (Source Space Allocated Original)
open NativeWorld (Tape)

/-- A public statement and its allocated sampler and oracle parameters. -/
structure Station where
  P : Record.Plan
  src : Source P
  space : Space P
  supply : GoldWriterSpace.Supply P

structure Row extends Station where
  assigned : OrdinaryPrivacy.RecordInput P
  words : List Nat
  valid : Record.check P words = true
  original : Original assigned words

def Row.Ready (support : NativeRaw.Support) (h : Nat) (x : Row) :=
  x.space.support = support ∧ x.space.blocks = h ∧
  Allocated x.src x.space [] 0 ∧
  x.space.tapes = GoldWriterSpace.population x.src.limits x.supply

abbrev Position := Row × Bytes
abbrev Slot := Record.Plan × BatchRows.Slot
def layer (v : Slot) : Record.Plan × BatchSuite.Overlay := (v.1,v.2.layer)
def file (v : Slot) := v.2.file

noncomputable def raw (p : Position) (x : Tape) : List Slot :=
  (BatchRows.real p.1.src p.1.space x (p.2,p.1.assigned)).map (p.1.P,·)

noncomputable def ideal (p : Station × Bytes) (x : Tape) : List Slot :=
  (BatchRows.ideal p.1.src p.1.space x p.2).map (p.1.P,·)

def observe {A B : Type} (pre : NativeCalls.Program B) (post : BatchRows.After B A)
    (h : NativeFri.Suite) (fs : List (Option Bytes)) : BatchRows.View B A :=
  let first := pre.run h
  (first,fs,(post first fs).run h)

#print axioms observe
#print axioms Row.Ready
#print axioms raw
#print axioms ideal
end No.Series

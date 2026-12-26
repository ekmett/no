import LFProducerNames
import LFRelativeReadback

/- Recover a caller from the original plan's checked assignment. No
   choice is made here. A different producer cannot replace a failed
   decoding of a supplied record. -/
namespace No.LFProducer
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Preflight)
open Applications (Target Program)
variable {source path : String} {old : Target source path} {p : Preflight source path}

namespace Recovery

-- Inspect just the object fragment. In particular, do not erase type
-- abstractions, instantiations or conversions to obtain a printable term.
inductive Primitive where
  | num (n : Nat)
  | add
  | mul
  -- Original Header.atoms position in the event graph.
  | typeSlot (index : Nat)

def Primitive.raw : Primitive → Raw
  | .num n => .num n
  | .add => .add
  | .mul => .mul
  | .typeSlot i => .atom (3*i)

inductive Node (α : Type) where
  | ref (i : Nat)
  | lam (body : α)
  | app (fn arg : α)
  | pair (left right : α)
  | proj (left : Bool) (body : α)
  | primitive (p : Primitive)
  | unsupported

def core : Core.Evidence → Node Core.Evidence
  | .var i => .ref i
  | .lam body => .lam body
  | .app _ _ f x => .app f x
  | _ => .unsupported

-- The ordinary Core graph can also express additive pairs and
-- projections. Keep the relative producer's narrower view unchanged.
def additive : Core.Evidence → Node Core.Evidence
  | .pair x y => .pair x y
  | .fst _ p => .proj true p
  | .snd _ p => .proj false p
  | e => core e

def mixed : Index.Proof → Node Index.Proof
  | .localVar i => .ref i
  | .lam _ body => .lam body
  | .app _ _ f x => .app f x
  | _ => .unsupported

-- The next object slot starts just beyond the local binders. Charge
-- both sides of an application or pair against the same occurrence budget.
def walk {α : Type} (view : α → Node α) : Nat → Nat → Nat → α → Option (Raw × Nat)
  | 0,_,_,_ | _,0,_,_ => none
  | h+1,fuel+1,d,e =>
    match view e with
    | .ref i => some (if i < d then .var i else .atom (EventText.objectKey (i-d)),fuel)
    | .lam body => (walk view h fuel (d+1) body).map fun b => (.lam b.1,b.2)
    | .app f x => do
      let (a,left) ← walk view h fuel d f
      let (b,rest) ← walk view h left d x
      return (.app a b,rest)
    | .pair x y => do
      let (a,left) ← walk view h fuel d x
      let (b,rest) ← walk view h left d y
      return (.pair a b,rest)
    | .proj side x => (walk view h fuel d x).map fun b => (.proj side b.1,b.2)
    | .primitive p => some (p.raw,fuel)
    | .unsupported => none

def decode {h : EventText.Header} (v : Values) : Program source h → Option Raw
  | .core _ _ c => (walk core 256 32768 0 (c.evidence v)).map Prod.fst
  | .mixed c => (walk mixed 256 32768 0 (c.evidence v)).map Prod.fst

end Recovery

-- A graph opening already carries its checked assignment.
def recoverReady (n : Names old p) (v : Values) : Option Raw := do
  let raw ← Recovery.decode v old.program
  let e ← n.backward raw
  let (u,_) ← LFRelative.check p.s.decls.toArray p.s.goal e p.left
  guard (Usage.run u [] = some [])
  return e

def recoverWith (n : Names old p) (ws : List Nat) : Option Raw := do
  let cells ← Record.checkedValues old.program.tape ws
  recoverReady n (fun i => cells[i]?.getD 0)

theorem recoverWith_eq (n : Names old p) {ws xs : List Nat}
    (ready : Record.prepare old.program.tape ws = some xs)
    (checked : Record.check old.program.tape ws = true) :
    recoverWith n ws = recoverReady n (Record.values xs) := by
  have ok := Record.checkedValues_iff.mpr ⟨xs,ready,checked,rfl⟩
  simp only [recoverWith,ok]
  rfl

def recover (old : Target source path) (p : Preflight source path)
    (ws : List Nat) : Option Raw :=
  (names old p).bind fun n => recoverWith n ws

theorem recover_eq {n : Names old p} (ok : names old p = some n) (ws : List Nat) :
    recover old p ws = recoverWith n ws := by
  rw [recover,ok]
  rfl

def display (old : Target source path) (p : Preflight source path)
    (ws : List Nat) : Option String :=
  (recover old p ws).bind (LFRelative.Readback.render p.s)

#print axioms recover_eq
#print axioms display

end No.LFProducer

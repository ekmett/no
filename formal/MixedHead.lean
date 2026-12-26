import MixedClosed
import MixedTransitions

/- Certify the actual specialized LF head once per label. The erased
   type argument and the entire ordered dictionary telescope remain
   in the spine that receives the first linear operand. -/
namespace No.MixedHead
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Spine instantiate)
open EventText (Form)
open MixedSource (Request)
open ModuleClassDeclarations.Grouped (Certificate)
open MixedTransitions (Table Label)

def state (k : Nat) := (Form.atom k).dataRaw

def Checked (σ : Signature) (x y : Nat) (head : Raw) : Prop :=
  ∃ a b args u, σ.infer head = some ⟨.pi .one a b,args,u⟩ ∧
    instantiate args 0 a = state x ∧ instantiate args 1 b = state y

def check (σ : Signature) (x y : Nat) (head : Raw) : Option (PLift (Checked σ x y head)) := do
  let ⟨spine,found⟩ ← (σ.infer head).attach
  match spine with
  | ⟨.pi .one a b,args,u⟩ =>
    if ok : instantiate args 0 a = state x ∧ instantiate args 1 b = state y then
      return ⟨a,b,args,u,found,ok⟩
    failure
  | _ => failure

variable {src : EventText.ModuleSource.Source} {q : Request src} {c : Certificate q.assembly}

abbrev context (q : Request src) :=
  MixedClosed.signature q.assembly.bundle (ClassEvaluation.Grouped.environment q.assembly.bundle)

def Prepared (table : Table q c) :=
  ∀ j ∈ table.ids, let l := table.get j; Checked (context q) l.dom l.cod l.raw

def prepareUsing (table : Table q c) (σ : Signature) (same : σ = context q) :
    Option (PLift (Prepared table)) := do
  let hits ← EventText.Classes.each table.ids fun j =>
    let l := table.get j
    check σ l.dom l.cod l.raw
  return ⟨fun j mem => by
    obtain ⟨p⟩ := hits.down j mem
    cases same
    exact p.down⟩

-- The source bound already charged the complete action/carrier
-- telescope inventory. Check one raw spine per label, never per lane.
def prepare (q : Request src) (c : Certificate q.assembly) :
    Option {inv : MixedTransitions.Inventory q c //
      MixedTransitions.prepare q c = some inv ∧ Prepared inv.table} := do
  let env := MixedTransitions.Env q
  let ⟨inv,built⟩ ← (MixedTransitions.prepareUsing q c env rfl).attach
  let heads ← prepareUsing inv.table (MixedClosed.signature q.assembly.bundle env) rfl
  return ⟨inv,built,heads.down⟩

#print axioms check
#print axioms prepare
end No.MixedHead

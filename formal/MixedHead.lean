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

-- Even a compact route must check every originally admitted label.
-- Only the transition rows and the path search use the reduced set.
private def validate (env : Eliminators.Prefix) (same : env = MixedTransitions.Env q)
    (result : Option (MixedTransitions.Inventory q c)) :
    Option {inv // result = some inv ∧ Prepared inv.table} := do
  let ⟨inv,built⟩ ← result.attach
  let heads ← prepareUsing inv.original (MixedClosed.signature q.assembly.bundle env) (by rw [same])
  return ⟨inv,built,fun j h => by
    rw [inv.kept.get]
    exact heads.down j (inv.kept.ids.subset h)⟩

def prepare (q : Request src) (c : Certificate q.assembly) :
    Option {inv : MixedTransitions.Inventory q c //
      MixedTransitions.prepare q c = some inv ∧ Prepared inv.table} :=
  let env := MixedTransitions.Env q
  validate env rfl (MixedTransitions.prepareUsing q c env rfl)

def full (q : Request src) (c : Certificate q.assembly) :
    Option {inv : MixedTransitions.Inventory q c //
      MixedTransitions.full q c = some inv ∧ Prepared inv.table} :=
  let env := MixedTransitions.Env q
  validate env rfl (MixedTransitions.build false q c env rfl)

theorem agree {inv} (h : MixedTransitions.full q c = some inv) :
    (prepare q c).map Subtype.val = (full q c).map Subtype.val :=
  congrArg (fun result => (validate (q:=q) (c:=c) (MixedTransitions.Env q) rfl result).map Subtype.val)
    ((MixedTransitions.full_preserved h).trans h.symm)

theorem full_preserved {v} (h : full q c = some v) :
    ∃ w, prepare q c = some w ∧ w.val = v.val := by
  apply Option.map_eq_some_iff.mp
  rw [agree v.property.1,h]
  rfl

theorem original_prepared {v} (hit : prepare q c = some v) : Prepared v.val.original := by
  simp only [prepare,validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨⟨_,_⟩,_,p,_,rfl⟩ := hit
  exact p.down

def framed (q : Request src) (c : Certificate q.assembly) (reserve : Nat) :
    Option {inv : MixedTransitions.Inventory q c //
      MixedTransitions.framed q c reserve = some inv ∧ Prepared inv.table} :=
  let env := MixedTransitions.Env q
  validate env rfl (MixedTransitions.build true q c env rfl reserve)

theorem agreement {reserve} (same : MixedTransitions.framed q c reserve = MixedTransitions.full q c) :
    (framed q c reserve).map Subtype.val = (full q c).map Subtype.val :=
  congrArg (fun result => (validate (q:=q) (c:=c) (MixedTransitions.Env q) rfl result).map Subtype.val) same

theorem framed_heads {reserve v} (hit : framed q c reserve = some v) :
    Prepared v.val.original := by
  simp only [framed,validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨⟨_,_⟩,_,p,_,rfl⟩ := hit
  exact p.down

theorem preserved {reserve v} (hit : prepare q c = some v)
    (fits : v.val.minimumSlots + reserve ≤ 4096) :
    ∃ w, framed q c reserve = some w ∧ w.val = v.val := by
  apply Option.map_eq_some_iff.mp
  have same := (MixedTransitions.framed_preserved v.property.1 fits).trans v.property.1.symm
  have eq : (framed q c reserve).map Subtype.val = (prepare q c).map Subtype.val :=
    congrArg (fun result => (validate (q:=q) (c:=c) (MixedTransitions.Env q) rfl result).map Subtype.val) same
  rw [eq,hit]; rfl

-- A caller can supply the computed placement and the same reduction
-- environment without rebuilding either. Preserve the original table.
def checked {q : Request src} {c : Certificate q.assembly}
    (env : Eliminators.Prefix) (same : env = MixedTransitions.Env q)
    (result : Option (MixedTransitions.Inventory q c)) :
    Option {inv // result = some inv ∧ Prepared inv.table ∧ Prepared inv.original} := do
  let ⟨v,hit⟩ ← (validate env same result).attach
  return ⟨v.val,v.property.1,v.property.2,by
    simp only [validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨⟨_,_⟩,_,p,_,rfl⟩ := hit
    exact p.down⟩

#print axioms checked

#print axioms framed_heads
#print axioms preserved

#print axioms check
#print axioms prepare
#print axioms agree
#print axioms full_preserved
#print axioms original_prepared
end No.MixedHead

import LFRelativeConversion

/- A declaration, binding or assertion may require a dependent family index to meet a
   different number of installed definitions on the two sides. Keep
   strict formation first, then reconstruct the application itself. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature telescope)

namespace Object

-- Use the declared telescope for every operand, including a lambda.
-- A local variable is valid only beneath its actual binder.
def supported : Raw → Bool
  | .atom _ | .var _ | .nat | .lt | .ne | .add | .mul => true
  | .num n => decide (n < 2^256)
  | .app f x => supported f && supported x
  | .lam b => supported b
  | _ => false

def head : Raw → Option (Nat × Nat)
  | .atom (i+3) => some (i,0)
  | .app f _ => do
    let (i,n) ← head f
    return (i,n+1)
  | _ => none

end Object

inductive FormedObject (σ : Signature) (t : Raw) : Prop where
  | strict (ok : σ.formed t = some .object)
  | application {i n ty u}
      (miss : σ.formed t = none) (empty : σ.locals = [])
      (form : Object.supported t) (atHead : Object.head t = some (i,n+1))
      (decl : σ.globals (i+3) = some ty)
      (saturated : (telescope ty).1.length = n+1)
      (family : (telescope ty).2 = .universe)
      (typed : Derives σ t .universe u)

-- Conversion only extends the atomic object rule. A kind still
-- requires the original formation judgment in this very signature.
def Classified (σ : Signature) (t : Raw) : Kernel.Class → Prop
  | .object => FormedObject σ t
  | .kind => σ.formed t = some .kind

theorem Classified.strict {σ : Signature} {t : Raw} {k : Kernel.Class}
    (typed : σ.formed t = some k) : Classified σ t k := by
  cases k
  · exact FormedObject.strict typed
  · exact typed

-- A successful strict classification can never change its sort,
-- even when only the extended judgment is retained.
theorem Classified.existing {σ : Signature} {t : Raw} {k c : Kernel.Class}
    (known : σ.formed t = some k) : Classified σ t c ↔ c = k := by
  constructor
  · intro valid
    cases c with
    | kind => exact Option.some.inj ((show σ.formed t = some .kind from valid).symm.trans known)
    | «object» =>
      change FormedObject σ t at valid
      cases valid with
      | strict ok => exact Option.some.inj (ok.symm.trans known)
      | application miss => rw [known] at miss; contradiction
  · rintro rfl
    exact Classified.strict known

#print axioms Classified.existing

namespace Object

-- Prepay the two shape scans and the declaration telescope. Checking
-- the actual operands has its own charge and uses the same signature.
def retry (σ : Signature) (once : σ.fuel = 1) (empty : σ.locals = [])
    (t : Raw) (miss : σ.formed t = none) (fuel : Nat) :
    Option {n : Nat // n < fuel ∧ FormedObject σ t} := do
  let scan ← Meter.reserve t fuel
  let visible ← Meter.reserve t scan.val
  if form : supported t then
    let ⟨(i,n+1),h⟩ ← (head t).attach | failure
    let ty ← (σ.globals (i+3)).attach
    let room ← Meter.reserve ty.val visible.val
    if fields : (telescope ty.val).1.length = n+1 ∧ (telescope ty.val).2 = .universe then
      let ⟨(u,left),less,typed⟩ ← Conversion.check σ once .universe t room.val
      return ⟨left,by
        have := room.property
        have := visible.property
        have := scan.property
        omega, .application miss empty form h ty.property fields.1 fields.2
          typed⟩
    failure
  failure

-- A completed mismatch leaves its exact remainder. Exhaustion,
-- including a failed syntax preflight, cannot enter the second pass.
def classify (σ : Signature) (once : σ.fuel = 1) (empty : σ.locals = [])
    (t : Raw) (fuel : Nat) : Option (Kernel.Class × Nat) := do
  let ⟨(out,left),_,checked⟩ ← Meter.tryDomain σ once t fuel
  match out with
  | some c => return (c,left)
  | none => return (.object,(← retry σ once empty t checked left).val)

variable {σ : Signature} {once : σ.fuel = 1} {empty : σ.locals = []}
    {t : Raw} {fuel left : Nat}

theorem exhausted (bad : Meter.tryDomain σ once t fuel = none) :
    classify σ once empty t fuel = none := by simp [classify,bad]

theorem classified {c : Kernel.Class} (hit : classify σ once empty t fuel = some (c,left)) :
    Classified σ t c ∧ left ≤ fuel := by
  obtain ⟨⟨⟨out,n⟩,le,typed⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  cases out with
  | some k => cases rest; exact ⟨Classified.strict typed,le⟩
  | none =>
    obtain ⟨⟨m,less,valid⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    exact ⟨valid,Nat.le_trans (Nat.le_of_lt less) le⟩

theorem ok (hit : classify σ once empty t fuel = some (.object,left)) :
    FormedObject σ t ∧ left ≤ fuel := classified hit

-- The strict attempt is the same bounded formation used for
-- declarations. Its successful classification and charge are exact.
theorem exact {c : Kernel.Class} (yes : formedAt σ t fuel = some (c,left)) :
    classify σ once empty t fuel = some (c,left) := by
  obtain ⟨⟨_,_,_⟩,got,eq⟩ := Option.map_eq_some_iff.mp
    (Meter.tryDomain_exact (once:=once) empty yes)
  cases eq
  simp [classify,got]


theorem remaining {after : Nat}
    (miss : (Meter.tryDomain σ once t fuel).map Subtype.val = some (none,after))
    (hit : classify σ once empty t fuel = some (.object,left)) :
    left < after := by
  obtain ⟨⟨⟨out,n⟩,le,typed⟩,again,rest⟩ := Option.bind_eq_some_iff.mp hit
  rw [again] at miss
  cases miss
  obtain ⟨⟨_,less,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact less

#print axioms exhausted
#print axioms remaining
#print axioms classified
#print axioms ok
#print axioms exact
end Object

-- A judgment checks its type at an erased position. Linear variables
-- in a lambda index need not be consumed live. The evidence for the
-- judgment is a different term and retains its own live usage check.
theorem FormedObject.application_ok {σ : Signature} {f x : Raw}
    (valid : FormedObject σ (.app f x)) :
    ∃ u, Derives σ (.app f x) .universe u ∧ Usage.run (.erased u) [] = some [] := by
  cases valid with
  | application _ _ _ _ _ _ _ typed => exact ⟨_,typed,rfl⟩
  | strict hit =>
    have shape : σ.formed (.app f x) =
        (σ.check .universe (.app f x)).map (fun _ => Kernel.Class.object) := by
      simp only [Signature.formed,Signature.shape]
      cases σ.check .universe (.app f x) <;> rfl
    obtain ⟨_,checked,_⟩ := Option.map_eq_some_iff.mp (shape.symm.trans hit)
    exact ⟨_,derive checked,rfl⟩

#print axioms FormedObject.application_ok

end No.LFRelative

import LimbLayout
import LimbSuffix
import LimbEmit

/- Lowering runs after comparison elimination. Admission counts the
   physical rows and columns before materializing their contents. -/
namespace No.LimbCompiler
set_option autoImplicit false
open Record (Plan)
open LimbDigits (count)
open LimbLayout (inputs)

def scratch (m : Nat) (w : Values) (gs : List Gate) := gs.flatMap (LimbEmit.aux m w)

@[inline] def layout (text : String) (r : Plan) : Plan :=
  rawLayout text (LimbSuffix.effective text r)

structure Target (text : String) (p : Plan) where
  plan : Plan
  rendered : String
  spelling : rendered = Compare.render plan
  bits : Nat
  chosen : bits = (LimbSuffix.effective text (Compare.compile p)).width
  admitted : LimbSuffix.admit text (Compare.compile p) = true
  built : plan = layout text (Compare.compile p)

def lower (text : String) (p : Plan) : Option (Target text p) := do
  guard (text.utf8ByteSize ≤ 262144 ∧ 0 < p.width ∧ p.width ≤ 512 ∧
    p.slots.length ≤ 4096 ∧ p.gates.length ≤ 16384)
  let r := Compare.compile p
  if ok : LimbSuffix.ready text r then
    let chosen := LimbSuffix.resolve text r
    let ⟨(plan,bytes),hit⟩ ← chosen.2.output.attach
    have h := (LimbSuffix.output_iff.mp hit).2
    return ⟨plan,bytes,h.2.1,chosen.1.width,rfl,
      Bool.and_eq_true_iff.mpr ⟨ok,Option.isSome_iff_exists.mpr ⟨_,hit⟩⟩,h.1⟩
  failure

variable {text : String} {p : Plan}

def Target.encode (t : Target text p) (ins : List Nat) : Option (List Nat) := do
  let full ← Compare.expand p ins
  let r := Compare.compile p
  let xs ← Record.fill r.slots full
  return inputs t.bits full ++ scratch (count t.bits) (Record.values xs) r.gates

theorem Target.identity (t : Target text p) (_parsed : TextRecord.decodePlan text = some p) :
    LimbSuffix.recover t.plan.slots = some text := by
  rw [t.built]
  exact LimbSuffix.recover_ok (LimbSuffix.admit_valid t.admitted).1 _

#print axioms Target.identity
end No.LimbCompiler

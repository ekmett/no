import LimbLayout
import LimbSuffix
import LimbEmit

/- Lowering runs after comparison elimination. Admission counts the
   physical rows and columns before materializing their contents. -/
namespace No.LimbCompiler
set_option autoImplicit false
open Record (Plan)
open LimbDigits (count)
open LimbLayout (front boundGates inputs)

def cost (m : Nat) (gs : List Gate) := (gs.map (LimbEmit.cost m)).sum

def blocks (m i : Nat) : List Gate → List Gate
  | [] => []
  | g :: gs => LimbEmit.emit m i g ++ blocks m (i + LimbEmit.cost m g) gs

def scratch (m : Nat) (w : Values) (gs : List Gate) := gs.flatMap (LimbEmit.aux m w)

def rawLayout (text : String) (r : Plan) : Plan :=
  let m := count r.width
  let bank := front r.width r.slots
  ⟨240,bank ++ List.replicate (cost m r.gates) none ++ LimbSuffix.slots text,
    boundGates r.width r.slots ++ blocks m bank.length r.gates⟩

@[inline] def layout (text : String) (r : Plan) : Plan :=
  rawLayout text (LimbSuffix.effective text r)

structure Target (text : String) (p : Plan) where
  plan : Plan
  bits : Nat
  chosen : bits = (LimbSuffix.effective text (Compare.compile p)).width
  admitted : LimbSuffix.admit text (Compare.compile p) = true
  built : plan = layout text (Compare.compile p)

def lower (text : String) (p : Plan) : Option (Target text p) := do
  guard (text.utf8ByteSize ≤ 262144 ∧ 0 < p.width ∧ p.width ≤ 512 ∧
    p.slots.length ≤ 4096 ∧ p.gates.length ≤ 16384)
  let r := Compare.compile p
  let chosen := LimbSuffix.resolve text r
  if ok : LimbSuffix.accepts text r chosen.2 then
    return ⟨rawLayout text chosen.1,chosen.1.width,rfl,ok,rfl⟩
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

import LFGroundRules
import LFGroundLevels
import LFGroundForest
import LFGroundCaller
import LFRelativeTape

/- A single active branch names the root and every application site.
   Each site consumes its own token when off, or activates its children.
   The public rows and source frame are fixed before any graph is read. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)

namespace Ground
set_option genInjectivity false in
structure Target (source path : String) extends Preflight source path where
  rs : List Rule
  g : Nat
  level : Heights
  ss : Table
  block : Select.Tape
  tape : Record.Plan
  text : String
  extracted : extract s = some (rs,g)
  ranked : levels (3 + s.decls.length) rs = some level
  planted : forest rs level g = some ss
  built : Select.build ss.length (layout ss) = some block
  slots : tape.slots = block.plan.slots ++ frame source path
  gates : tape.gates = block.plan.gates
  width : tape.width = 256
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape
end Ground

variable {source path : String}

def Preflight.construct (v : Preflight source path) : Option (Ground.Target source path) := do
  let ⟨(rs,g),extracted⟩ ← (Ground.extract v.s).attach
  let ⟨level,ranked⟩ ← (Ground.levels (3 + v.s.decls.length) rs).attach
  let ⟨ss,planted⟩ ← (Ground.forest rs level g).attach
  let ⟨b,built⟩ ← (Select.build ss.length (Ground.layout ss)).attach
  guard (b.plan.slots.length + (source.utf8ByteSize+30)/31 + 2 ≤ 4096)
  let out ← framed 5 source path b
  return ⟨v,rs,g,level,ss,b,out.tape,out.text,extracted,ranked,planted,built,
    out.slots,out.gates,out.width,out.rendered,out.decoded⟩

namespace Ground

def target (source path : String) : Option (Target source path) :=
  (preflight source path).bind Preflight.construct

namespace Target
variable (t : Target source path)

theorem bound : ∃ front, t.tape.slots = front ++ frame source path := ⟨_,t.slots⟩

def instantiate (p : Select.Pick) := decode t.ss p

def read (ws : List Nat) : Option Raw := do
  let cells ← Record.prepare t.block.plan ws
  t.instantiate (t.block.decode (Record.values cells))

end Target

structure Solution (t : Target source path) (e : Raw) : Prop where
  picked : ∃ p, Select.Valid t.ss.length (layout t.ss) p ∧ decode t.ss p = some e
  derived : Derives t.rs t.g (t.level t.g) e
  checked : ∃ u, t.s.signature.check t.s.goal e = some u ∧ Usage.run u [] = some []

#print axioms target
#print axioms Target.bound
#print axioms Target.read
end Ground
end No.LFRelative

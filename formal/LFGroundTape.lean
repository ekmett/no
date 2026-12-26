import LFGroundOpenRules
import LFGroundLevels
import LFGroundPlant
import LFGroundCharges
import LFGroundProduct
import LFGroundCaller
import LFRelativeTape

/- A single active branch names the root and every application site.
   Open calls additionally charge uses of linear inputs. The source,
   including its full telescope, fixes both tables before any graph. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)

namespace Ground

def problem (s : Source) : Option (Option Open.Spec × List Rule × Nat) := do
  match extract s with
  | some (rs,g) => return (none,rs,g)
  | none =>
    let p ← Open.extract s
    return (some p,Open.product p,Open.key .one p.goal)

def names (s : Source) : Option Open.Spec → Nat
  | none => 3 + s.decls.length
  | some p => 3*p.cut

def sites (rs : List Rule) (level : Heights) (g frameSize : Nat) : Option Open.Spec → Option Table
  | none => forest rs level g
  | some p => Open.plant p rs level frameSize

def resources (ss : Table) : Option Open.Spec → Nat
  | none => ss.length
  | some p => ss.length + p.locals.length

def demands (ss : Table) : Option Open.Spec → Select.Layout
  | none => layout ss
  | some p => Open.openLayout p.cut ss

set_option genInjectivity false in
structure Target (source path : String) extends Preflight source path where
  spec : Option Open.Spec
  rs : List Rule
  g : Nat
  level : Heights
  ss : Table
  block : Select.Tape
  tape : Record.Plan
  text : String
  extracted : problem s = some (spec,rs,g)
  ranked : levels (names s spec) rs = some level
  planted : sites rs level g ((source.utf8ByteSize+30)/31+2) spec = some ss
  built : Select.build (resources ss spec) (demands ss spec) = some block
  slots : tape.slots = block.plan.slots ++ frame source path
  gates : tape.gates = block.plan.gates
  width : tape.width = 256
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape
end Ground

variable {source path : String}

def Preflight.construct (v : Preflight source path) : Option (Ground.Target source path) := do
  let ⟨(spec,rs,g),extracted⟩ ← (Ground.problem v.s).attach
  let ⟨level,ranked⟩ ← (Ground.levels (Ground.names v.s spec) rs).attach
  let suffix := (source.utf8ByteSize+30)/31+2
  let ⟨ss,planted⟩ ← (Ground.sites rs level g suffix spec).attach
  let ⟨b,built⟩ ← (Select.build (Ground.resources ss spec) (Ground.demands ss spec)).attach
  guard (b.plan.slots.length + suffix ≤ 4096)
  let out ← framed 5 source path b
  return ⟨v,spec,rs,g,level,ss,b,out.tape,out.text,extracted,ranked,planted,built,
    out.slots,out.gates,out.width,out.rendered,out.decoded⟩

namespace Ground

def target (source path : String) : Option (Target source path) :=
  (preflight source path).bind Preflight.construct

namespace Target
variable (t : Target source path)

theorem bound : ∃ front, t.tape.slots = front ++ frame source path := ⟨_,t.slots⟩

def closed := t.spec = none
abbrev n := resources t.ss t.spec
abbrev ports := demands t.ss t.spec

def instantiate (p : Select.Pick) : Option Raw :=
  match t.spec with
  | none => decode t.ss p
  | some a => (decode t.ss p).map (Open.close a)

def invert (e : Raw) : Option Select.Pick :=
  match t.spec with
  | none => encode t.ss e
  | some a => (Open.unclose a e).bind (encode t.ss)

def read (ws : List Nat) : Option Raw := do
  let cells ← Record.prepare t.block.plan ws
  t.instantiate (t.block.decode (Record.values cells))

def Claim (e : Raw) : Prop :=
  match t.spec with
  | none => Derives t.rs t.g (t.level t.g) e
  | some a => ∃ body uses, Open.Paid t.rs a.cut t.g (height t.ss) body uses ∧
      uses.Perm (List.range a.locals.length) ∧ Open.close a body = e

end Target

structure Solution (t : Target source path) (e : Raw) : Prop where
  picked : ∃ p, Select.Valid t.n t.ports p ∧ t.instantiate p = some e
  derived : t.Claim e
  checked : ∃ u, t.s.signature.check t.s.goal e = some u ∧ Usage.run u [] = some []

#print axioms target
#print axioms Target.bound
#print axioms Target.read
#print axioms Target.invert
end Ground
end No.LFRelative

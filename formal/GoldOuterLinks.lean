import GoldOuterReplay
import GoldWatch

/- Dependencies for any monitor that reserves the direct references
   of public wrappers before exposing them. -/
namespace No.GoldOuterLinks
open GoldOuterReplay GoldOuterRole GoldWatch GoldLink GoldProtocol
open MerklePrefix Encoding
open NativeMerkle (pin digest Proper)

def Covers (watch : Watch) :=
  ∀ {bs : Bytes} {r : Role}, GoldOuterRole.read bs = some r → r.references ⊆ watch bs

theorem windows : Covers GoldPublication.windows := by
  intro bs r ok
  obtain ⟨_,rfl⟩ := read_iff.mp ok
  exact contains r

variable {hash : NativeFri.Suite} {proper : Proper hash} {m : Mode} {P : Record.Plan}
  {source : String} {proof : Bytes} {fuel : Nat} {v : View} {watch : Watch}
  {hist earlier later : History} {origin : Pin}

structure Linked (proper : Proper hash) (m : Mode) (P : Record.Plan) (source : String)
    (fuel : Nat) (proof : Bytes) (v : View) (watch : Watch) (hist : History) : Prop where
  parsed : TextRecord.decodePlan source = some P
  decoded : General hash fuel m source proof v
  covers : Covers watch
  logged : events proper m P source v ⊆ hist

variable (ok : Linked proper m P source fuel proof v watch hist)
include ok

theorem Linked.event {r : Role} (hit : r ∈ calls proper m P source v) :
    Event.digest r.bytes (digest proper r.bytes) ∈ hist :=
  ok.logged (List.mem_map_of_mem hit)

theorem Linked.step {r : Role} (hit : r ∈ calls proper m P source v)
    (prior : Depends watch hist origin (digest proper r.bytes))
    {key : Pin} (ref : key ∈ r.references) : Depends watch hist origin key :=
  .step prior (ok.event hit)
    (ok.covers (read_iff.mpr ⟨valid proper ok.parsed ok.decoded _ hit,rfl⟩) ref)

omit ok in
private theorem pinned {r : Role} {x : Bytes} (same : (digest proper r.bytes).val = x) :
    digest proper r.bytes = pin x := by
  subst x
  exact Subtype.ext (by simp [pin,digest,proper])

theorem Linked.selector (prior : Depends watch hist origin (pin v.run.pin)) :
    Depends watch hist origin (pin v.frame.early) := by
  rw [← (selected proper ok.parsed ok.decoded).2] at prior
  exact ok.step (by simp [calls]) prior (by simp [GoldOuterReplay.selector,Role.references])

theorem Linked.base (prior : Depends watch hist origin
    (pin (GoldOuterReplay.base hash m P source v))) :
    Depends watch hist origin (pin v.run.pin) ∧
    Depends watch hist origin (pin v.frame.early) ∧
    Depends watch hist origin (pin v.frame.late.trace) ∧
    Depends watch hist origin (pin v.frame.late.mask) := by
  have eq := paired proper ok.parsed ok.decoded
  rw [← pinned eq] at prior
  have prev : Depends watch hist origin (digest proper (trace P v).bytes) :=
    ok.step (by simp [calls]) prior (by simp [pair,Role.references])
  have sel : Depends watch hist origin (pin v.run.pin) :=
    ok.step (by simp [calls]) prev (by simp [trace,Role.references])
  exact ⟨sel,ok.selector sel,
    ok.step (by simp [calls]) prev (by simp [trace,Role.references]),
    ok.step (by simp [calls]) prior (by simp [pair,Role.references])⟩

theorem Linked.header (prior : Depends watch hist origin
    (pin v.run.late.transcript.header.table)) :
    Depends watch hist origin (pin (GoldOuterReplay.base hash m P source v)) := by
  cases m with
  | plain => exact prior
  | padded =>
    rw [← pinned (rotated_columns proper ok.parsed ok.decoded).1] at prior
    exact ok.step (by simp [calls]) prior (by simp [columns,Role.references])

theorem Linked.context (prior : Depends watch hist origin (pin v.run.late.context)) :
    Depends watch hist origin (pin v.run.pin) ∧
    Depends watch hist origin (pin v.frame.early) ∧
    Depends watch hist origin (pin v.frame.late.trace) ∧
    Depends watch hist origin (pin v.frame.late.mask) ∧
    Depends watch hist origin (pin v.frame.late.initial) := by
  rw [← pinned (late_context proper ok.parsed ok.decoded)] at prior
  have reach {k : Pin} (ref : k ∈ (last proper m P v).references) :=
    ok.step (by simp [calls]) prior ref
  have sel : Depends watch hist origin (pin v.run.pin) :=
    reach (by cases m <;> exact List.mem_cons_self)
  refine ⟨sel,ok.selector sel,reach ?_,reach ?_,reach ?_⟩
  all_goals cases m <;> simp [last,packet,GoldOuterReplay.context,Role.references]

-- Padded C also links to the late FRI seed, then the rotated-column
-- digest, then the pair used before the outside point was sampled.
theorem Linked.padded (mode : m = .padded)
    (prior : Depends watch hist origin (pin v.run.late.context)) :
    Depends watch hist origin (digest proper (draw v).bytes) ∧
    Depends watch hist origin (pin v.run.late.transcript.header.table) ∧
    Depends watch hist origin (pin (GoldOuterReplay.base hash m P source v)) := by
  subst m
  rw [← pinned (late_context proper ok.parsed ok.decoded)] at prior
  have d : Depends watch hist origin (digest proper (draw v).bytes) :=
    ok.step (by simp [calls]) prior (by simp [last,GoldOuterReplay.context,Role.references])
  have t : Depends watch hist origin (pin v.run.late.transcript.header.table) :=
    ok.step (by simp [calls]) d (by simp [draw,Role.references])
  exact ⟨d,t,ok.header t⟩

-- At any issue that reserved the origin, recover a typed wrapper by
-- looking only in the log before that issue.
theorem Linked.resolve {r : Role} {ds : List Pin}
    (safe : Safe hist) (good : Guarded watch hist)
    (cut : hist = later ++ ds.map Event.declare ++ earlier) (marked : origin ∈ ds)
    (hit : r ∈ calls proper m P source v)
    (prior : Depends watch hist origin (digest proper r.bytes)) :
    (GoldPublication.find earlier (digest proper r.bytes)).bind GoldOuterRole.read = some r := by
  rw [GoldWatch.resolve watch safe good cut marked prior (ok.event hit)]
  exact read_iff.mpr ⟨valid proper ok.parsed ok.decoded _ hit,rfl⟩

#print axioms Linked.base
#print axioms Linked.header
#print axioms Linked.context
#print axioms Linked.padded
#print axioms Linked.resolve
end No.GoldOuterLinks

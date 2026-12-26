import FriSize
import NativeDriver
import NativeManifest
import NativeWorld

/- A finite ideal experiment for a fixed adaptive driver. The supporting
   addresses, prefix horizon and call bound precede the choice of tape.
   These objects occur only in proofs. -/
namespace No.NativeIdeal
open NativeCalls NativeJoint NativeDriver NativeWorld NativeRetry
open ResidualSweep (Mode)
noncomputable section
variable {A : Type} {fuel Q : Nat} {source : String} {p : Record.Plan} {m : Mode}

def tapes (program : Program A) (fuel : Nat) :=
  let plan := NativeManifest.plan program
  pool plan.support (max fuel plan.blocks)

theorem live (program : Program A) (fuel : Nat) : 0 < (tapes program fuel).length :=
  NativeWorld.live ..

theorem laws (program : Program A) (fuel : Nat) :
    NativeRaw.Laws hashes (tapes program fuel) fuel (NativeManifest.plan program).support :=
  laws_of_le _ (Nat.le_max_left ..)

-- No byte observed by the program is in the zero extension of a stream.
-- A prefix has the uniform bound on histories blind to this input.
theorem prefix_law {program : Program A} {hash : NativeFri.Suite} {e : Entry}
    (law : Xof hash) (read : e ∈ (program.run hash).1) {s : List Tape}
    (blind : NativeRaw.Blind hashes (tapes program fuel) s e.query.engine e.query.input 0) :
    FreshDraw.Fresh s (fun ω => e.query.answer (hashes ω)) (256^e.query.width) := by
  obtain ⟨allowed,limit⟩ := ((NativeManifest.plan program).covered.2 hash law).2 e read
  exact NativeWorld.uniform allowed
    (Nat.le_trans limit (Nat.mul_le_mul_right _ (Nat.le_max_right ..))) blind

theorem room (m : Mode) (parsed : TextRecord.decodePlan source = some p) :
    0 < Retry.points (rows m p) := by
  have upper : rows m p ≤ 2^14 := (FriSize.layout parsed m).2.1
  unfold Retry.points Retry.L
  omega

def Budget (program : Program A) (Q : Nat) :=
  ∀ hash, Xof hash → (program.run hash).1.length ≤ Q

theorem automatic (program : Program A) :
    Budget program (NativeManifest.plan program).queries :=
  fun hash law => ((NativeManifest.plan program).covered.2 hash law).1

def limits (Q : Nat) : Retry.Limits := ⟨NativeProjection.limit*Q,Q,Q,Q,Q⟩

def Bound (parsed : TextRecord.decodePlan source = some p) (m : Mode)
    (Q : Nat) (pool : List Tape) (bad : Tape → Prop) :=
  let n := rows m p
  let b := SingleRun.standard (NativeProjection.plan m p) n (room m parsed)
  let H := 144*Q
  let R := 17*Q
  0 < pool.length ∧
  (2^256 * b.N) * Distance.count pool bad ≤
    (2^256 * (limits Q).total b n +
      b.N * (H*R + 3*(H*(H-1)/2) + (H*(limits Q).candidates + H*(H-1)/2))) * pool.length

def falseFile (source : String) (m : Mode) (p : Record.Plan) (d : Driver fuel A) (ω : Tape) :=
  NativePrior.FalseFile p source m (hashes ω) (files (hashes ω) source m d)

def falseAnswer (source : String) (m : Mode) (p : Record.Plan) (d : Driver fuel A) (ω : Tape) :=
  NativeRelation.FalseAnswer p source m (hashes ω) (files (hashes ω) source m d)

/-- One nonempty, finite experiment for every fixed observer, without an
    input list or a query bound supplied by the caller. The same table
    covers forced addresses and every observable reply, including arbitrary
    observer XOF lengths. The last clause is uniformity at a fresh input.
    Rereading a message preserves the earlier prefix. -/
theorem every_program (program : Program A) (fuel : Nat) :
    let plan := NativeManifest.plan program
    let world := tapes program fuel
    0 < world.length ∧ NativeLift.Covers plan.support program ∧
    NativeRaw.Laws hashes world fuel plan.support ∧
    ∀ hash, Xof hash →
      (program.run hash).1.length ≤ plan.queries ∧
      ∀ e ∈ (program.run hash).1,
        (e.query.engine,e.query.input) ∈ plan.support ∧ e.query.width ≤ plan.blocks*32 ∧
        ∀ s, NativeRaw.Blind hashes world s e.query.engine e.query.input 0 →
          FreshDraw.Fresh s (fun ω => e.query.answer (hashes ω)) (256^e.query.width) := by
  intro manifest world
  refine ⟨live ..,manifest.covered.1,laws ..,?_⟩
  intro hash valid
  obtain ⟨bounded,all⟩ := manifest.covered.2 hash valid
  exact ⟨bounded,fun e hit => ⟨(all e hit).1,(all e hit).2,fun _ => prefix_law valid hit⟩⟩

theorem execution (m : Mode) (p : Record.Plan) (program : Program A)
    (budget : Budget program Q) (fuel : Nat) :
    Execution m p fuel xof (fun ω => (NativeNormalize.normalize (hashes ω) program).1)
      (tapes program fuel) (144*Q) (17*Q) (limits Q) :=
  NativeLift.execution m p program (laws program fuel) (NativeManifest.plan program).covered.1
    (fun ω _ => budget (hashes ω) (xof ω))

/-- A caller can substitute any proved prior call cap. The sample space
    depends only on the compiled driver and public sampling fuel. -/
theorem sound (d : Driver fuel A) (parsed : TextRecord.decodePlan source = some p)
    (budget : Budget (compile source m d) Q) :
    Bound parsed m Q (tapes (compile source m d) fuel) (falseFile source m p d) :=
  ⟨live .., NativeDriver.sound d (room m parsed) parsed (execution m p _ budget fuel)⟩

theorem relation (d : Driver fuel A) (parsed : TextRecord.decodePlan source = some p)
    (budget : Budget (compile source m d) Q) :
    Bound parsed m Q (tapes (compile source m d) fuel) (falseAnswer source m p d) :=
  ⟨live .., NativeDriver.relation d (room m parsed) parsed (execution m p _ budget fuel)⟩

/-- Both conclusions with the automatic prior cap. This statement is
    uniform in the observer code, sampler fuel, plan and selected layout. -/
theorem driver (d : Driver fuel A) (m : Mode) (parsed : TextRecord.decodePlan source = some p) :
    let program := compile source m d
    let Q := (NativeManifest.plan program).queries
    let world := tapes program fuel
    Bound parsed m Q world (falseFile source m p d) ∧
    Bound parsed m Q world (falseAnswer source m p d) :=
  ⟨sound d parsed (automatic _),relation d parsed (automatic _)⟩

#print axioms every_program
#print axioms execution
#print axioms sound
#print axioms relation
#print axioms driver
end
end No.NativeIdeal

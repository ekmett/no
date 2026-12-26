import SaltedBranch
import AdaptiveMerkle
import CarryRows

/- A single public field and outside point, at fixed ideal leaf labels.
   The bit helper witness is built from the same three reserve words used
   on the late branch. The masks and reserve cells are separate draws. -/
namespace No.ProtectedBranch
open ScalarView ScalarView.Script AdaptiveMerkle PrimeField
open SaltedBatch.Schedule (Roots Observer positive_flat)
open NativeProjection (Selection)
noncomputable section
set_option exponentiation.threshold 520

structure Config (P : Record.Plan) (sel : Selection) (F E A : Type)
    [Lean.Grind.Field F] [Lean.Grind.Field E] [DecidableEq E]
    (n : Nat) (s : SaltedBatch.Schedule) where
  p : Script P sel F E
  rand : p.Randomness
  policy : Roots → AdaptiveScaled.Policy p.late
  early : Roots → Late sel → List E
  ask : Roots → p.Ask
  codec : Codec (Residue sel.field) F E
  openings : Openings p policy codec s
  see : Roots → Observer (Observation sel F E) A n

variable {P : Record.Plan} {sel : Selection} {F E A : Type}
    [Lean.Grind.Field F] [Lean.Grind.Field E] [DecidableEq E]
    {n : Nat} {s : SaltedBatch.Schedule}
    (c : Config P sel F E A n s)

namespace Config
private def zeros {K : Type} [Lean.Grind.Field K] {m xs} : MaskedView.Space (F:=K) m xs :=
  ⟨fun _ => 0,⟨_,Polynomial.const _ 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem positive :
    0 < (c.p.inputs c.rand (LateMask.raw 3)).length ∧
      0 < (samples c.p c.rand).length := by
  have reserves : 0 < c.p.draws.length := List.length_pos_of_mem
    ((FrameView.reserves_uniform c.p.late.s c.p.late.layout.valid rfl).2 (fun _ => 0))
  have masks : 0 < c.p.vectors.length := List.length_pos_of_mem
    ((MaskSampler.exact_space sel.field c.p.late.cosets.domain).2.2 zeros)
  have seeds : 0 < (ReserveView.seeds sel.field).length :=
    List.length_pos_of_mem ((ReserveView.exact_seeds _).2 (fun _ => 0))
  have draws := List.length_pos_of_mem (c.rand.full (fun _ _ => 0))
  have mix := List.length_pos_of_mem (c.rand.all zeros)
  have raw : 0 < (LateMask.raw 3).length := by
    rw [LateMask.raw_size]; exact Nat.pow_pos (Nat.two_pow_pos _)
  constructor
  · exact positive_flat reserves fun _ => positive_flat raw fun _ =>
      positive_flat masks fun _ => positive_flat draws fun _ => by rw [List.length_map]; exact mix
  · exact positive_flat masks fun _ => positive_flat seeds fun _ =>
      positive_flat reserves fun _ => positive_flat mix fun _ => by rw [List.length_map]; exact draws

variable (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)

-- Only the ordered active selectors and the field determine the
-- interpolation data for this record. No outside point is needed.
def data := (MaskedWire.bridge c.p.late.s c.p.late.layout.valid c.p.order r
  (encoding sel.field)).choose

-- The public plan, three reserve words and retained record determine
-- the entire active table. Padding is read separately from the tape.
def witness (bs : List LateMask.Coin) : Data F :=
  let _ := valid  -- Keep the checked-plan argument for callers.
  CarryRows.rows c.p.base (GoldView.body r bs) (c.p.plan (c.p.reply r bs)).s

theorem honest {bs : List LateMask.Coin} (len : bs.length = 3) :
    c.p.Honest r bs (c.witness r valid bs) := by
  let a := c.p
  let s := (a.plan (a.reply r bs)).s
  have hit := ScalarView.answers (sel:=sel) r valid a.late.s a.late.b a.late.u
    a.late.layout.valid a.late.layout.hit a.late.layout.away bs len
  have good : CarryRows.Answers (GoldView.body r bs) s := by
    have short := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
    refine ⟨hit.1,by rw [hit.1]; exact a.limit,
      Nat.lt_trans (by decide) sel.field.prime.1,short,fun _ _ _ => DigitRequests.coeff_lt _ _ _,?_⟩
    intro j
    let cs := ScalarSound.weights P sel a.late.s a.late.b a.late.u j
    have size : cs.length = (GoldView.body r bs).length := by
      rw [hit.1]; exact ScalarOpening.length _ _ _ _ _ _ j
    exact (DigitRequests.linear sel.field _ cs size).trans
      (congrArg (PrimeField.val sel.field) (hit.2 j))
  intro draw
  let pad := EarlyView.pad s.bytes a.reserve draw
  exact ⟨fun j => CarryRows.bit a.base _ s good.len _ _ pad j,
    good.padded a.base a.reserve pad ((EarlyGeometry.fits _).mpr a.room)⟩

theorem represents (checked : Record.check (Compare.compile P) r.inputs = true) :
    c.p.Represents r (c.data r) := by
  have bridge := (MaskedWire.bridge c.p.late.s c.p.late.layout.valid c.p.order r
    (encoding sel.field)).choose_spec
  refine ⟨?_,fun k => funext ((bridge _).2.2.2 c.p.late.u c.p.late.layout.away)⟩
  intro k d
  let draw := ScalarReserve.total c.p.late.s c.p.late.b k d
  apply (c.p.late.s.constraints c.p.late.layout.valid (c.data r) draw).mpr
  intro x hx
  rw [← c.p.late.s.real_row c.p.late.layout.valid (c.data r) draw hx]
  have active := r.active (encoding sel.field) checked
  rw [← (bridge draw).1] at active
  exact active _ (List.mem_map_of_mem hx)

variable (labels : SaltedBatch.Site → SaltedBatch.Word)
    (background : SaltedBatch.Key → SaltedBatch.Word) (node : SaltedBatch.Parents)

def real := s.branchReal labels background node (c.p.inputs c.rand (LateMask.raw 3))
  (c.p.committed (c.witness r valid) (c.data r) c.codec)
  (emit c.p c.policy c.early c.ask (c.witness r valid) (c.data r)) c.see c.openings.pick

def model := s.branchModel labels background node (samples c.p c.rand)
  (simulate c.p c.policy c.early c.ask) (Script.read c.codec) c.see c.openings.pick

theorem live :
    0 < (c.real r valid labels background node).length ∧
    0 < (c.model labels background node).length :=
  s.branch_positive _ _ _ _ _ _ _ _ _ _ _ c.positive.1 c.positive.2

theorem law (checked : Record.check (Compare.compile P) r.inputs = true) :
    LateMask.Close 1 (3*sel.field.q + 2^256*n)
      (c.real r valid labels background node) (c.model labels background node) := by
  apply s.branch _ _ _ _ _ _ _ _ _ _ _
  · exact AdaptiveMerkle.fixed r c.p c.rand c.policy c.early c.ask _ _
      (c.represents r checked) (fun _ h => c.honest r valid h)
  intro roots x _ i current shown
  apply AdaptiveMerkle.point
  have legal := c.openings.within roots
    (emit c.p c.policy c.early c.ask (c.witness r valid) (c.data r) roots x) i.1 current.1 shown
  exact ((indices_iff _ _ _ _ _ _ _ _).mp legal).2

end Config
end
#print axioms Config.honest
#print axioms Config.live
#print axioms Config.law
end No.ProtectedBranch

import ProtectedInputs
import ProtectedOverlay
import ProtectedCausal
import GoldHonest

/- A checked assignment, a fixed nonce, and a staged producer. Only the
   five protected leaf families use the additional finite oracle. Every
   parent digest still comes from the original public suite. -/
namespace No.ProtectedOracle
open Encoding ProtectedPrefix
open SaltedBatch (Tag Site Word Salts Coins Parents)
open SaltedOracle (Oracle)
open NativeProjection (Selection)
open LinkedComplete (Field)
open ProtectedCausal (base rank Tape)
open ProtectedSetup (Chosen)
open ProtectedWire (Shape)
noncomputable section

structure Instance (p : Prefix) (P : Record.Plan) where
  plan : GoldEnvelope.Public p P
  nonce : p.nonce.length = 32
  xof : NativeJoint.Xof p.hash
  witness : Rows.Witness (MaskedSound.layout P)
  checked : Record.check (Compare.compile P) witness.inputs = true
  tape : Tape P
  salts : Salts

variable {p : Prefix} {P : Record.Plan} (i : Instance p P)

-- Use only the stage and purpose octets of the declared tree ID.
def parents (p : Prefix) : Parents := fun t x y =>
  let key := p.nonce ++ [t.stage.toUInt8,t.purpose.toUInt8]
  let msg := "No/gold/salted-node/v3".toUTF8.data.toList ++ key ++ (word x ++ word y)
  ⟨decode (p.hash.b3 msg 32) % (2^256),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem parent (width : NativeMerkle.Proper p.hash) (t : SaltedMerkle.Tree) (x y : Word) :
    p.hash.b3 (SaltedMerkle.parent p.nonce t (word x) (word y)) 32 =
      word (parents p t.tag x y) := by
  let d := p.hash.b3 (SaltedMerkle.parent p.nonce t (word x) (word y)) 32
  have size : d.length = 32 := width _
  have cap := decode_lt d
  rw [size] at cap
  have low : decode d < 2^256 := cap
  change d = little 32 (decode d % (2^256))
  rw [Nat.mod_eq_of_lt low,← size,little_decode]

namespace Instance

def valid : RetainedRecord.Valid P := RetainedRecord.valid i.plan.parsed

def rows := ProtectedCausal.rows p i.plan.limits i.nonce i.witness i.valid i.tape (parents p)

theorem causal : SaltedOracle.Causal (base P) rank i.rows :=
  ProtectedCausal.causal p i.plan.limits i.nonce i.witness i.valid i.tape (parents p)

def labels (o : Oracle) := SaltedOracle.induced (base P) rank i.salts i.rows o

def roots (o : Oracle) := (base P).roots (i.labels o) (parents p)

def coins (o : Oracle) : Coins := ⟨i.salts,i.labels o,o,parents p⟩

def install (p : Prefix) (P : Record.Plan) (o : Oracle) : Prefix :=
  {p with hash := ProtectedOverlay.install p.hash p.nonce (height P) (gold P) o}

variable (o : Oracle)

theorem unchanged (p : Prefix) (P : Record.Plan) :
    ProtectedSuite.Agrees p.hash (install p P o).hash :=
  ProtectedOverlay.agrees ..

include i in
theorem xof_installed : NativeJoint.Xof (install p P o).hash :=
  ProtectedOverlay.xof _ _ _ _ _ i.xof

variable {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

def FieldAt (sel : Selection) :=
  field p P ((i.roots o)[0]?.getD 0) = some sel

def OutsideAt (u : Field sel) :=
  outside p P sel ((i.roots o)[0]?.getD 0) ((i.roots o)[1]?.getD 0)
    ((i.roots o)[2]?.getD 0) = some u

-- The prior arithmetic did not consult the installed oracle. Its
-- checked plan and occupied leaf payloads agree definitionally.
theorem consistent (chosen : i.FieldAt o sel) (point : i.OutsideAt o u) :
    let a := ProtectedPrivacy.run (install p P o) i.plan.limits ok
    let q := GoldEnvelope.geometry p sel i.nonce i.plan.limits
    q.Consistent (fun m => (install p P o).hash.b3 m 32) (i.coins o)
      (a.rows i.witness i.valid (i.tape.input i.plan.limits ok)) := by
  intro a q
  apply ProtectedOverlay.consistent p.hash q o
  · intro t j live
    have mem : (base P).live (t.tag,j) := by
      refine ⟨?_,live⟩
      change t.tag ∈ ProtectedBatch.tags
      cases t <;> decide
    have hit := SaltedOracle.answer (base P) rank i.salts i.rows i.causal o _ mem
    have row := ProtectedCausal.selected p i.plan.limits i.nonce i.witness i.valid i.tape
      (parents p) (i.labels o) ok chosen point t j
    change i.labels o _ = o ⟨_,_,i.rows (i.labels o) (t.tag,j)⟩ at hit
    change i.rows (i.labels o) (t.tag,j) = _ at row
    rw [row] at hit
    exact hit.symm
  · exact parent (fun m => i.xof.size .blake m 32)

-- Recompute the five roots; do not assume a pinned commitment or a
-- successful verifier call. The two selectors use only public streams.
theorem branch (chosen : i.FieldAt o sel) (point : i.OutsideAt o u) :
    let q := install p P o
    let a := (ProtectedPrivacy.run q i.plan.limits ok).c
    GoldHonest.Branch q i.plan.limits ok (a.witness i.witness i.valid) (a.data i.witness)
      (i.roots o) (i.tape.input i.plan.limits ok) (i.coins o) i.nonce := by
  intro q a
  have eq := unchanged o p P
  have pub : GoldEnvelope.Public q P :=
    ⟨i.plan.parsed,i.plan.supported,i.plan.zero,i.plan.limits⟩
  refine ⟨pub,(fun m => (i.xof_installed o).size .blake m 32),?_,?_,?_,
    i.consistent o ok chosen point⟩
  · exact (eq.field i.plan.parsed _).trans chosen
  · exact (eq.outside i.plan.parsed _ _ _ _).trans point
  · rw [SaltedBatch.Schedule.commit_eq]; rfl

-- The public refusal test and actual proof both use the installed
-- suite here. No oracle programming or arbitrary labels are inputs.
theorem honest (chosen : i.FieldAt o sel) (point : i.OutsideAt o u) :
    let q := install p P o
    let a := (ProtectedPrivacy.run q i.plan.limits ok).c
    let data := a.data i.witness
    let z := a.witness i.witness i.valid
    let x := i.tape.input i.plan.limits ok
    (∃ proof, GoldHonest.output q i.plan.limits ok z data (i.roots o) x (i.coins o) = some proof ∧
        GoldVerifier.verify q.hash q.fuel .padded q.source proof = true) ↔
      ¬ GoldEnvelope.Refused q P sel u (i.roots o)
        (GoldLateActual.observation q i.plan.limits ok z data (i.roots o) x) :=
  GoldHonest.honest (install p P o) i.plan.limits ok (i.roots o) _ _ i.nonce
    i.witness i.valid i.checked (fun m n => (i.xof_installed o).size .blake m n) i.tape.three
    (i.branch o ok chosen point)

#print axioms consistent
#print axioms branch
#print axioms honest
end Instance
end
end No.ProtectedOracle

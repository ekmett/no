import GoldPlainCarry
import ProtectedBytes
import OrdinaryPrivacy

/- Connect the three consecutive field segments of a successful read
   to the arithmetic experiment. The execution path operates on the
   coefficient lists directly, without materializing this view. -/
namespace No.GoldPadded
open NativeProjection (Selection)
open LinkedComplete (Field)
open ProtectedSetup (Limits Chosen script)
open ProtectedPrefix (Prefix)
open OrdinaryPrivacy (RecordInput)
open Goldilocks (F)

variable {P : Record.Plan} {sel : Selection} {u : Field sel}
    (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
    (w : RecordInput P) (keys : List LateMask.Coin) (native : List (Field sel))
    (pads : List F)

noncomputable def input : (script lim ok).Input :=
  let a := script lim ok
  let z := GoldLateCoins.decode a native
  let g := ProtectedTape.read a pads
  (z.1,keys,z.2,g.1,g.2)

-- Use the actual quotient and biased-carry construction for the early
-- helpers. Its input is fixed before the Goldilocks mixing weights.
noncomputable def witness (_p : Prefix) (bounds : Limits P) (chosen : Chosen P sel u)
    (r : RecordInput P) (_valid : RetainedRecord.Valid P) (bs : List LateMask.Coin) :
    ScalarView.Script.Data F :=
  let a := script bounds chosen
  GoldPlainCarry.rows (GoldView.body r.r bs) (a.plan (a.reply r.r bs)).s

noncomputable def data := (ProtectedPrivacy.run p lim ok).c.data w.r

noncomputable def view (valid : RetainedRecord.Valid P) (rs : SaltedBatch.Schedule.Roots) :=
  GoldLateActual.observation p lim ok (witness p lim ok w valid) (data p lim ok w) rs
    (input lim ok keys native pads)

noncomputable def committed (valid : RetainedRecord.Valid P) :=
  GoldHonest.rows p lim ok (witness p lim ok w valid) (data p lim ok w)
    (input lim ok keys native pads)

variable (valid : RetainedRecord.Valid P) (rs : SaltedBatch.Schedule.Roots)

theorem spec_eq :
    GoldMixActual.spec P sel u (view p lim ok w keys native pads valid rs) =
      ((script lim ok).plan ((script lim ok).reply w.r keys)).s := by
  let c := (ProtectedPrivacy.run p lim ok).c
  let a := script lim ok
  let x := input lim ok keys native pads
  let o := view p lim ok w keys native pads valid rs
  have answer : o.2.1 = a.reply w.r keys :=
    ((c.policy rs).recovery (c.represents w.r w.checked) (ScalarView.secret sel keys)
      x.1 x.2.2.1).1
  unfold GoldMixActual.spec
  rw [answer]
  rfl

theorem length (len : keys.length = 3) :
    (GoldView.body w.r keys).length =
      (GoldMixActual.spec P sel u (view p lim ok w keys native pads valid rs)).bytes :=
  GoldOpening.length (GoldView.parse (h:=1) w.r valid.compile [] keys len)

#print axioms spec_eq
#print axioms length
end No.GoldPadded

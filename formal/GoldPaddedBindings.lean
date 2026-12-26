import GoldPaddedCursor

/- The tables used for the commitments are also the rows of the
   checked arithmetic trace, including the rotated openings.
   Compare only live Merkle indices, irrespective of default values. -/
namespace No.GoldPaddedWriter
open ProtectedPrefix (Prefix height gold)
open ProtectedSetup (Chosen Limits)
open GoldPadded (witness data input view committed)
open OrdinaryPrivacy (RecordInput)
open NativeProjection (Selection)
open SaltedMerkle (Tree)
open SaltedBatch.Schedule (Roots)
open GoldPaddedTape (Prior)

variable {P : Record.Plan} {sel : Selection} (p : Prefix) (lim : Limits P)
  (w : RecordInput P) (d : Draws sel) (ok : Chosen P sel d.u)
  (valid : RetainedRecord.Valid P)

def Draws.pads := d.prior.bits ++ d.tail

noncomputable def spec :=
  GoldMixActual.spec P sel d.u (view p lim ok w d.prior.keys d.native d.pads valid [])

theorem spec_at (rs : Roots) :
    spec p lim w d ok valid =
      GoldMixActual.spec P sel d.u (view p lim ok w d.prior.keys d.native d.pads valid rs) := by
  rw [spec,GoldPadded.spec_eq,GoldPadded.spec_eq]

def Draws.Fits (P : Record.Plan) :=
  d.prior.keys.length = 3 ∧ d.prior.bits.length = ProtectedBytes.firstCount P ∧
  d.native.length = 2 * ProtectedPrefix.rows P + 3 * GoldRequest.spares P

theorem cached (words : List Nat) (s : GoldMix.Spec) :
    let z := start p P words d.prior
    let n := native p P d.prior words sel d.native
    let e := early p P sel d.prior z s d.tail
    roots z n e = GoldPaddedTrees.roots p P sel d.prior.salts (rows z n e) := by
  intro z n e
  simp only [roots,GoldPaddedTrees.roots,ProtectedWire.order,List.map_cons,List.map_nil,
    z,n,e,start,native,early,rows,Tree.tag,Function.comp_def,GoldPaddedTrees.bits_eq p P sel]

theorem live (size : d.Fits P) :
    let z := start p P w.r.words d.prior
    let n := native p P d.prior w.r.words sel d.native
    let e := early p P sel d.prior z (spec p lim w d ok valid) d.tail
    ∀ a, (ProtectedCausal.base P).live a →
      rows z n e a = committed p lim ok w d.prior.keys d.native d.pads valid a := by
  intro z n e a live
  rcases a with ⟨tag,i⟩
  have present : tag ∈ ProtectedWire.order.map Tree.tag := live.1
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp present
  cases t <;> simp only [rows,z,n,e,start,native,early,Tree.tag,Draws.pads]
  · exact GoldPaddedPrior.bits_row p lim ok w size.1 size.2.1 d.native d.tail valid i live.2
  · exact congrArg GoldRotatedLate.rowBytes
      (GoldPaddedTrace.lookup p lim ok w d.prior.keys d.native d.pads size.2.2 i live.2).1
  · exact congrArg GoldRotatedLate.auxBytes
      (GoldPaddedTrace.lookup p lim ok w d.prior.keys d.native d.pads size.2.2 i live.2).2
  · exact GoldPaddedHelpers.helper_row p lim ok w d.prior.keys d.native d.pads valid [] i live.2
  · exact GoldPaddedHelpers.mask_row p lim ok w d.prior.keys d.native d.pads valid i live.2

noncomputable def values := committed p lim ok w d.prior.keys d.native d.pads valid
noncomputable def pins := GoldPaddedTrees.roots p P sel d.prior.salts (values p lim w d ok valid)
noncomputable def coins := GoldPaddedTrees.coins p P sel d.prior.salts (values p lim w d ok valid)

theorem aligned (size : d.Fits P) :
    let z := start p P w.r.words d.prior
    let n := native p P d.prior w.r.words sel d.native
    let e := early p P sel d.prior z (spec p lim w d ok valid) d.tail
    roots z n e = pins p lim w d ok valid := by
  intro z n e
  exact (cached (P:=P) p d w.r.words (spec p lim w d ok valid)).trans
    (GoldPaddedTrees.roots_congr p P sel d.prior.salts (live p lim w d ok valid size))

theorem fits (size : d.Fits P) (rs : Roots) :
    GoldEnvelope.Fits P sel d.u (view p lim ok w d.prior.keys d.native d.pads valid rs) :=
  GoldEnvelope.fits p lim ok (witness p lim ok w valid) (data p lim ok w) rs
    (input lim ok d.prior.keys d.native d.pads)
    ((ProtectedPrivacy.run p lim ok).c.represents w.r w.checked)
    (GoldPaddedHelpers.honest p lim ok w valid size.1)

theorem packets_eq (size : d.Fits P) (width : p.nonce.length = 32) :
    let z := start p P w.r.words d.prior
    let n := native p P d.prior w.r.words sel d.native
    let e := early p P sel d.prior z (spec p lim w d ok valid) d.tail
    let rs := roots z n e
    let x := input lim ok d.prior.keys d.native d.pads
    let idx := GoldHonest.ids p lim ok (witness p lim ok w valid) (data p lim ok w) rs x
    GoldPaddedTrees.packetsAt p P sel d.prior.salts (rows z n e) rs idx.1 idx.2 =
      GoldHonest.packets p lim ok (witness p lim ok w valid) (data p lim ok w) rs x
        (coins p lim w d ok valid) := by
  intro z n e rs x idx
  have same (a b : List Nat) : GoldPaddedTrees.packetsAt p P sel d.prior.salts (rows z n e)
      rs a b = GoldPaddedTrees.packets p P sel d.prior.salts (values p lim w d ok valid) a b := by
    rw [show rs = _ from cached (P:=P) p d w.r.words (spec p lim w d ok valid)]
    exact GoldPaddedTrees.packets_congr p P sel d.prior.salts (live p lim w d ok valid size) a b
  rw [same,GoldPaddedTrees.packets_eq _ _ _ _ _ _ _ width lim]
  unfold GoldHonest.packets GoldLateActual.observation
  dsimp only
  rw [ProtectedPrivacy.actual p lim ok rs]
  rfl

#print axioms aligned
#print axioms packets_eq
#print axioms fits
end No.GoldPaddedWriter

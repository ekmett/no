import ProtectedSelection

/- Compute the opening-dependent witness only for the helpers.
   The earlier row bytes can be computed from the prefix inputs alone. -/
namespace No.ProtectedSelection
open NativeProjection (Selection)
open Goldilocks (F)
open LinkedComplete (Field)
open PaddingMask (Column Schedule)
open ScalarView
noncomputable section
set_option exponentiation.threshold 520
variable {P : Record.Plan} {A : Type} {l g n : Nat} {d : Layout}
    {sel : Selection} {u : Field sel}
    (a : Run d P A l g n sel u) (r : Rows.Witness (MaskedSound.layout P))
    (valid : RetainedRecord.Valid P)

abbrev PriorDraw (P : Record.Plan) (h : Nat) :=
  EarlyView.Coins F Column (GoldSample.bytes P 1) h

-- No selected field, late draw, outside point or helper in these bytes.
def bitsRow (base : Air.Encoding F Goldilocks.p) (h : Nat)
    (bs : List LateMask.Coin) (draw : PriorDraw P h) (x : F) :=
  let w := EarlyMasked.width (GoldSample.bytes P 1) h
  GoldMerkle.early.emit fun j =>
    EarlyMasked.first base (EarlyGeometry.depth w) (EarlyGeometry.h base w)
      (GoldView.body r bs)
      (fun k j => EarlyView.pad (GoldSample.bytes P 1) h draw k (.bit j)) j x

-- After field selection use the same early words, a fresh reserve draw
-- and one fresh mask. Both row functions are independent of u.
def traceRow (sel : Selection) (s : Schedule (Field sel)) (b : Field sel)
    (ok : s.Valid) (order : s.active.map s.selectors = MaskedWire.selectors (MaskedSound.layout P))
    (bs : List LateMask.Coin) (coins : s.Coins) (x : Field sel) :=
  let data := (MaskedWire.bridge s ok order r (PrimeField.encoding sel.field)).choose
  BatchBytes.rowBytes (fun v => Encoding.little 32 (PrimeField.val sel.field v))
    (ScalarReserve.wires s data b (secret sel bs) coins x)

def auxRow (sel : Selection) (s : Schedule (Field sel)) (scale : Field sel)
    (ok : s.Valid) (pos : 0 < s.reserve.length) (coins : s.Coins)
    (M : Field sel → Field sel) (x : Field sel) :=
  GoldRotatedLate.auxBytes (M x, fun j => (ReserveFactor.factor s ok pos coins j).choose (scale*x))

namespace Run

def prior (x : a.c.p.Input) : PriorDraw P d.reserve :=
  cast (congrArg (PriorDraw P) a.reserve) x.2.2.2.1

def coins (x : a.c.p.Input) : (d.late sel).Coins :=
  cast (congrArg Schedule.Coins a.late) x.1

def rows (x : a.c.p.Input) :=
  a.c.p.committed (a.c.witness r valid) (a.c.data r) a.c.codec x

theorem bits (x : a.c.p.Input) (hit : x ∈ a.c.p.inputs a.c.rand (LateMask.raw 3)) (i : Nat) :
    a.rows r valid x (⟨0,0⟩,i) = bitsRow r d.base d.reserve x.2.1 (a.prior x) (d.earlyPoint i) := by
  rcases x with ⟨coins,bs,M,draw,m⟩
  have len : bs.length = 3 := by
    obtain ⟨_,_,inside⟩ := List.mem_flatMap.mp hit
    obtain ⟨ys,mem,inside⟩ := List.mem_flatMap.mp inside
    obtain ⟨_,_,inside⟩ := List.mem_flatMap.mp inside
    obtain ⟨_,_,inside⟩ := List.mem_flatMap.mp inside
    obtain ⟨_,_,eq⟩ := List.mem_map.mp inside
    have same : ys = bs := congrArg (fun t : a.c.p.Input => t.2.1) eq
    rw [← same]
    exact LateMask.draw_length mem
  rw [rows,a.codec,ProtectedBatch.bits_eq _ _ _ _ _ _ _ _ _ _ _ (a.c.honest r valid len)]
  change bitsRow r a.c.p.base a.c.p.reserve bs draw (d.earlyPoint i) = _
  rw [a.base]
  have same {h k : Nat} (e : h = k) (v : PriorDraw P h) :
      bitsRow r d.base h bs v (d.earlyPoint i) =
        bitsRow r d.base k bs (cast (congrArg (PriorDraw P) e) v) (d.earlyPoint i) := by
    cases e
    rfl
  exact same a.reserve draw

include a
theorem schedule : (d.late sel).Valid := a.late ▸ a.c.p.late.layout.valid

theorem order : (d.late sel).active.map (d.late sel).selectors =
    MaskedWire.selectors (MaskedSound.layout P) := by
  rw [← a.late]
  exact a.c.p.order

theorem reserve_pos : 0 < (d.late sel).reserve.length := a.late ▸ a.c.p.late.positive

theorem trace (x : a.c.p.Input) (i : Nat) :
    a.rows r valid x (⟨1,0⟩,i) =
      traceRow r sel (d.late sel) (d.b sel) a.schedule a.order x.2.1 (a.coins x)
        (d.latePoint sel i) := by
  rcases x with ⟨coins,bs,M,draw,m⟩
  rw [rows,a.codec,ProtectedBatch.trace_eq]
  change traceRow r sel a.c.p.late.s a.c.p.late.b a.c.p.late.layout.valid
    a.c.p.order bs coins (d.latePoint sel i) = _
  rw (occs := .pos [1]) [a.root]
  have same {s t : Schedule (Field sel)} (e : s = t)
      (yes : s.Valid) (order : s.active.map s.selectors = MaskedWire.selectors (MaskedSound.layout P))
      (v : s.Coins) :
      traceRow r sel s (d.b sel) yes order bs v (d.latePoint sel i) =
      traceRow r sel t (d.b sel) (e ▸ yes) (e ▸ order) bs
        (cast (congrArg Schedule.Coins e) v) (d.latePoint sel i) := by
    cases e
    rfl
  exact same a.late _ _ coins

theorem aux (x : a.c.p.Input) (i : Nat) :
    a.rows r valid x (⟨1,1⟩,i) =
      auxRow sel (d.late sel) (TwoCoset.scale sel (d.used sel) (d.shift sel))
        a.schedule a.reserve_pos (a.coins x) x.2.2.1.val (d.latePoint sel i) := by
  rcases x with ⟨coins,bs,M,draw,m⟩
  rw [rows,a.codec,ProtectedBatch.aux_eq]
  change auxRow sel a.c.p.late.s a.c.p.late.scale a.c.p.late.layout.valid
    a.c.p.late.positive coins M.val (d.latePoint sel i) = _
  rw (occs := .pos [1]) [a.scale]
  have same {s t : Schedule (Field sel)} (e : s = t)
      (yes : s.Valid) (pos : 0 < s.reserve.length) (v : s.Coins) :
      auxRow sel s (TwoCoset.scale sel (d.used sel) (d.shift sel))
        yes pos v M.val (d.latePoint sel i) =
      auxRow sel t (TwoCoset.scale sel (d.used sel) (d.shift sel)) (e ▸ yes) (e ▸ pos)
        (cast (congrArg Schedule.Coins e) v) M.val (d.latePoint sel i) := by
    cases e
    rfl
  exact same a.late _ _ coins

end Run
end
#print axioms Run.bits
#print axioms Run.trace
#print axioms Run.aux
end No.ProtectedSelection

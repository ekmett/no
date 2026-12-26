import GoldPlainEarly
import FriVector

/- Evaluate the 27 helper columns on the same coset as the prior bits.
   Each mixer row reads two positions and the cyclic successor wraps
   in the extended domain. -/
namespace No.GoldPlainHelpers
open Encoding (Bytes)
open GoldCubic (E)
open Goldilocks (F encoding)
open EarlyGeometry (depth)
open GoldMix (Spec)
open GoldMixHonest (Trace)

private def extend (w : Nat) (v : Nat → F) :=
  FastExtend.table (depth w) (EarlyGeometry.h encoding w)
    (EarlyGeometry.outer encoding w) (EarlyGeometry.shift encoding) v

private theorem extended {w i : Nat} (v : Nat → F) (fit : depth w ≤ 30)
    (live : i < 2^(depth w+2)) :
    ((extend w v)[i]?).getD 0 =
      FFT.polynomial (depth w) (EarlyGeometry.h encoding w) v (ProtectedBatch.goldPoint w i) := by
  rw [extend,FastExtend.lookup _ _ _ _ _ live,
    FFT.extended _ _ _ _ (EarlyGeometry.outer_ok encoding w fit) live]
  rfl

-- Each accumulator reads its previous value and this row's byte and
-- carry bit. Save the old value before stepping to the next row.
private def scan (n : Nat) (step : Nat → F → F) : Array F :=
  (n.fold (fun i _ (z : Array F × F) => (z.1.push z.2,step i z.2)) (#[],0)).1

private theorem scan_eq (n : Nat) (step : Nat → F → F) (f : Nat → F)
    (start : f 0 = 0) (next : ∀ i, i < n → step i (f i) = f (i+1)) :
    scan n step = Array.ofFn (fun i : Fin n => f i.val) := by
  suffices n.fold (fun i _ (z : Array F × F) => (z.1.push z.2,step i z.2)) (#[],0) =
      (Array.ofFn (fun i : Fin n => f i.val),f n) by
    exact congrArg Prod.fst this
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [Nat.fold_succ,ih (fun i hi => next i (by omega)),Array.ofFn_succ]
    simp only [next n (by omega)]
    rfl

-- Evaluate each carry once before splitting it into its 29 bits.
open DigitAgreement BoundedCarry in
private def digits (b : Bytes) (s : Spec) (a : GoldRate.Axis) :=
  let x := DigitRequests.byte b
  let c := s.coeff a
  let k := total x c b.length / s.q
  let d := witness B C (partialSum B x c b.length) (rhs s.q (s.reply a) k)
  let saved := Array.ofFn fun j : Fin 8 => d j.val
  let w := EarlyTrace.carryWitness encoding (fun _ _ => 0) k (fun j => saved[j]?.getD 0)
  Array.ofFn fun i : Fin 231 => CarryBits.unpack w i.val

private def atRow (z : Array F) (i : Nat) := z[i]?.getD 0

private theorem digit_eq (b : Bytes) (s : Spec) (a : GoldRate.Axis) {i : Nat} (hi : i < 231) :
    atRow (digits b s a) i = GoldPlainCarry.packed b s a i := by
  have h : 1 + (i-28)/29 < 8 := by omega
  simp only [atRow,digits,GoldPlainCarry.packed,CarryRows.packed,CarryBits.unpack,EarlyTrace.carryWitness,
    Array.getElem?_ofFn,dif_pos hi,dif_pos h,Option.getD_some]

private theorem atRow_eq (b : Bytes) (s : Spec) (a : GoldRate.Axis) :
    atRow (digits b s a) = fun i => GoldPlainCarry.cells b s i (.late a) := by
  funext i
  simp only [GoldPlainCarry.cells,EarlyMasked.fill,EarlyMasked.count,GoldPlainCarry.rows,CarryRows.rows,EarlyRows.table]
  by_cases hi : i < 231
  · simp [hi,digit_eq _ _ _ hi]
  · simp [atRow,digits,hi]

private def sums (b : Bytes) (s : Spec) (a : GoldRate.Axis) (j : Fin 8) (z : Array F) :=
  let v := DigitRequests.byte b
  scan (max s.bytes 231) fun i x =>
    EarlyRows.step encoding s a j i fun
      | .bit k => encoding.cast (PayloadBits.digit (v i) k.val)
      | .late _ => atRow z i
      | .acc .. => x

private theorem sums_eq (b : Bytes) (s : Spec) (a : GoldRate.Axis) (j : Fin 8) :
    atRow (sums b s a j (digits b s a)) = fun i => GoldPlainCarry.cells b s i (.acc a j) := by
  let f := EarlyRows.running encoding s (GoldPlainCarry.input b) (GoldPlainCarry.packed b s) a j
  unfold sums
  rw [scan_eq _ _ f (EarlyRows.start ..)]
  · funext i
    simp only [atRow,Array.getElem?_ofFn,GoldPlainCarry.cells,EarlyMasked.fill,
      EarlyMasked.count,GoldPlainCarry.rows,CarryRows.rows,EarlyRows.table]
    by_cases hi : i < max s.bytes 231 <;> simp [hi,f]
  intro i _
  apply EarlyRows.next encoding s (GoldPlainCarry.input b) (GoldPlainCarry.packed b s) a j i _ _ _ rfl
  · intro _ k
    have idx : (8*i+k.val)/8 = i := by omega
    have rem : (8*i+k.val)%8 = k.val := by omega
    simp [GoldPlainCarry.input,CarryRows.input,PayloadBits.bits,idx,rem,DigitRequests.byte]
  · intro hi
    exact digit_eq _ _ _ hi

abbrev Pad := EarlyView.Data F GoldRate.Axis

private def extendWith (reserve : Nat) (s : Spec) (pad : Pad)
    (c : EarlyRows.Column GoldRate.Axis) (v : Nat → F) :=
  let n := EarlyMasked.count s.bytes c
  extend (GoldMix.width reserve s) fun i => if i < n then v i else pad i c

private theorem pad_eq (reserve : Nat) (b : Bytes) (s : Spec) (pad : Pad)
    (c : EarlyRows.Column GoldRate.Axis) :
    extendWith reserve s pad c (fun i => GoldPlainCarry.cells b s i c) =
      extend (GoldMix.width reserve s) (fun i => EarlyMasked.fill s.bytes
        (GoldPlainCarry.rows b s) pad i c) := by
  apply congrArg (extend _)
  funext i
  simp only [GoldPlainCarry.cells,EarlyMasked.fill]
  split <;> rfl

private def columns (reserve : Nat) (pad : Pad) (b : Bytes) (s : Spec) (a : GoldRate.Axis) :=
  let z := digits b s a
  (extendWith reserve s pad (.late a) (atRow z),Array.ofFn fun j : Fin 8 =>
    extendWith reserve s pad (.acc a j) (atRow (sums b s a j z)))

private def select {A : Type} (x y z : A) : GoldRate.Axis → A
  | .x => x
  | .y => y
  | .z => z

@[macro_inline] def makeAt (reserve : Nat) (pad : Pad) (b : Bytes) (s : Spec) : Nat → GoldTables.Last :=
  let x := columns reserve pad b s .x
  let y := columns reserve pad b s .y
  let z := columns reserve pad b s .z
  let col := select x y z
  fun i => ProtectedBatch.helpers (fun a => atRow (col a).1 i)
    (fun a j => atRow ((col a).2[j.val]?.getD #[]) i)

def traceAt (reserve : Nat) (pad : Pad) (b : Bytes) (s : Spec) : Trace :=
  let w := GoldMix.width reserve s
  let t := EarlyRows.interpolate (depth w) (EarlyGeometry.h encoding w)
    (EarlyMasked.fill s.bytes (GoldPlainCarry.rows b s) pad)
  fun x c => t c x

theorem makeAt_eq (reserve : Nat) (pad : Pad) (b : Bytes) (s : Spec) (fit : depth (GoldMix.width reserve s) ≤ 30)
    (i : Nat) (hi : i < 2^(depth (GoldMix.width reserve s)+2)) :
    makeAt reserve pad b s i = GoldMixHonest.helpers (GoldMix.width reserve s) (traceAt reserve pad b s) i := by
  have axes (a : GoldRate.Axis) :
      select (columns reserve pad b s .x) (columns reserve pad b s .y) (columns reserve pad b s .z) a = columns reserve pad b s a := by
    cases a <;> rfl
  simp only [makeAt,axes,GoldMixHonest.helpers]
  congr 1
  · funext a
    simp only [columns,atRow_eq,pad_eq]
    exact extended _ fit hi
  · funext a j
    simp only [columns,Array.getElem?_ofFn,dif_pos j.isLt,Option.getD_some,sums_eq,pad_eq]
    exact extended _ fit hi

@[macro_inline] def make (b : Bytes) (s : Spec) := makeAt 0 (fun _ _ => 0) b s

theorem make_eq {P : Record.Plan} (d : GoldPlain.Data P) (sel : NativeProjection.Selection)
    (u : LinkedComplete.Field sel) (away : u^(GoldRequest.schedule P 0 sel).n ≠ 1)
    (i : Nat) (hi : i < 2^(depth (GoldPlainEarly.width P)+2)) :
    make d.bytes (d.spec sel u) i =
      GoldMixHonest.helpers (GoldPlainEarly.width P) (GoldPlainEarly.trace d sel u away) i := by
  have fit := Nat.le_trans (GoldPlainEarly.depths (GoldPlainEarly.room d sel u)).2
    (by decide : 18 ≤ 30)
  exact makeAt_eq 0 (fun _ _ => 0) d.bytes _ fit i hi

def mixedAt (reserve : Nat) (mask : Nat → E) (s : Spec) (ws : List E) (bits : Nat → GoldTables.First)
    (helpers : Nat → GoldTables.Last) : Array E :=
  let w := GoldMix.width reserve s
  let cache := GoldSelectors.cache w s
  let tables := GoldCompress.build w s ws
  Array.ofFn fun i : Fin (2^(depth w+2)) =>
    let j := GoldMerkle.rotate (depth w) i.val
    GoldMix.cachedMix w s ws cache tables i.val (GoldMerkle.point w i.val)
      (bits i.val) (helpers i.val) (bits j) (helpers j) (mask i.val)

private theorem generator (w : Nat) :
    GoldFri.generator (depth w + 1) = EarlyGeometry.outer GoldMerkle.enc w := by
  rw [GoldFri.generator,Goldilocks.radix,GoldCubic.embed_pow,
    show 31 - (depth w + 1) = 30 - depth w by omega]
  rfl

theorem mixedAt_eq (reserve : Nat) {mask : Nat → E} {M : E → E} {s : Spec} {t : Trace} {bits : Nat → GoldTables.First}
    {helpers : Nat → GoldTables.Last} (ws : List E) (room : GoldMix.width reserve s < 2^18)
    (first : ∀ i, i < 2^(depth (GoldMix.width reserve s)+2) →
      bits i = GoldMixHonest.bits (GoldMix.width reserve s) t i)
    (last : ∀ i, i < 2^(depth (GoldMix.width reserve s)+2) →
      helpers i = GoldMixHonest.helpers (GoldMix.width reserve s) t i)
    (masked : ∀ i, i < 2^(depth (GoldMix.width reserve s)+2) →
      mask i = GoldMixHonest.mask (GoldMix.width reserve s) M i) :
    mixedAt reserve mask s ws bits helpers = FriVector.earlyTable (2^depth (GoldMix.width reserve s))
      (GoldMixHonest.vectorAt reserve s ws t M) := by
  have fit : depth (GoldMix.width reserve s) ≤ 30 := (EarlyGeometry.fits _).mpr (by omega)
  rw [mixedAt,FriVector.earlyTable,Nat.log2_two_pow,FriVector.tabulate,generator]
  apply congrArg Array.ofFn
  funext i
  have live : GoldMerkle.rotate (depth (GoldMix.width reserve s)) i.val <
      2^(depth (GoldMix.width reserve s)+2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [first i.val i.isLt,last i.val i.isLt,first _ live,last _ live,masked _ i.isLt]
  exact GoldMixHonest.equationAt reserve s ws t M i.val fit i.isLt

def mixed := mixedAt 0 (fun _ => 0)

theorem mixed_eq {s : Spec} {t : Trace} {bits : Nat → GoldTables.First}
    {helpers : Nat → GoldTables.Last} (ws : List E) (room : GoldMix.width 0 s < 2^18)
    (first : ∀ i, i < 2^(depth (GoldMix.width 0 s)+2) →
      bits i = GoldMixHonest.bits (GoldMix.width 0 s) t i)
    (last : ∀ i, i < 2^(depth (GoldMix.width 0 s)+2) →
      helpers i = GoldMixHonest.helpers (GoldMix.width 0 s) t i) :
    mixed s ws bits helpers = FriVector.earlyTable (2^depth (GoldMix.width 0 s))
      (GoldMixHonest.vectorAt 0 s ws t (fun _ => 0)) :=
  mixedAt_eq 0 ws room first last (fun _ _ => rfl)

#print axioms makeAt_eq
#print axioms mixedAt_eq
#print axioms make_eq
#print axioms mixed_eq
end No.GoldPlainHelpers

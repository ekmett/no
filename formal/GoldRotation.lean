import GoldPaths
import GoldRotatedHistory
import ReserveRetry

/- The padded profile has a second coset and nine more columns.
   Its first eight early columns still use one common root. -/
namespace No.GoldRotation
open GoldPaths LinkedTrial LinkedRetry Encoding
open GoldRequest (active spares schedule)
open GoldTrial (rows)
open NativeProjection (size)
open GoldRotatedLate (Result)

variable {hash : NativeFri.Suite} {fuel : Nat} {raw compiled pin nonce : Bytes}
  {P : Record.Plan} {nbytes nrows : Nat} {packet : GoldLate.Packet} {res : Result}

abbrev used (P : Record.Plan) := active P + 2049

theorem row_count (P : Record.Plan) :
    rows P (spares P) = size (used P) := by
  rw [show rows P (spares P) = active P + spares P from (GoldRequest.spares_spec P).2]
  have := (GoldRequest.spares_spec P).1
  unfold spares at *
  unfold used
  omega

structure Geometry (P : Record.Plan) (r : Result) : Prop where
  shape : Shape P (spares P) r.late
  nz : r.scale ≠ 0
  extra : ∀ x ∈ Combined.domain (GoldPaths.pairs (rows P (spares P)) r.late),
      x ≠ r.late.transcript.outside / r.scale

theorem geometry
    (ok : GoldRotatedLate.verify hash fuel raw compiled pin nonce (active P) (spares P)
      nbytes nrows packet P = some res) : Geometry P res := by
  obtain ⟨len,_,cap,_⟩ := GoldRotatedLate.sources ok
  obtain ⟨draws,nz,off,nonzero,point,gen,rotation⟩ := GoldRotatedLate.parameters ok
  rw [len] at off point
  rw [rotation] at point
  have coset := TwoCoset.geometry res.late.sel _ cap nz off point
  have header := GoldRotatedLate.header_size ok
  rw [len] at header
  obtain ⟨_,small,rate,rounds⟩ := LinkedComplete.dimensions _ cap
  have half : 2^(res.late.transcript.header.size.log2-1) = 2*rows P (spares P) := by
    rw [header,rounds,row_count]
    exact rate
  have bound : size (active P + spares P) ≤ 2^15 := by
    change rows P (spares P) ≤ _
    rw [row_count]
    exact cap
  refine ⟨⟨?_,?_,?_,nz,?_,?_,⟨point.1.1,?_,?_⟩,?_⟩,nonzero,?_⟩
  · rw [row_count,header,Nat.mul_div_cancel_left _ (by decide)]
  · rw [GoldPaths.pairs,Coset.length,half]
  · rw [row_count,gen,← rate]
    exact PrimeField.checked_radix _ small
  · rw [GoldPaths.pairs,row_count,gen]
    exact coset.domain
  · apply CheckedPaths.sampled
    · rw [starts,List.length_map,draws]
    intro x hx
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hx
    have lt : i < 2*rows P (spares P) := by
      rw [← half]; exact CheckedPaths.picked_lt _ _ _ hit
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩
  · rw [row_count]
    exact coset.away
  · rw [GoldPaths.pairs,row_count,gen]
    exact fun x h => (coset.outside x h).1
  · have low := (LinkedComplete.dimensions _ bound).2.1
    unfold LinkedComplete.rounds at low
    omega
  · rw [GoldPaths.pairs,row_count,gen,rotation]
    exact fun x h => (coset.outside x h).2

abbrev reserveMode := GoldSample.Mode.masked GoldProtocol.Mode.padded.r
abbrev experiment (P : Record.Plan) (first : GoldSample.First GoldCubic.E) :=
  ReserveTrial.experiment (Ω:=Unit) GoldMerkle.enc reserveMode P (spares P) first GoldRate.N 177

noncomputable def table (P : Record.Plan) (first : GoldSample.First GoldCubic.E)
    (hist : MerklePrefix.History) (nonce : Bytes) (packet : GoldLate.Packet) (res : Result)
    (geo : Geometry P res) :
    Late (experiment P first) (rows P (spares P)) res.late.sel := by
  have room := Nat.le_of_eq (GoldRequest.spares_spec P).2.symm
  have layout := GoldRequest.schedule_spec P (spares P) res.late.sel room geo.shape.small
  exact {
    sched := schedule P (spares P) res.late.sel
    aux := ReserveTrial.Aux.mk (GoldRequest.firstRoot P (spares P) res.late.sel)
      res.scale (GoldRotatedLate.rotated hist nonce packet res)
    ready := ⟨geo.nz,(GoldRequest.scalar_layout P res.late.sel).2⟩
    size := layout.2.2.1
    valid := layout.1
    reserve := (GoldRequest.lengths P (spares P) res.late.sel room).2
    order := layout.2.1
    pairs := GoldPaths.pairs (rows P (spares P)) res.late
    arity := Coset.length ..
    dom := geo.shape.domain
    depth := res.late.transcript.header.size.log2-1
    radix := geo.shape.radix
    mask := GoldRotatedLate.mask hist nonce packet res
    table := GoldRotatedLate.rows hist nonce packet res }

variable {p : Parameters} {log : History p} {hist : MerklePrefix.History}

def Calls (hash : NativeFri.Suite) (fuel : Nat) (log : History p)
    (hist : MerklePrefix.History) (nonce : Bytes) (P : Record.Plan) (raw compiled pin : Bytes)
    (packet : GoldLate.Packet) (res : Result) :=
  let t := res.late.transcript
  let mask := GoldRotatedLate.mask hist nonce packet res
  let row := GoldRotatedLate.rows hist nonce packet res
  let U := GoldRotatedLate.rotated hist nonce packet res
  let cols := ScaledMix.columns p.late (spares P) t.outside res.scale row U t.claimAt res.values
  ∀ digest w c,
    GoldRotatedLate.binding hash raw compiled pin (active P) (spares P) (GoldRequest.scalarBytes P)
      packet = some digest →
    GoldRotatedLate.extraWeights hash fuel res.late.sel.field
      (GoldRotatedLate.message digest t.outside res.scale t.claim res.values) = some w →
    GoldLate.quotientWeight hash fuel t = some c →
    GoldIssued.Calls log .late (GoldPaths.pairs p.late res.late) t.g t.shift mask
      (cols.zip (c :: (t.weights ++ GoldRotatedLate.coefficients w)))
      (NativeMerkle.transcript res.late.sel.passed hist t) (starts res.late)

theorem checked (proper : NativeMerkle.Proper hash) (safe : MerklePrefix.Safe hist)
    (ok : GoldRotatedLate.verify hash fuel raw compiled pin nonce (active P) (spares P)
      (GoldRequest.scalarBytes P) (2^GoldProtocol.depth P .padded) packet P = some res)
    (logged : GoldRotatedLate.Logged proper hist nonce packet res)
    (same : p.late = rows P (spares P))
    (calls : Calls hash fuel log hist nonce P raw compiled pin packet res) :
    let t := res.late.transcript
    LinkedRetry.Checked log .late (GoldPaths.pairs p.late res.late)
      (GoldRotatedLate.mask hist nonce packet res)
      (ScaledMix.columns p.late (spares P) t.outside res.scale
        (GoldRotatedLate.rows hist nonce packet res) (GoldRotatedLate.rotated hist nonce packet res)
        t.claimAt res.values) := by
  have geo := (geometry ok).shape
  obtain ⟨_,digest,w,c,bind,extra,_,weight,ws,cols,weights,rate,pass⟩ :=
    GoldRotatedLate.verify_paths_of_logged ok proper safe logged
  have len := geo.height.trans same.symm
  rw [len] at cols rate
  obtain rfl := List.zip_of_prod cols weights
  exact geo.checked same cols rate pass (calls _ _ _ bind extra weight)

#print axioms row_count
#print axioms geometry
#print axioms checked
end No.GoldRotation

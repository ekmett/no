import LinkedComplete
import GoldIssued
import GoldVerifier
import GoldLateHistory

/- The challenge log covers the particular tables, layers, weights and
   path sequences read from the two proofs. The coverage relation
   contains only the reads at those inputs. -/
namespace No.GoldPaths
open Encoding LinkedRetry LinkedTrial
open GoldMerkle (enc)
open GoldCubic (E embed)
open GoldTables (Prefixes Roots Packet)
open NativeProjection (Selection)

variable {p : Parameters} {log : History p} {hash : NativeFri.Suite}
  {hist : MerklePrefix.History}

-- The prior oracle reads only the original eight columns. It does not
-- depend on a helper, a mask, a late field or a chosen outside point.
noncomputable def first (w : Nat) (fit : EarlyGeometry.depth w ≤ 30)
    (pre : Prefixes) (r : Roots) : GoldSample.First E :=
  fun i x => embed (GoldTables.fixed r.saltNonce .bits GoldMerkle.early w fit pre.first r.first x i)

def EarlyCalls (hash : NativeFri.Suite) (log : History p) (pre : Prefixes)
    (r : Roots) (pkt : Packet) (ctx : Bytes) (reserve : Nat) (st : GoldMix.Spec) :=
  let w := GoldMix.width reserve st
  ∀ fit : EarlyGeometry.depth w ≤ 30, ∀ ws, GoldMix.weights hash.b3 ctx r = some ws →
    GoldIssued.Calls log .early (EarlyGeometry.pairs enc w) (EarlyGeometry.outer enc w) GoldFri.shift
      (GoldTables.maskAt w fit pre r) ((GoldMix.terms w st (GoldMix.committed w fit pre r)).zip ws)
      (GoldFri.transcript pre.folds pkt.fri.terminal pkt.fri.commitments
        (EarlyGeometry.outer enc w) GoldFri.shift) (pkt.fri.draws.map (GoldMerkle.point w))

variable {pre : Prefixes} {r : Roots} {pkt : Packet} {ctx opening : Bytes}
  {reserve : Nat} {st : GoldMix.Spec}

theorem early (proper : NativeMerkle.Proper hash) (safe : MerklePrefix.Safe hist)
    (logged : GoldTables.Logged r pre hist pkt)
    (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt)
    (calls : EarlyCalls hash log pre r pkt ctx reserve st)
    (fit : EarlyGeometry.depth (GoldMix.width reserve st) ≤ 30)
    (height : p.early = 2^EarlyGeometry.depth (GoldMix.width reserve st)) :
    GoldRetry.EarlyFor enc (.masked reserve) st.bytes log
      (first (GoldMix.width reserve st) fit pre r) st 177 := by
  let w := GoldMix.width reserve st
  obtain ⟨_,ws,draws,_,layout,rate,support,pass⟩ := GoldMix.checked proper safe logged read
  have checked := GoldIssued.checked (p:=p) (i:=.early) (n:=2^EarlyGeometry.depth w) (EarlyGeometry.odd enc)
    (EarlyGeometry.shift_nonzero enc) (EarlyGeometry.half enc w fit)
    (EarlyGeometry.domain enc w fit).size height layout rate support pass (calls fit ws draws)
  rw [GoldMix.committed,GoldMix.table_eq] at checked
  exact ⟨_,_,GoldTables.maskAt w fit pre r,GoldRate.columns,GoldRate.rules,
    GoldRate.complete.1,GoldRate.complete.2,(GoldRate.sizes reserve).2.2.1,checked⟩

section Late
open NativeProjection (size depth)
open GoldRequest (active schedule)
open GoldTrial (rows)
variable {P : Record.Plan} {h fuel : Nat} {raw compiled pin : Bytes}
  {packet : GoldLate.Packet} {res : GoldLate.Result}

def pairs (n : Nat) (res : GoldLate.Result) :=
  let t := res.transcript
  Coset.points (2*n) t.g t.shift

def starts (res : GoldLate.Result) :=
  let t := res.transcript
  t.ids.map fun i => t.shift*t.g^i

-- Record the actual sixteen challenge replies, with the separate
-- quotient draw first. Repeated query indices retain multiplicity.
def LateCalls (hash : NativeFri.Suite) (fuel : Nat) (log : History p)
    (hist : MerklePrefix.History) (packet : GoldLate.Packet) (res : GoldLate.Result) :=
  let t := res.transcript
  let row := GoldLate.rows hist packet res
  let mask := GoldLate.mask hist packet res
  let cols := MaskedMix.columns p.late t.outside row t.claimAt
  ∀ c, GoldLate.quotientWeight hash fuel t = some c →
    GoldIssued.Calls log .late (pairs p.late res) t.g t.shift mask (cols.zip (c::t.weights))
      (NativeMerkle.transcript res.sel.passed hist t) (starts res)

structure Shape (P : Record.Plan) (h : Nat) (res : GoldLate.Result) : Prop where
  height : res.transcript.header.size/4 = rows P h
  radix : (pairs (rows P h) res).length = 2^(res.transcript.header.size.log2-1)
  degree : res.transcript.g^(2*rows P h) = -1
  nonzero : res.transcript.shift ≠ 0
  domain : Extraction.Domain (rows P h) (Combined.domain (pairs (rows P h) res))
  supported : starts res ∈ Sampling.draws (pairs (rows P h) res) 512
  outside : res.transcript.outside ≠ 0 ∧ res.transcript.outside^(rows P h) ≠ 1 ∧
    ∀ x ∈ Combined.domain (pairs (rows P h) res), x ≠ res.transcript.outside
  small : depth (active P+h) ≤ 127

variable {nbytes : Nat}

theorem shape
    (ok : GoldLate.verify hash fuel raw compiled pin (active P) h nbytes packet = some res) :
    Shape P h res := by
  obtain ⟨_,_,_,table,_,derived⟩ := GoldLate.sources ok
  obtain ⟨_,head,_⟩ := NativeFri.sources derived
  have high := (NativeFri.parse_size head).2.1
  have header : res.transcript.header.size = 4*rows P h := GoldLate.header_size ok
  have len : res.transcript.header.size/4 = rows P h := by omega
  obtain ⟨_,_,half,cert,nz,off⟩ := NativeFri.derived_domain derived
  obtain ⟨draws,up,away,diff⟩ := GoldLate.parameters ok
  rw [len] at half cert off away
  have cap : size (active P+h) ≤ 2^15 := by change rows P h ≤ _; omega
  obtain ⟨power,small,rate,_⟩ := LinkedComplete.dimensions (active P+h) cap
  change 2^(depth (active P+h)+2) = 2*rows P h at rate
  refine ⟨len,by rw [pairs,Coset.length,half],cert,nz,?_,?_,⟨up,away,?_⟩,?_⟩
  · have dom := Coset.extension (k:=depth (active P+h)) (PrimeField.checked_odd res.sel.passed)
      (by rw [rate]; exact cert : res.transcript.g^(2^(depth (active P+h)+2)) = -1) nz
      (by rw [rate,show 2*(2*rows P h) = 4*rows P h by omega]; exact off)
    rw [← power,rate] at dom
    exact dom
  · apply CheckedPaths.sampled
    · rw [starts,List.length_map,draws]
    intro x hx
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hx
    have lt : i < 2*rows P h := by rw [← half]; exact CheckedPaths.picked_lt _ _ _ hit
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩
  · rw [pairs,← Coset.opposite _ cert]
    rintro x mem rfl
    rw [header,show 4*rows P h = 2*(2*rows P h) by omega] at diff
    exact diff (Coset.constant_power _ cert _ mem)
  · unfold LinkedComplete.rounds at small
    omega

theorem Shape.checked (geo : Shape P h res) (same : p.late = rows P h)
    {mask : Batch.Col (FieldOf res.sel)} {ws : List (Batch.Col (FieldOf res.sel) × FieldOf res.sel)}
    {cols : List (Batch.Col (FieldOf res.sel))} {f : Sampling.Transcript (FieldOf res.sel)}
    (layout : ws.map Prod.fst = cols) (rate : Sampling.bound f = 2*p.late-1)
    (pass : ∀ i ∈ res.transcript.ids, Combined.Checked f (Batch.sum mask ws)
      (res.transcript.shift*res.transcript.g^i))
    (calls : GoldIssued.Calls log .late (pairs p.late res) res.transcript.g
      res.transcript.shift mask ws f (starts res)) :
    Checked log .late (pairs p.late res) mask cols := by
  have cert : res.transcript.g^(2*p.late) = -1 := same.symm ▸ geo.degree
  refine GoldIssued.checked (i:=.late) (n:=p.late) (PrimeField.checked_odd res.sel.passed)
    geo.nonzero cert (same.symm ▸ geo.domain.size) rfl layout rate ?_ ?_ calls
  · rw [same]
    exact geo.supported
  · intro x mem
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
    exact pass i hit

theorem late (proper : NativeMerkle.Proper hash) (safe : MerklePrefix.Safe hist)
    (ok : GoldLate.verify hash fuel raw compiled pin (active P) h nbytes packet = some res)
    (logged : GoldLate.Logged proper hist packet res)
    (same : p.late = rows P h) (calls : LateCalls hash fuel log hist packet res) :
    let t := res.transcript
    Checked log .late (pairs p.late res) (GoldLate.mask hist packet res)
      (MaskedMix.columns p.late t.outside (GoldLate.rows hist packet res) t.claimAt) := by
  have geo := shape ok
  obtain ⟨_,c,ws,weight,cols,weights,rate,pass⟩ :=
    GoldLate.verify_paths_of_logged ok proper safe logged
  have len := geo.height.trans same.symm
  rw [len] at cols rate
  obtain rfl := List.zip_of_prod cols weights
  exact geo.checked same cols rate pass (calls _ weight)

end Late
#print axioms shape
#print axioms early
#print axioms late
end No.GoldPaths

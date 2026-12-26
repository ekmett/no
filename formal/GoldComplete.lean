import GoldRun
import NativeHeader

/- Conditional on successful prime selection, arbitrary honest reserve
   bytes give a single decoded record before either set of challenges.
   Both strategies construct their current layer before a fold draw. -/
namespace No.GoldComplete
open Record RetainedRecord PaddingMask PrimeField NativeProjection
open LinkedComplete (rounds generator)
open GoldSample (Mode)
open MaskedSound (layout)

abbrev Late (sel : Selection) := Residue sel.field

def active (P : Plan) := (Residual.active (layout P).residuals).length

-- Public order is active rows, reserve, alignment. Neither request
-- points nor challenge values are needed to set up this schedule.
def schedule (P : Plan) (h : Nat) (sel : Selection) : Schedule (Late sel) :=
  let r := roots sel (active P + h)
  let xs := r.take (active P)
  let tail := r.drop (active P)
  let labels : List (Late sel × Late sel) := MaskedWire.selectors (layout P)
  ⟨xs,tail.take h,tail.drop h,fun z => labels[xs.idxOf z]?.getD (0,0),[],[]⟩

variable {P : Plan} {h : Nat}

theorem scheduled (sel : Selection) (space : active P + h ≤ 2^15) :
    let s := schedule P h sel
    s.n = size (active P+h) ∧ s.roots = roots sel (active P+h) ∧
    s.Valid ∧ s.reserve.length = h ∧
      s.active.map s.selectors = MaskedWire.selectors (layout P) := by
  intro s
  let k := active P+h
  let rs := roots sel k
  obtain ⟨fits,cap⟩ := FriSize.padded_to (k:=15) (by decide) k space
  have root : Extraction.Roots (size k) rs := by
    obtain ⟨power,short,_⟩ := LinkedComplete.dimensions k cap
    unfold rs roots
    rw [power]
    exact Coset.trace_roots (checked_odd sel.passed)
      (checked_radix sel.passed (by unfold rounds at short; omega))
  have len : s.active.length = active P := by
    change (rs.take (active P)).length = _
    rw [List.length_take,root.length,Nat.min_eq_left (by unfold k at *; omega)]
  have count : s.reserve.length = h := by
    change ((rs.drop (active P)).take h).length = _
    rw [List.length_take,List.length_drop,root.length,Nat.min_eq_left (by unfold k at *; omega)]
  have ns : s.n = size k := by
    rw [Schedule.n,len,count]; rfl
  have all : s.roots = rs := by
    simp only [s,schedule,Schedule.roots,List.append_assoc,List.take_append_drop]; rfl
  have valid : s.Valid := by
    refine ⟨?_,by simp [s,schedule],by simp [s,schedule]⟩
    rwa [ns,all]
  have nd := (List.nodup_append.mp (List.nodup_append.mp valid.domain.distinct).1).1
  refine ⟨ns,all,valid,count,?_⟩
  apply List.ext_getElem (by rw [List.length_map,len,MaskedWire.selectors,List.length_map]; rfl)
  intro i hi hj
  rw [List.getElem_map]
  rw [List.length_map] at hi
  let labels : List (Late sel × Late sel) := MaskedWire.selectors (layout P)
  change labels[s.active.idxOf s.active[i]]?.getD (0,0) = _
  have same := PublicMatrix.position nd (List.getElem?_eq_getElem hi)
  rw [same,List.getElem?_eq_getElem hj]; rfl

def pairs (sel : Selection) (k : Nat) (z : Late sel) :=
  Coset.points (2*size k) (generator sel k) z

theorem geometry (sel : Selection) {k : Nat} (space : k ≤ 2^15) :
    ∃ z : Late sel, NativeFri.cosetShift sel.field (4*size k) = some z ∧
      Extraction.Domain (size k) (Combined.domain (pairs sel k z)) ∧
      ∀ u : Late sel, u^(4*size k) ≠ z^(4*size k) →
        ∀ x ∈ Combined.domain (pairs sel k z), x ≠ u := by
  have cap := (FriSize.padded_to (k:=15) (by decide) _ space).2
  have lo : 2 ≤ size k := Nat.le_max_left _ _
  obtain ⟨z,shift⟩ := NativeHeader.shift_exists sel (d:=4*size k) (by omega) (by omega)
  obtain ⟨nz,off⟩ := LinkedComplete.shifted cap shift
  obtain ⟨shape,small,rate,_⟩ := LinkedComplete.dimensions k cap
  have cert : generator sel k ^ (2*size k) = -1 := by
    rw [← rate]; exact checked_radix sel.passed small
  refine ⟨z,shift,?_,?_⟩
  · have h := Coset.extension (k:=depth k) (checked_odd sel.passed)
      (by rw [show 2^(depth k+2) = 2*size k from rate]; exact cert :
        generator sel k ^ (2^(depth k+2)) = -1) nz (by
        rw [show 2^(depth k+2) = 2*size k from rate,show 2*(2*size k)=4*size k by omega]
        exact off)
    rw [← shape,show 2^(depth k+2) = 2*size k from rate] at h
    exact h
  · rw [pairs,← Coset.opposite z cert]
    rintro u away x mem rfl
    rw [show 4*size k = 2*(2*size k) by omega] at away
    exact away (Coset.constant_power z cert x mem)

-- Degree and the 16-column order are derived from the scheduled trace
-- and the public claims, before choosing any fold challenges.
theorem late {sel : Selection} {s : Schedule (Late sel)}
    {k : Nat} {z u : Late sel} (space : k ≤ 2^15) (ns : s.n = size k)
    (dom : Extraction.Domain (size k) (Combined.domain (pairs sel k z)))
    (outside : ∀ x ∈ Combined.domain (pairs sel k z), x ≠ u)
    (valid : s.Valid) (data : Schedule.Data (Late sel)) (c : s.Coins)
    (rows : Air.Valid (s.roots.map (s.extend data c)))
    (M : Batch.Col (Late sel)) (mask : Polynomial.Degree (2*s.n-1) M)
    (claim : Extraction.Slot → Late sel) (matchClaim : claim = HonestFri.claims (s.extend data c) u)
    (ws : List (Late sel)) (len : ws.length = 16) :
    EarlyComplete.Ready (rounds k) (pairs sel k z)
      (Batch.sum M ((MaskedMix.columns s.n u (s.extend data c) claim).zip ws)) := by
  subst claim
  rw [← ns] at dom
  have odd := checked_odd sel.passed
  have rate := (LinkedComplete.dimensions k
    (FriSize.padded_to (k:=15) (by decide) k space).2).2.2.1
  rw [← ns] at rate
  have deg : Air.TraceDegree (s.extend data c) s.n :=
    ⟨s.degree data c .x,s.degree data c .y,s.degree data c .z,
      s.degree data c .add,s.degree data c .mul⟩
  apply EarlyComplete.of_fits odd rate dom
  apply MaskedMix.honest mask deg valid.domain rows dom outside
  exact List.map_fst_zip (by rw [MaskedMix.width,len]; exact Nat.le_refl _)

-- Reserve-free late packets require the zero mask.
def lateMask {F : Type} [Zero F] (h : Nat) (M : Batch.Col F) : Batch.Col F :=
  if h = 0 then fun _ => 0 else M

variable {F : Type} [Lean.Grind.Field F]

-- The byte-bit padding is fixed before selection. The other columns
-- can be padded after the late reply is known.
def padding (first : Nat → Fin 8 → F) (rest : Nat → EarlyRows.Column Column → F)
    (i : Nat) : EarlyRows.Column Column → F
  | .bit j => first i j
  | j => rest i j

def Branches (e : Air.Encoding F Goldilocks.p) (mode : Mode)
    (x : PublicMatrix.Witness (layout P) h) (v : Nat → F)
    (first : GoldSample.First F) (pre : Nat → Fin 8 → F) (sel : Selection) :=
  let k := active P+h
  let s := schedule P h sel
  let cast := (encoding sel.field).cast
  ∃ z : Late sel, NativeFri.cosetShift sel.field (4*s.n) = some z ∧
    s.Valid ∧ s.active.map s.selectors = MaskedWire.selectors (layout P) ∧
    ∃ (count : s.reserve.length = h) (data : Schedule.Data (Late sel)),
      let c := PublicMatrix.coins x s cast count
      let trace := s.extend data c
      s.active.map (s.table data c) =
        (Residual.active (layout P).residuals).map (Wiring.gather (cast ∘ values x.record.words)) ∧
      Air.Valid (s.roots.map trace) ∧
      ∀ M : Batch.Col (Late sel), Polynomial.Degree (2*s.n-1) (lateMask h M) →
      ∀ u : Late sel, u ≠ 0 → u^s.n ≠ 1 → u^(4*s.n) ≠ z^(4*s.n) →
        let a := MaskedWire.respond s x.record cast c u
        let claim := Rows.claims cast (layout P) s.n s.active u a
        claim = HonestFri.claims trace u ∧
        GoldSound.Answers e (Compare.compile P) (CompareWidths.profile P) h v sel s u a ∧
        ∀ ws : List (Late sel), ws.length = 16 →
          EarlyComplete.Ready (rounds k) (pairs sel k z)
            (Batch.sum (lateMask h M) ((MaskedMix.columns s.n u trace claim).zip ws)) ∧
          ∀ rest, GoldSample.Prepared e mode (GoldSample.bytes P h) first (padding pre rest)
            (GoldSample.statement (Compare.compile P) (CompareWidths.profile P) h sel s u a)

/-- Conditional on obtaining a certified selection. The eight early
    columns precede selection, and the late trace precedes the outside
    draw. The late oracle and its mask are fixed before the weights.
    Only after the late statement are helper columns needed. -/
theorem complete (e : Air.Encoding F Goldilocks.p) (mode : Mode)
    {ins : List Nat} {reserve : Encoding.Bytes}
    (ok : Valid P) (yes : check P ins = true) (header : Encoding.Bytes)
    (len : reserve.length = 3*h*64) (pre : Nat → Fin 8 → F)
    (limit : GoldSample.bytes P h ≤ 2^20)
    (room : mode.width (GoldSample.bytes P h) < 2^30)
    (space : active P+h ≤ 2^15) :
    ∃ full xs x v first,
      Compare.expand P ins = some full ∧ prepare (Compare.compile P) full = some xs ∧
      let b := GoldOpening.pack P xs reserve
      GoldOpening.read (Compare.compile P) (CompareWidths.profile P) h header b = some x ∧
      x.record.inputs = full ∧ x.record.words = xs ∧
      GoldTrace.Reads e b v ∧ GoldTrace.Early e (GoldSample.bytes P h) v ∧
      first = GoldSample.inputs e mode b pre ∧ ∀ sel, Branches e mode x v first pre sel := by
  have small : 255*GoldSample.bytes P h < 2^28 := by omega
  obtain ⟨full,xs,x,v,expanded,ready,hit,inputs,words,bits,early,good⟩ :=
    GoldSound.honest e ok yes header len small
  refine ⟨full,xs,x,v,_,expanded,ready,hit,inputs,words,bits,early,rfl,?_⟩
  intro sel
  obtain ⟨ns,_,valid,count,order⟩ := scheduled sel space
  obtain ⟨z,shift,dom,outside⟩ := geometry sel space
  obtain ⟨data,rows,truth,replies⟩ := good sel _ valid order count
  unfold Branches
  intro k s cast
  refine ⟨z,by rwa [show s.n = size k from ns],valid,order,count,data,rows,truth,?_⟩
  intro M mask u _ away off a claim
  obtain ⟨other,answers,eq⟩ := replies u away
  have same : other = a :=
    (GoldSound.answers_iff (sel:=sel) hit bits small valid count away).mp answers
  subst other
  refine ⟨eq.symm,answers,?_⟩
  intro ws width
  rw [show s.n = size k from ns] at off
  exact ⟨late space ns dom (outside u off) valid data _ truth (lateMask h M) mask claim eq.symm ws width,
    fun rest => GoldSample.ready e hit (padding pre rest) limit room valid count away⟩

#print axioms scheduled
#print axioms geometry
#print axioms late
#print axioms complete
end No.GoldComplete

import ScaledMix
import TwoCoset
import ScalarOpening

/- Honest arithmetic and reserve openings for the 25-weight batch.
   The same three polynomials are used at u and on the scaled coset.
   Neither their coefficients nor the mixed mask depend on the weights. -/
namespace No.ScaledComplete
open PaddingMask Polynomial Batch Extraction Composition ScalarReserve
variable {F : Type} [Lean.Grind.Field F]
  {n h : Nat} {xs rs : List F} {u scale : F} {weights : List F}
  {t : F → Air.Row F} {R : Column → Col F} {M : Col F}

def weighted (n h : Nat) (u scale : F) (weights : List F) (t : F → Air.Row F)
    (R : Column → Col F) :=
  (ScaledMix.columns n h u scale t (fun j x => R j (scale*x))
    (HonestFri.claims t u) (fun j => R j u)).zip weights

theorem auxiliary {V : Col F} {z : F} (pos : 0 < h) (le : h ≤ n)
    (deg : Degree (h-1) V) (off : ∀ x ∈ xs, x ≠ z) :
    ∀ v ∈ ScaledMix.tests n h z V (V z), Fits xs (2*n-1) v := by
  simp only [ScaledMix.tests,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  refine ⟨?_,⟨_,((power n).mul deg).weaken (by omega),fun _ _ => rfl⟩,
    ⟨_,((power (2*n-h)).mul deg).weaken (by omega),fun _ _ => rfl⟩⟩
  obtain ⟨p,hp,eq⟩ := deg.split z
  refine ⟨p,hp.weaken (by omega),?_⟩
  intro x hx
  dsimp only
  rw [eq x]
  have := off x hx
  grind

theorem columns (geo : TwoCoset.Geometry n u scale xs)
    (deg : Air.TraceDegree t n) (roots : Roots n rs) (valid : Air.Valid (rs.map t))
    (pos : 0 < h) (le : h ≤ n) (low : ∀ j, Degree (h-1) (R j)) :
    ∀ v ∈ ScaledMix.columns n h u scale t (fun j x => R j (scale*x))
      (HonestFri.claims t u) (fun j => R j u), Fits xs (2*n-1) v := by
  intro v hv
  rcases List.mem_append.mp hv with first|rest
  · rcases List.mem_cons.mp first with rfl|parts
    · exact HonestFri.quotient_degree deg roots valid geo.domain
    obtain ⟨j,_,part⟩ := List.mem_flatMap.mp parts
    exact HonestFri.parts_degree deg geo.domain (fun x hx => (geo.outside x hx).1) j v part
  obtain ⟨j,_,part⟩ := List.mem_flatMap.mp rest
  have recover : scale * (u / scale) = u := by
    have := geo.nonzero
    grind
  have fit := auxiliary pos le (EarlyAgreement.rotate (low j) scale)
    (z := u/scale) (xs:=xs) (fun x hx => (geo.outside x hx).2)
  rw [recover] at fit
  exact fit v part

theorem payload (geo : TwoCoset.Geometry n u scale xs)
    (deg : Air.TraceDegree t n) (roots : Roots n rs) (valid : Air.Valid (rs.map t))
    (pos : 0 < h) (le : h ≤ n) (low : ∀ j, Degree (h-1) (R j))
    (width : weights.length = 25) :
    Fits xs (2*n-1) (sum (fun _ => 0) (weighted n h u scale weights t R)) := by
  apply HonestFri.mix_degree ⟨_,const _ 0,fun _ _ => rfl⟩
  rw [weighted,List.map_fst_zip (by simp [ScaledMix.width,width])]
  exact columns geo deg roots valid pos le low

-- The empty error set witnesses joint agreement at every prefix.
private theorem regular_mix {d r : Nat} {ws : List (Col F × F)}
    (base : Fits xs d M) (cols : ∀ v ∈ ws.map Prod.fst, Fits xs d v) :
    regular xs d r M ws := by
  induction ws generalizing M with
  | nil => trivial
  | cons pair ws ih =>
    obtain ⟨v,c⟩ := pair
    have exactFit {a : Col F} (ok : Fits xs d a) : FitsOn xs d (fun _ => False) a := by
      obtain ⟨p,deg,same⟩ := ok
      exact ⟨p,deg,fun x hx _ => same x hx⟩
    refine ⟨fun bad => bad.1 ⟨fun _ => False,?_,exactFit base,
      fun a ha => exactFit (cols a ha)⟩,?_⟩
    · rw [Distance.count_zero (by simp)]
      exact Nat.zero_le _
    obtain ⟨p,deg,same⟩ := cols v List.mem_cons_self
    exact ih (base.add ⟨_,deg.scale c,fun x hx => by rw [same x hx]⟩)
      (fun a ha => cols a (List.mem_cons_of_mem _ ha))

open Sampling

-- The exact degree bound at each layer rules out a lucky fold for
-- every challenge, even when successive challenges repeat.
private theorem chain (odd : (2:F) ≠ 0) (g shift : F) (bs : List F)
    {p : Col F} (deg : Degree (2^bs.length-1) p) :
    ∃ f : Transcript F, HonestFri.betas f = bs ∧ bound f = 2^bs.length-1 ∧
      values f = p ∧ Coset.avoids g shift f ∧ ∀ x, x ≠ 0 → accepts f x := by
  induction bs generalizing p g shift with
  | nil =>
    cases deg with
    | constant c => exact ⟨.constant c,rfl,rfl,rfl,trivial,fun _ _ => trivial⟩
  | cons b bs ih =>
    have pos := Nat.two_pow_pos bs.length
    have rate : 2^(b::bs).length-1 = 2*(2^bs.length-1)+1 := by
      rw [List.length_cons,Nat.pow_succ]; omega
    rw [rate] at deg
    obtain ⟨q,dq,eq⟩ := Fri.honest_fold odd deg b
    obtain ⟨f,betas,depth,rfl,avoids,ok⟩ := ih (g*g) (shift*shift) dq
    refine ⟨.step p b f,by rw [HonestFri.betas,betas],by rw [bound,depth,rate],rfl,
      ⟨?_,avoids⟩,fun x nz => ⟨eq x nz,ok _ (by grind)⟩⟩
    intro lucky
    apply lucky.2
    refine ⟨p,by rw [depth]; exact deg,?_,fun _ _ _ => by simp [Proximity.differs]⟩
    rw [Distance.count_zero (by simp [Proximity.differs])]
    exact Nat.zero_le _

variable {g shift : F} {bs : List F}

-- Keep both challenge lists in the conclusion. In particular, passing
-- every path does not require finding a favorable sequence of weights.
structure Accepted (M : Col F) (n : Nat) (pairs : List F)
    (ws : List (Col F × F)) (bs : List F) : Prop where
  regular : Batch.regular (Combined.domain pairs) (2*n-1) (lost n) M ws
  folds : ∃ f, HonestFri.betas f = bs ∧ bound f = 2*n-1 ∧
    Proximity.Clean pairs f (pairs.length/6) ∧
    ∀ x ∈ pairs, Combined.Checked f (sum M ws) x

theorem honest (odd : (2:F) ≠ 0) (cert : g^(2*n) = -1) (nz : shift ≠ 0)
    (geo : TwoCoset.Geometry n u scale (CausalFri.extension n g shift))
    (deg : Air.TraceDegree t n) (roots : Roots n rs) (valid : Air.Valid (rs.map t))
    (pos : 0 < h) (le : h ≤ n) (low : ∀ j, Degree (h-1) (R j))
    (mask : Fits (CausalFri.extension n g shift) (2*n-1) M)
    (width : weights.length = 25) (rate : 2^bs.length = 2*n) :
    Accepted M n (Coset.points (2*n) g shift) (weighted n h u scale weights t R) bs := by
  have cols : ∀ v ∈ (weighted n h u scale weights t R).map Prod.fst,
      Fits (CausalFri.extension n g shift) (2*n-1) v := by
    rw [weighted,List.map_fst_zip (by simp [ScaledMix.width,width])]
    exact columns geo deg roots valid pos le low
  refine ⟨regular_mix mask cols,?_⟩
  obtain ⟨p,degree,agree⟩ := HonestFri.mix_degree mask cols
  obtain ⟨f,challenges,depth,rfl,avoids,all⟩ :=
    chain odd g shift bs (p:=p) (by rw [rate]; exact degree)
  rw [rate] at depth
  have size := geo.domain.size
  have len : bound f+1 = 2*n := by omega
  have clean := Coset.clean odd (t:=f) (by rw [len]; exact cert) nz avoids
  rw [len] at clean
  refine ⟨f,challenges,depth,by rw [Coset.length]; exact clean,?_⟩
  intro x hx
  have first : x ∈ CausalFri.extension n g shift := List.mem_append_left _ hx
  have second : -x ∈ CausalFri.extension n g shift :=
    List.mem_append_right _ (List.mem_map_of_mem hx)
  exact ⟨all x (geo.domain.nonzero x first),agree x first,agree (-x) second⟩

theorem Accepted.heavy {pairs : List F} (nonempty : 0 < pairs.length)
    (width : weights.length = 25)
    (yes : Accepted M n pairs (weighted n h u scale weights t R) bs) :
    ScaledMix.Heavy M n h pairs u scale t (fun j x => R j (scale*x))
      (HonestFri.claims t u) (fun j => R j u) := by
  obtain ⟨f,_,depth,clean,checks⟩ := yes.folds
  refine ⟨_,f,fun _ => true,?_,depth,yes.regular,clean,fun x hx _ => checks x hx,?_⟩
  · exact List.map_fst_zip (by simp [ScaledMix.width,width])
  rw [draw_count,List.filter_eq_self.mpr (by simp)]
  simpa using Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2^134)
    (Nat.pow_pos (n:=512) nonempty)

variable [DecidableEq F] {s : Schedule F} {b : F}

-- Removing the public product recovers the ordinary seed-only row,
-- including the two unchanged selectors, even on a trace root.
theorem reduced (data : Schedule.Data F) (b : F) (key : Column → F) (d : s.Coins)
    (factor : ∀ j x, noise s d j x = ReserveFactor.Z s x * R j x) (u : F) :
    ScaledMix.reduced s u (HonestFri.claims (wires s data b key d) u) (fun j => R j u) =
      HonestFri.claims (s.extend data (seed s b key)) u := by
  have eq := difference s data b key d u
  simp only [factor] at eq
  funext j
  change _ = column (s.extend data (seed s b key)) j u
  cases j <;> simp only [column,← eq,subtract,ScaledMix.reduced,ScaledMix.adjust,
    HonestFri.claims,Lean.Grind.Semiring.mul_zero] <;> grind

-- Choose the trace data before either reserve draw. All choices below
-- share those data, including every alternative outside point.
theorem prepare {p : Rows} {q : Nat} (e : Air.Encoding F q) (r : Rows.Witness p)
    (valid : s.Valid) (order : s.active.map s.selectors = MaskedWire.selectors p)
    (checked : Record.check p.plan r.inputs = true) :
    ∃ data : Schedule.Data F, ∀ b key (d : s.Coins),
      let t := wires s data b key d
      Air.TraceDegree t s.n ∧ Air.Valid (s.roots.map t) ∧
      ∀ u, u^s.n ≠ 1 → HonestFri.claims (s.extend data (seed s b key)) u =
        Rows.claims e.cast p s.n s.active u (MaskedWire.respond s r e.cast (seed s b key) u) := by
  obtain ⟨data,bridge⟩ := MaskedWire.bridge s valid order r e
  refine ⟨data,?_⟩
  intro b key d t
  let c := total s b key d
  have degree := s.degree data c
  refine ⟨⟨degree .x,degree .y,degree .z,degree .add,degree .mul⟩,?_,
    fun u away => (funext ((bridge _).2.2.2 u away)).symm⟩
  apply (s.constraints valid data c).mpr
  intro x hx
  rw [← s.real_row valid data c hx]
  have ok := r.active e checked
  rw [← (bridge c).1] at ok
  exact ok _ (List.mem_map_of_mem hx)

-- One checked prior, one trace and one triple of auxiliary oracles.
-- The reply is also the result of evaluating the actual byte request.
theorem complete {P : Record.Plan} {c : RetainedRecord.Profile P}
    {header bytes : Encoding.Bytes} {x : PublicMatrix.Witness (.retained P c) 1}
    {q : Nat} (e : Air.Encoding F q) (odd : (2:F) ≠ 0)
    (read : GoldOpening.read P c 1 header bytes = some x)
    (checked : Record.check P x.record.inputs = true) (valid : s.Valid)
    (order : s.active.map s.selectors = MaskedWire.selectors (.retained P c))
    (hit : b ∈ s.reserve) :
    let key := ScalarOpening.key x e.cast
    ∃ data : Schedule.Data F, ∀ d : s.Coins, ∃ R : Column → Col F,
      (∀ j, Degree (s.reserve.length-1) (R j)) ∧
      (∀ j y, noise s d j y = ReserveFactor.Z s y * R j y) ∧
      ∀ (g shift scale u : F) (M : Col F) (weights bs : List F),
        g^(2*s.n) = -1 → shift ≠ 0 →
        TwoCoset.Geometry s.n u scale (CausalFri.extension s.n g shift) →
        Fits (CausalFri.extension s.n g shift) (2*s.n-1) M →
        weights.length = 25 → 2^bs.length = 2*s.n →
        let t := wires s data b key d
        let a := MaskedWire.respond s x.record e.cast (seed s b key) u
        let pairs := Coset.points (2*s.n) g shift
        Accepted M s.n pairs (weighted s.n s.reserve.length u scale weights t R) bs ∧
        ScaledMix.Heavy M s.n s.reserve.length pairs u scale t (fun j y => R j (scale*y))
          (HonestFri.claims t u) (fun j => R j u) ∧
        ScaledMix.reduced s u (HonestFri.claims t u) (fun j => R j u) =
          Rows.claims e.cast (.retained P c) s.n s.active u a ∧
        ∀ j, WireOpening.linear e.cast (ScalarOpening.request P c s b e.cast u j) bytes =
          a.get (MaskedAD.slot j) := by
  intro key
  obtain ⟨data,ready⟩ := prepare e x.record valid order checked
  refine ⟨data,?_⟩
  intro d
  have pos := List.length_pos_of_mem hit
  have le : s.reserve.length ≤ s.n := by have := ReserveFactor.size s valid; omega
  let choose := fun j => ReserveFactor.factor s valid pos d j
  let R := fun j => (choose j).choose
  have low (j) : Degree (s.reserve.length-1) (R j) := (choose j).choose_spec.1
  have factor (j y) : noise s d j y = ReserveFactor.Z s y * R j y :=
    (choose j).choose_spec.2 y
  refine ⟨R,low,factor,?_⟩
  intro g shift scale u M weights bs cert nz geo mask width rate t a pairs
  obtain ⟨deg,ok,respond⟩ := ready b key d
  have yes := honest odd cert nz geo deg valid.domain ok pos le low mask width rate
  have nonempty : 0 < pairs.length := by
    rw [Coset.length]
    have := geo.domain.size
    omega
  exact ⟨yes,yes.heavy nonempty width,(reduced data b key d factor u).trans (respond u geo.away),
    ScalarOpening.reply read e valid hit geo.away⟩

#print axioms auxiliary
#print axioms columns
#print axioms payload
#print axioms honest
#print axioms Accepted.heavy
#print axioms reduced
#print axioms prepare
#print axioms complete
end No.ScaledComplete

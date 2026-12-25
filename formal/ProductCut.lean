import ForwardSweep
import PaddingMask

/- A product on the trace is represented by its interpolant. Multiplying
   the two openings at another point also includes a multiple of X^n−1.
   Account for it in the same five-column constraint as the field prover. -/
namespace No.ProductCut
open Polynomial Extraction

variable {F : Type} [Lean.Grind.Field F] {n : Nat} {rs : List F}

-- Divide once per distinct root. This uses Horner expansions throughout,
-- including when the field is finite and p vanishes identically.
private theorem factor {d : Nat} {p : F → F}
    (sep : rs.Nodup) (bound : Degree d p) (zero : ∀ x ∈ rs, p x = 0) :
    ∃ q, Degree (d-rs.length) q ∧ ∀ x, p x = Streaming.factors rs x * q x := by
  induction rs generalizing d p with
  | nil => exact ⟨p,bound,fun x => by simp [Streaming.factors]; grind⟩
  | cons a rs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp sep
    obtain ⟨r,hr,eq⟩ := bound.split a
    have atA := zero a (by simp)
    have rest : ∀ x ∈ rs, r x = 0 := by
      intro x hx
      have diff : x ≠ a := by rintro rfl; contradiction
      have := zero x (by simp [hx])
      rw [eq,atA] at this
      grind
    obtain ⟨q,hq,tail⟩ := ih nd hr rest
    refine ⟨q,hq.weaken (by simp; omega),fun x => ?_⟩
    rw [eq,atA,tail,Streaming.factors]
    grind

private theorem divide {p : F → F} (size : 2 ≤ n) (roots : Roots n rs)
    (bound : Degree ((n-1)+(n-1)) p) (zero : ∀ x ∈ rs, p x = 0) :
    ∃ q, Degree (n-2) q ∧ ∀ x, p x = (x^n-1) * q x := by
  obtain ⟨q,hq,eq⟩ := factor roots.distinct bound zero
  rw [roots.length] at hq
  refine ⟨q,hq.weaken (by omega),fun x => ?_⟩
  rw [eq,Streaming.factorization (by omega : 0 < n) roots.distinct roots.length roots.roots]

-- A correction is a polynomial, even at trace roots where pointwise
-- division by X^n−1 would not specify it.
def Correct (n : Nat) (rs : List F) (a b q : F → F) :=
  Degree (n-2) q ∧ ∀ x, a x * b x =
    Opening.interpolate n (fun y => a y * b y) rs x + (x^n-1) * q x

theorem product (size : 2 ≤ n) (roots : Roots n rs) {a b : F → F}
    (left : Degree (n-1) a) (right : Degree (n-1) b) :
    ∃ q, Correct n rs a b q := by
  let p := fun y => a y * b y
  have vanishes (x : F) (hx : x ∈ rs) : p x - Opening.interpolate n p rs x = 0 := by
    rw [(Opening.hits p roots.invertible roots.distinct roots.roots x (roots.roots x hx)).1 hx]
    grind
  have deg := (left.mul right).sub ((Opening.degree n p rs).weaken (by omega))
  obtain ⟨q,hq,eq⟩ := divide size roots deg vanishes
  refine ⟨q,hq,fun x => ?_⟩
  change p x = Opening.interpolate n p rs x + _
  have h : p x - Opening.interpolate n p rs x = _ := eq x
  grind

-- For two revisions at the same point, pull back the changes of the two
-- operands with the old right and current left. The change in corrections
-- has to be subtracted before using this as the product column opening.
theorem change {a b c d q r : F → F} {x : F}
    (roots : Roots n rs) (old : Correct n rs a b q) (new : Correct n rs c d r)
    (away : x^n ≠ 1) :
    Opening.barycentric n (fun y => c y * d y) rs x -
      Opening.barycentric n (fun y => a y * b y) rs x =
    b x * (c x - a x) + c x * (d x - b x) - (x^n-1) * (r x - q x) := by
  rw [Opening.eval _ _ roots.roots away,Opening.eval _ _ roots.roots away,
      ← DeltaTape.product]
  rw [old.2,new.2]
  grind

-- Substitute the degree < n product column into the selector equation.
-- The result has only products of two degree < n functions.
def reduced (n : Nat) (rs : List F) (t : F → Air.Row F) (x : F) :=
  let p := Opening.interpolate n (fun y => (t y).x * (t y).y) rs
  (t x).add * ((t x).x + (t x).y - (t x).z) + (t x).mul * (p x - (t x).z)

theorem compose (size : 2 ≤ n) (roots : Roots n rs) {t : F → Air.Row F}
    (deg : Air.TraceDegree t n) (valid : Air.Valid (rs.map t)) :
    ∃ d r, Correct n rs (column t .x) (column t .y) d ∧
      Degree (n-2) r ∧ (∀ x, reduced n rs t x = (x^n-1) * r x) ∧
      Degree (2*n-3) (fun x => r x + (t x).mul * d x) ∧
      (∀ x, Air.constraint (t x) = (x^n-1) * (r x + (t x).mul * d x)) := by
  obtain ⟨d,hd⟩ := product size roots deg.x deg.y
  have split (x : F) : Air.constraint (t x) =
      reduced n rs t x + (t x).mul * ((x^n-1) * d x) := by
    unfold Air.constraint reduced
    rw [hd.2]
    grind
  have eq (x : F) (hx : x ∈ rs) : reduced n rs t x = 0 := by
    have hz := valid _ (List.mem_map_of_mem hx)
    rw [split,roots.roots x hx] at hz
    grind
  have h : Degree ((n-1)+(n-1)) (reduced n rs t) :=
    (deg.add.mul ((deg.x.add deg.y).sub deg.z)).add
      (deg.mul.mul ((Opening.degree n _ rs).sub deg.z))
  obtain ⟨r,hr,rule⟩ := divide size roots h eq
  refine ⟨d,r,hd,hr,rule,(hr.weaken (by omega)).add
    ((deg.mul.mul hd.1).weaken (by omega)),fun x => ?_⟩
  rw [split,rule]
  grind

-- The pointwise quotient is used only on the disjoint coset. If it
-- fits the coefficient audit, supply the looser full-check certificate.
theorem full {xs : List F} (domain : Domain n xs) (roots : Roots n rs)
    {t : F → Air.Row F} (deg : Air.TraceDegree t n)
    (audit : Composition.Fits xs (2*n-3) (quotient n t)) :
    ∃ q, Degree (2*n-3) q ∧ Air.FullCheck (rs.map t) t n q xs := by
  have size := domain.size
  have len := domain.length
  obtain ⟨q,hq,agree⟩ := audit
  refine ⟨q,hq,size,deg,hq.weaken (by omega),?_,domain.distinct,by omega,?_⟩
  · intro row hit
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
    exact ⟨x,roots.roots x hx,rfl⟩
  · intro x hx
    have away := domain.coset x hx
    rw [agree x hx,quotient]
    grind

theorem full_iff {xs : List F} (domain : Domain n xs) (roots : Roots n rs)
    {t : F → Air.Row F} (deg : Air.TraceDegree t n) :
    Air.Valid (rs.map t) ↔ Composition.Fits xs (2*n-3) (quotient n t) := by
  constructor
  · intro valid
    obtain ⟨_,_,_,_,_,degree,identity⟩ := compose domain.size roots deg valid
    refine ⟨_,degree,fun x hx => ?_⟩
    have away := domain.coset x hx
    rw [quotient,identity]
    grind
  · intro audit
    obtain ⟨_,_,check⟩ := full domain roots deg audit
    exact Air.quotient_valid (Air.full_identity check)

-- Each column contributes itself, its shift by n and a divided
-- difference at u. The fifteen coefficients can be arbitrary.
theorem blended {xs : List F} (domain : Domain n xs) (roots : Roots n rs)
    {t : F → Air.Row F} (deg : Air.TraceDegree t n) (valid : Air.Valid (rs.map t))
    {u : F} (away : ∀ x ∈ xs, x ≠ u)
    {ws : List ((F → F) × F)}
    (terms : ws.map Prod.fst = components n u t (fun j => column t j u)) :
    Composition.Fits xs (2*n-1) (Batch.sum (quotient n t) ws) := by
  have size := domain.size
  have each (j : Slot) : Degree (n-1) (column t j) := by
    cases j
    exact deg.x
    exact deg.y
    exact deg.z
    exact deg.add
    exact deg.mul
  have term (v) (hit : v ∈ ws.map Prod.fst) : Composition.Fits xs (2*n-1) v := by
    rw [terms,components] at hit
    obtain ⟨j,_,slot⟩ := List.mem_flatMap.mp hit
    simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at slot
    rcases slot with rfl|rfl|rfl
    · exact ⟨_,(each j).weaken (by omega),by intros; rfl⟩
    · exact ⟨_,((power n).mul (each j)).weaken (by omega),by intros; rfl⟩
    · obtain ⟨p,hp,eq⟩ := (each j).split u
      refine ⟨_,hp.weaken (by omega),fun x hx => ?_⟩
      have ne := away x hx
      have := eq x
      grind
  have combine (a : F → F) (fit : Composition.Fits xs (2*n-1) a) :
      Composition.Fits xs (2*n-1) (Batch.sum a ws) := by
    clear terms
    induction ws generalizing a with
    | nil => exact fit
    | cons h tail ih =>
      obtain ⟨p,hp,eq⟩ := term h.1 (by simp)
      apply ih (fun v hv => term v (by simp [hv]))
      exact fit.add ⟨_,hp.scale h.2,fun x hx => by rw [eq x hx]⟩
  obtain ⟨p,hp,eq⟩ := (full_iff domain roots deg).mp valid
  exact combine _ ⟨p,hp.weaken (by omega),eq⟩

-- Apply this to the five actual interpolants, allowing both reserved
-- data rows and alignment rows. Only the active rows have obligations.
theorem padded [DecidableEq F] {s : PaddingMask.Schedule F} (ok : s.Valid)
    (data : PaddingMask.Schedule.Data F) (coins : s.Coins) {xs : List F}
    (domain : Domain s.n xs) :
    (∀ x ∈ s.active, Air.constraint
      ⟨data .x x,data .y x,data .z x,(s.selectors x).1,(s.selectors x).2⟩ = 0) ↔
    Composition.Fits xs (2*s.n-3) (quotient s.n (s.extend data coins)) := by
  have h := s.degree data coins
  rw [← s.constraints ok data coins]
  exact full_iff domain ok.domain ⟨h .x,h .y,h .z,h .add,h .mul⟩

open ForwardSweep

-- Every selected row comes from a checked integer gate. In residual
-- mode, compact replay discharges the affine definitions before this
-- argument starts. The remaining comparison obligations stay exact.
private theorem rows_valid {q p data full words} (e : Air.Encoding F q)
    (built : Boundary.reconstruct p data = some full) (ready : Record.prepare p full = some words)
    (ok : Record.check p full = true) (mode : ResidualSweep.Mode) (padding : Nat) :
    Air.Valid ((active mode p).map (Wiring.gather (e.cast ∘ Record.values words)) ++
      List.replicate padding (Air.idle 0 0 0)) := by
  let v := Record.values words
  let f := fun i => v i % q
  have accept : Accept (chosen mode p) v := by
    cases mode with
    | residual => exact (Residual.compact_iff .affine built ready).mp ok
    | expanded =>
      obtain ⟨xs,bind,_,pass⟩ := Record.check_iff.mp ok
      rw [bind.unique (Record.prepare_iff.mp ready).1] at pass
      exact pass
  have link : Bridge.Linked (chosen mode p) v f q := fun _ _ _ _ => rfl
  have cast : e.cast ∘ f = e.cast ∘ v := funext fun i => (e.eq _ _).mpr (Nat.mod_mod (v i) q)
  rw [active,Wiring.layout_agrees,← cast]
  refine ((Air.trace_iff e link _ ?_).mp (Bridge.complete accept link)).2
  intro row hr
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hr
  exact ⟨rfl,rfl⟩

-- The claims released by compact replay are the evaluations of these
-- very interpolants. Neither a valid trace nor a polynomial quotient is
-- supplied. The root order, layout, field and outside point are fixed.
theorem streamed {H : Type} {m p scratch slots data q z xs pad domain log claim}
    (e : Air.Encoding F q) (d : Digest H)
    (exactSlots : ExactSweep.validate p scratch = true)
    (fieldSlots : SlotSweep.check p slots = true)
    (count : xs.length = (active m p).length)
    (roots : Roots n (xs ++ pad)) (extension : Domain n domain)
    (outside : z^n ≠ 1) (apart : ∀ x ∈ domain, x ≠ z)
    (ok : openings m p scratch slots data e.cast d n z xs = some (log,claim)) :
    ∃ full words t, Boundary.reconstruct p data = some full ∧ Record.prepare p full = some words ∧
      Record.check p full = true ∧ d.matchesPin (words.foldl d.absorb d.initial) ∧
      (xs ++ pad).map t = (active m p).map (Wiring.gather (e.cast ∘ Record.values words)) ++
        List.replicate pad.length (Air.idle 0 0 0) ∧
      Air.TraceDegree t n ∧ Air.Valid ((xs ++ pad).map t) ∧
      (∀ j, claim j = column t j z) ∧ Composition.Fits domain (2*n-3) (quotient n t) ∧
      ∀ ws : List ((F → F) × F), ws.map Prod.fst = components n z t claim →
        Composition.Fits domain (2*n-1) (Batch.sum (quotient n t) ws) := by
  obtain ⟨full,words,built,ready,checked,pin,_,_,opened⟩ :=
    streamed_opening e d exactSlots fieldSlots count roots outside ok
  let rows := (active m p).map (Wiring.gather (e.cast ∘ Record.values words)) ++
    List.replicate pad.length (Air.idle 0 0 0)
  obtain ⟨v,order⟩ := prescribe (rows := rows) roots.distinct (by simp [rows,count])
  let polys := fun j => Opening.interpolate n (column v j) (xs ++ pad)
  let t := gather polys
  have agree : (xs ++ pad).map t = rows := by
    rw [← order]
    apply List.map_congr_left
    intro x hit
    apply Extraction.ext
    intro j
    have same := (Opening.hits (column v j) roots.invertible roots.distinct
      roots.roots x (roots.roots x hit)).1 hit
    cases j <;> exact same
  have valid : Air.Valid ((xs ++ pad).map t) := by
    rw [agree]
    exact rows_valid e built ready checked m pad.length
  have degree (j) : Degree (n-1) (polys j) := Opening.degree _ _ _
  have deg : Air.TraceDegree t n :=
    ⟨degree .x,degree .y,degree .z,degree .add,degree .mul⟩
  have same (j) : claim j = column t j z := by
    have h := (opened v order).2 j
    cases j <;> exact h
  refine ⟨full,words,t,built,ready,checked,pin,agree,deg,valid,same,
    (full_iff extension roots deg).mp valid,fun ws terms => ?_⟩
  apply blended extension roots deg valid apart
  exact terms.trans (congrArg (components n z t) (funext same))

-- At n = 2, an additive row (3,-2,1) and a multiplicative row
-- (1,-4,-4) have X=T+2 and Y=T−3. The cut product is −T−5.
-- Its correction is 1, the reduced quotient is 3/2 and the whole
-- quotient is 3/2 + M = 2 − T/2, attaining the degree bound.
#guard
  let rows : Rat → Air.Row Rat := fun x =>
    if x == 1 then ⟨3,-2,1,1,0⟩ else ⟨1,-4,-4,0,1⟩
  let roots : List Rat := [1,-1]
  let t := gather fun j => Opening.interpolate 2 (column rows j) roots
  roots.all (fun x => Air.constraint (t x) == 0) &&
    ([2,3] : List Rat).all fun x =>
      reduced 2 roots t x / (x^2-1) == 3/2 &&
      quotient 2 t x == 3/2 + (t x).mul && quotient 2 t x != 3/2

#print axioms product
#print axioms change
#print axioms compose
#print axioms full
#print axioms full_iff
#print axioms blended
#print axioms padded
#print axioms streamed
end No.ProductCut

import ScaledView

/- Late FRI queries after translation of the mixed polynomial.
   Weight selection sees the outside openings. The query rule also sees
   the full mixed vector. Fixed public inputs may occur in both rules. -/
namespace No.AdaptiveScaled
open PaddingMask SplitReserve ScaledView
noncomputable section

-- If every fixed request preserves the law of the view, requests
-- determined by a common visible prefix do too. For a particular
-- output, the request is already determined by that output alone.
theorem select {X Y H I : Type} (coins : List X)
    (head : Y → H) (ask : H → I) (a b : I → X → Y)
    (left right : X → H) (ha : ∀ i x, head (a i x) = left x)
    (hb : ∀ i x, head (b i x) = right x)
    (fixed : ∀ i, (coins.map (a i)).Perm (coins.map (b i))) :
    (coins.map fun x => a (ask (left x)) x).Perm
      (coins.map fun x => b (ask (right x)) x) := by
  classical
  apply List.perm_iff_count.mpr
  intro y
  have freeze (f : I → X → Y) (h : X → H) (eq : ∀ i x, head (f i x) = h x)
      (xs : List X) : (xs.map fun x => f (ask (h x)) x).count y =
        (xs.map (f (ask (head y)))).count y := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hit : f (ask (h x)) x = y ↔ f (ask (head y)) x = y := by
        constructor <;> intro e <;> have same := (congrArg head e).symm.trans (eq _ _) <;>
          simp only [same] at e ⊢ <;> exact e
      simp only [List.map_cons,List.count_cons,beq_iff_eq,hit,ih]
  rw [freeze a left ha,freeze b right hb]
  exact (fixed _).count_eq y

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
abbrev Head (F : Type) := Air.Row F × (Column → F)

def head (v : View F) : Head F := (v.outside,v.atOutside)

structure Policy (p : Setup F) where
  weights : Head F → List F
  width : ∀ h, (weights h).length = 25
  ask : Head F → (F → F) → List F
  inside : ∀ h V, ask h V ⊆ p.domain
  enough : ∀ h V, 1 + 2*(ask h V).length ≤ p.s.reserve.length

namespace Policy
variable {p : Setup F} (q : Policy p)

theorem geometry (h : Head F) (V : F → F) :
    Geometry p.s p.b p.u p.scale (q.ask h V) := by
  refine ⟨p.layout.valid,p.layout.hit,p.cosets.away,?_,?_,q.enough h V⟩
  · intro x hx
    have mem := q.inside h V hx
    exact ⟨p.cosets.domain.coset x mem,(p.cosets.outside x mem).1⟩
  · intro x hx
    obtain ⟨away,off,other⟩ := p.cosets.shifted x (q.inside h V hx)
    exact ⟨away,off,fun hit => other (q.inside h V hit)⟩

def setup (h : Head F) (V : F → F) : Setup F :=
  { p with
    samples := q.ask h V, weights := q.weights h, layout := q.geometry h V
    onDomain := q.inside h V, width := q.width h }

def batch (h : Head F) : Setup F := { p with weights := q.weights h, width := q.width h }

def actual (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) (M : p.Mask) :
    Setup.Transcript F :=
  let h := head (p.observed data k d)
  let V := MaskedView.mix p.domain M.val ((q.batch h).weighted data k d)
  (q.setup h V).actual data k d M

def observed (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) (V : F → F) :=
  (q.setup (head (p.observed data k d)) V).observed data k d

def release (V : F → F) (v : View F) := (q.batch (head v)).release v V

def translated (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) (V : F → F) :=
  q.release V (q.observed data k d V)

variable {plan : Rows} {r : plan.Witness} {cast : Nat → F} {data : Schedule.Data F}

-- Weights are fixed for this reserve tape. The sample list may
-- change with M because its input is the resulting mixed vector.
theorem conditional (good : p.Represents r cast data) (k : Seed F) (d : p.s.Coins)
    (masks : List p.Mask) (once : masks.Nodup) (full : ∀ M, M ∈ masks) :
    (masks.map (q.actual data k d)).Perm
      (masks.map fun V => q.translated data k d V.val) := by
  let h := head (p.observed data k d)
  let mix := fun M : p.Mask => MaskedView.mix p.domain M.val ((q.batch h).weighted data k d)
  have eq (M : p.Mask) : q.actual data k d M = q.translated data k d (mix M) :=
    (q.setup h (mix M)).release_eq data k d M
  have perm := (MaskedView.translation ((q.batch h).low good k d) masks once full).map
    (q.translated data k d)
  rw [show q.actual data k d = _ from funext eq]
  simpa only [List.map_map,Function.comp_def,mix] using perm

def tapes (ks : List (Seed F)) (ds : List p.s.Coins) := ks.flatMap fun k => ds.map (Prod.mk k)

-- Freeze V first. Within each visible pair X(u), R(u), both worlds
-- then use the same sample locations for the reserve interpolation.
theorem opened (data : Schedule.Data F) (ks : List (Seed F)) (ksOnce : ks.Nodup)
    (ksFull : ∀ k, k ∈ ks) (ds : List p.s.Coins) (dsOnce : ds.Nodup)
    (dsFull : ∀ d, d ∈ ds) (V : F → F) :
    ((tapes (p:=p) ks ds).map fun c => q.translated data c.1 c.2 V).Perm
      ((tapes (p:=p) ks ds).map fun c => q.translated (fun _ _ => 0) c.1 c.2 V) := by
  let get := fun (a : Schedule.Data F) (h : Head F) (c : Seed F × p.s.Coins) =>
    (q.setup h V).observed a c.1 c.2
  let start := fun (a : Schedule.Data F) (c : Seed F × p.s.Coins) =>
    head (p.observed a c.1 c.2)
  have fixed (h : Head F) :
      ((tapes (p:=p) ks ds).map (get data h)).Perm
        ((tapes (p:=p) ks ds).map (get (fun _ _ => 0) h)) := by
    simp only [tapes,List.map_flatMap,List.map_map,Function.comp_def,get]
    exact ReserveView.uniform _ _ _ _ _ (q.geometry h V) data ks ksOnce ksFull ds dsOnce dsFull
  have perm := select (tapes (p:=p) ks ds) head id (get data) (get (fun _ _ => 0))
    (start data) (start (fun _ _ => 0)) (fun _ _ => rfl) (fun _ _ => rfl) fixed
  simpa only [List.map_map,Function.comp_def] using perm.map (q.release V)

private theorem groups {A B : Type} (xs : List A) (f g : A → List B)
    (same : ∀ x, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (same x).append ih

def real (data : Schedule.Data F) (ks : List (Seed F)) (ds : List p.s.Coins)
    (masks : List p.Mask) :=
  (tapes (p:=p) ks ds).flatMap fun c => masks.map (q.actual data c.1 c.2)

def simulation (ks : List (Seed F)) (ds : List p.s.Coins) (masks : List p.Mask) :=
  masks.flatMap fun V => (tapes (p:=p) ks ds).map fun c =>
    q.translated (fun _ _ => 0) c.1 c.2 V.val

theorem uniform (good : p.Represents r cast data)
    (ks : List (Seed F)) (ksOnce : ks.Nodup) (ksFull : ∀ k, k ∈ ks)
    (ds : List p.s.Coins) (dsOnce : ds.Nodup) (dsFull : ∀ d, d ∈ ds)
    (masks : List p.Mask) (once : masks.Nodup) (full : ∀ M, M ∈ masks) :
    (q.real data ks ds masks).Perm (q.simulation ks ds masks) := by
  let translated := fun c : Seed F × p.s.Coins => fun V : p.Mask =>
    q.translated data c.1 c.2 V.val
  apply (groups (tapes (p:=p) ks ds) (fun c => masks.map (q.actual data c.1 c.2))
    (fun c => masks.map (translated c))
    (fun c => q.conditional good c.1 c.2 masks once full)).trans
  apply (MaskedView.swap (tapes (p:=p) ks ds) masks translated).trans
  exact groups _ _ _ fun V => q.opened data ks ksOnce ksFull ds dsOnce dsFull V.val

theorem recovery (good : p.Represents r cast data) (k : Seed F) (d : p.s.Coins)
    (M : p.Mask) :
    let v := (q.actual data k d M).1
    ReserveView.recover p.s p.u plan cast v =
      MaskedWire.respond p.s r cast (ScalarReserve.seed p.s p.b k) p.u ∧
    p.reduced v = Rows.claims cast plan p.s.n p.s.active p.u
      (MaskedWire.respond p.s r cast (ScalarReserve.seed p.s p.b k) p.u) := by
  let h := head (p.observed data k d)
  let V := MaskedView.mix p.domain M.val ((q.batch h).weighted data k d)
  exact ⟨(q.setup h V).recover good k d,(q.setup h V).claims good k d⟩

open LateMask PrimeField
set_option exponentiation.threshold 520

-- Add independent randomness before applying a common observation.
private theorem extra {X Y Z : Type} {a b : Nat} {xs ys : List X}
    (near : Close a b xs ys) (ms : List Y) (f : X → Y → Z) :
    Close a b (xs.flatMap fun x => ms.map (f x)) (ys.flatMap fun y => ms.map (f y)) := by
  let g := fun m x => f x m
  have step := FrameView.product near ms g
  have right := FrameView.permute step (MaskedView.swap ms ys g)
  exact (FrameView.permute right.symm (MaskedView.swap ms xs g)).symm

variable {Q : Modulus} {p : Setup (Residue Q)} (q : Policy p)
    {r : plan.Witness} {cast : Nat → Residue Q} {data : Schedule.Data (Residue Q)}

def population (data : Schedule.Data (Residue Q)) (raw : List (List Coin)) :=
  q.real data (raw.map (ReserveView.triple ∘ reduce Q))
    (FrameView.reserves p.s p.s.reserve.length) (MaskSampler.vectors Q p.cosets.domain)

def reference :=
  q.simulation (ReserveView.seeds Q) (FrameView.reserves p.s p.s.reserve.length)
    (MaskSampler.vectors Q p.cosets.domain)

theorem reduced (good : p.Represents r cast data) {raw : List (List Coin)}
    (near : Close 3 Q.q (raw.map (ReserveView.triple ∘ reduce Q)) (ReserveView.seeds Q)) :
    Close 3 Q.q (q.population data raw) q.reference := by
  let ds := FrameView.reserves p.s p.s.reserve.length
  let masks := MaskSampler.vectors Q p.cosets.domain
  have draw := FrameView.reserves_uniform p.s p.layout.valid rfl
  have ks := ReserveView.exact_seeds Q
  obtain ⟨_,nd,full⟩ := MaskSampler.exact_space Q p.cosets.domain
  have perm := q.uniform good _ ks.1 ks.2 ds draw.1 draw.2 masks nd full
  have step := extra near ds (fun k d => (k,d))
  exact FrameView.permute (extra step masks (fun c => q.actual data c.1 c.2)) perm

theorem fixed (good : p.Represents r cast data) :
    Close 3 Q.q (q.population data (raw 3)) q.reference := by
  have near := (LateMask.bound Q 3).map ReserveView.triple
  rw [LateMask.actual,List.map_map] at near
  exact q.reduced good near

theorem selected (sel : NativeProjection.Selection) {p : Setup (Residue sel.field)}
    (q : Policy p) {cast : Nat → Residue sel.field} {data : Schedule.Data (Residue sel.field)}
    (good : p.Represents r cast data)
    (head : Encoding.Bytes) {copies : Nat} {worlds : Worlds}
    (selector : Joint 3 copies (ReserveView.input head) worlds) :
    Close 3 sel.field.q
      (q.population data (branch 3 (ReserveView.input head) worlds (some sel))) q.reference := by
  obtain ⟨_,near,_⟩ := LateMask.selected selector sel ReserveView.triple
  rw [List.map_map] at near
  exact q.reduced good near

end Policy
end
#print axioms select
#print axioms Policy.geometry
#print axioms Policy.conditional
#print axioms Policy.opened
#print axioms Policy.uniform
#print axioms Policy.recovery
#print axioms Policy.fixed
#print axioms Policy.selected
end No.AdaptiveScaled

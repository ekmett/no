import GoldView
import ScaledView
import ScalarSound

/- Coupling the three-word agreement to the 25-column late batch.
   The points and weights of both batches stay fixed. The early
   observer may use the late arithmetic view and its own past rows. -/
namespace No.ScalarView
open RetainedRecord PrimeField
open PaddingMask (Column Schedule)
open LateMask (Coin Close)
open WireOpening (Reply)
open GoldView.Script (groups product)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {sel : NativeProjection.Selection}
    (r : Rows.Witness (MaskedSound.layout P))

def secret (sel : NativeProjection.Selection) (bs : List Coin) :=
  ReserveView.triple (LateMask.reduce sel.field bs)

-- The linear coefficient of each early 64-byte word is the basis
-- weight at b, with the same public offset as the corresponding wire.
theorem answers (valid : Valid P) (s : Schedule (Residue sel.field))
    (b u : Residue sel.field) (ok : s.Valid) (hit : b ∈ s.reserve) (away : u^s.n ≠ 1)
    (bs : List Coin) (len : bs.length = 3) :
    (GoldView.body r bs).length = GoldSample.bytes P 1 ∧
    ∀ j, WireOpening.linear (encoding sel.field).cast
      (ScalarSound.weights P sel s b u j) (GoldView.body r bs) =
        (MaskedWire.respond s r (encoding sel.field).cast
          (ScalarReserve.seed s b (secret sel bs)) u).get (MaskedAD.slot j) := by
  have parsed := GoldView.parse (h:=1) r valid.compile [] bs len
  refine ⟨GoldOpening.length parsed,?_⟩
  intro j
  have claim := ScalarOpening.reply parsed (encoding sel.field) ok hit away j
  have key (tail : List Coin) :
      ScalarOpening.key (SupportFrame.witness [] r 1 (bs ++ tail)) (encoding sel.field).cast =
        secret sel bs := by
    funext i
    rw [ScalarOpening.key,SupportFrame.reserve]
    rcases bs with _|⟨x,_|⟨y,_|⟨z,_|⟨a,more⟩⟩⟩⟩ <;> simp at len
    cases i <;> rfl
  rw [key] at claim
  exact claim

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E]

structure Script (P : Record.Plan) (sel : NativeProjection.Selection)
    (F E : Type) [Lean.Grind.Field F] [Lean.Grind.Field E] where
  late : ScaledView.Setup (Residue sel.field)
  order : late.s.active.map late.s.selectors = MaskedWire.selectors (MaskedSound.layout P)
  base : Air.Encoding F Goldilocks.p
  inclusion : EarlyMixedView.Inclusion F E
  reserve : Nat
  cols : List (EarlyRows.Column Column)
  rules : List (EarlyRows.Rule Column)
  mix : List E
  steps : Nat
  limit : GoldSample.bytes P 1 ≤ 2^20
  room : EarlyMasked.width (GoldSample.bytes P 1) reserve < 2^30
  enough : 2048 ≤ reserve
  requests : steps ≤ 512

namespace Script
variable (p : Script P sel F E)
abbrev Late (sel : NativeProjection.Selection) := ScaledView.Setup.Transcript (Residue sel.field)
abbrev Data (F : Type) := EarlyView.Data F Column

def claim (v : Late sel) := p.late.reduced v.1
def recover (v : Late sel) :=
  ReserveView.recover p.late.s p.late.u (MaskedSound.layout P) (encoding sel.field).cast v.1

def reply (bs : List Coin) :=
  MaskedWire.respond p.late.s r (encoding sel.field).cast
    (ScalarReserve.seed p.late.s p.late.b (secret sel bs)) p.late.u

def plan (a : Reply (Residue sel.field)) : EarlyMixedView.Plan F E Column :=
  let weights := ScalarSound.weights P sel p.late.s p.late.b p.late.u
  let statement := EarlyRows.statement (GoldSample.bytes P 1) sel.field weights
    (fun j => a.get (MaskedAD.slot j))
  ⟨p.base,p.inclusion,statement,p.reserve,p.cols,p.rules,p.mix⟩

abbrev Draws := EarlyView.Coins F Column (GoldSample.bytes P 1) p.reserve
abbrev w := EarlyMasked.width (GoldSample.bytes P 1) p.reserve
abbrev Masks := MaskedView.Space (2^EarlyGeometry.depth p.w)
  ((EarlyRows.points p.base p.w).map p.inclusion.up)
abbrev Ask := Late sel → (E → E) → EarlyView.Ask p.base (GoldSample.bytes P 1) p.reserve Column

structure Randomness where
  coins : List p.Draws
  masks : List p.Masks
  once : coins.Nodup
  full : ∀ c, c ∈ coins
  unique : masks.Nodup
  all : ∀ v, v ∈ masks

def Honest (bs : List Coin) (z : Data F) :=
  let a := p.plan (p.reply r bs)
  ∀ draw : p.Draws,
    (∀ j, (fun x => EarlyView.read p.base a.s.bytes p.reserve z draw x (.bit j)) =
      EarlyMasked.first p.base (EarlyGeometry.depth a.w) (EarlyGeometry.h p.base a.w)
        (GoldView.body r bs) (fun i j => EarlyView.pad a.s.bytes p.reserve draw i (.bit j)) j) ∧
    EarlyAgreement.Valid a.n (EarlyGeometry.g p.base a.w) a.R
      (fun i x => EarlyView.read p.base a.s.bytes p.reserve z draw x i)

variable (rand : p.Randomness)

include rand in
theorem witness (valid : Valid P) (bs : List Coin) (len : bs.length = 3) :
    ∃ z : Data F, p.Honest r bs z := by
  have short := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  let geo := p.late.layout
  have hit := answers (sel:=sel) r valid p.late.s p.late.b p.late.u
    geo.valid geo.hit geo.away bs len
  let w := ScalarSound.weights P sel p.late.s p.late.b p.late.u
  have size (j) : (w j).length = GoldSample.bytes P 1 :=
    ScalarOpening.length _ _ _ _ _ _ j
  obtain ⟨z,good,_⟩ := EarlyView.honest512 p.base (GoldSample.bytes P 1) p.reserve
    (fun _ _ => none) p.limit p.room sel.field w (fun j => (p.reply r bs).get (MaskedAD.slot j))
    short size (GoldView.body r bs) hit.1 hit.2 p.steps p.requests p.enough
    rand.coins rand.once rand.full
  exact ⟨z,good⟩

variable [DecidableEq E] (ask : p.Ask)
abbrev Observation (sel : NativeProjection.Selection) (F E : Type) :=
  Late sel × Reply (Residue sel.field) × (Extraction.Slot → Residue sel.field) ×
    EarlyMixedView.Plan.View F E Column

def attach (v : Late sel) (early : EarlyMixedView.Plan.View F E Column) :
    Observation sel F E := (v,p.recover v,p.claim v,early)

def actual (z : Data F) (v : Late sel) :=
  let a := p.plan (p.recover v)
  rand.coins.flatMap fun draw => rand.masks.map fun m =>
    p.attach v (a.actual (ask v) p.steps z draw m)

def simulate (m : p.Masks) (draw : p.Draws) (v : Late sel) :=
  p.attach v ((p.plan (p.recover v)).simulate (ask v) p.steps m draw)

def kernel (v : Late sel) :=
  rand.masks.flatMap fun m => rand.coins.map fun draw => p.simulate ask m draw v

abbrev Represents (data : Schedule.Data (Residue sel.field)) :=
  p.late.Represents r (encoding sel.field).cast data

variable {data : Schedule.Data (Residue sel.field)}

omit [DecidableEq E] in
theorem observed (honest : p.Represents r data) (bs : List Coin)
    (d : p.late.s.Coins) (M : p.late.Mask) :
    let v := p.late.actual data (secret sel bs) d M
    p.recover v = p.reply r bs ∧
    p.claim v = Rows.claims (encoding sel.field).cast (MaskedSound.layout P)
      p.late.s.n p.late.s.active p.late.u (p.reply r bs) :=
  ⟨p.late.recover honest _ _,p.late.claims honest _ _⟩

theorem conditional {bs : List Coin} {z : Data F}
    (honest : p.Represents r data) (good : p.Honest r bs z)
    (d : p.late.s.Coins) (M : p.late.Mask) :
    let v := p.late.actual data (secret sel bs) d M
    (p.actual rand ask z v).Perm (p.kernel rand ask v) := by
  intro v
  let a := p.plan (p.recover v)
  have valid : ∀ draw : p.Draws, EarlyAgreement.Valid a.n (EarlyGeometry.g p.base a.w) a.R
      (fun i x => EarlyView.read p.base a.s.bytes p.reserve z draw x i) := by
    have eq : p.recover v = p.reply r bs := (p.observed r honest bs d M).1
    unfold a
    rw [eq]
    exact fun draw => (good draw).2
  have perm := (a.uniform p.room z valid (ask v) p.steps
    (by have := p.requests; have := p.enough; change 4 * p.steps ≤ p.reserve; omega)
    rand.coins rand.once rand.full rand.masks rand.unique rand.all).map (p.attach v)
  simpa only [List.map_flatMap,List.map_map,Function.comp_def,actual,kernel,simulate,a] using perm

def draws := FrameView.reserves p.late.s p.late.s.reserve.length
def vectors := MaskSampler.vectors sel.field p.late.cosets.domain

-- Nested products model independent randomness. The choice of z is
-- fixed as a function of the early input alone, never of a late draw.
def population (raw : List (List Coin)) (z : List Coin → Data F)
    (data : Schedule.Data (Residue sel.field)) :=
  p.draws.flatMap fun d => raw.flatMap fun bs => p.vectors.flatMap fun M =>
    p.actual rand ask (z bs) (p.late.actual data (secret sel bs) d M)

def substitute (v : SplitReserve.View (Residue sel.field)) :=
  p.vectors.flatMap fun V => p.kernel rand ask (p.late.release v V.val)

def reference :=
  ReserveView.reference p.late.s p.late.b p.late.u p.late.scale p.late.samples

def simulation := p.reference.flatMap (p.substitute rand ask)

def openings (data : Schedule.Data (Residue sel.field)) (raw : List (List Coin)) :=
  ReserveView.population p.late.s p.late.b p.late.u p.late.scale p.late.samples data raw

-- First simulate the early proof at the recovered reply. Then
-- replace the mixed late word for the same outside and sample rows.
theorem replace (honest : p.Represents r data)
    {raw : List (List Coin)} {z : List Coin → Data F}
    (valid : ∀ bs ∈ raw, p.Honest r bs (z bs)) :
    (p.population rand ask raw z data).Perm
      ((p.openings data raw).flatMap (p.substitute rand ask)) := by
  simp only [population,draws,openings,ReserveView.population,FrameView.withMask,
    List.flatMap_assoc,List.flatMap_map,Function.comp_def]
  apply groups
  intro d _
  apply groups
  intro bs mem
  have one := p.conditional r rand ask honest (valid bs mem) d
  have first : (p.vectors.flatMap fun M =>
      p.actual rand ask (z bs) (p.late.actual data (secret sel bs) d M)).Perm
        ((p.vectors.map (p.late.actual data (secret sel bs) d)).flatMap (p.kernel rand ask)) := by
    rw [List.flatMap_map]
    exact groups _ _ _ (fun M _ => one M)
  obtain ⟨_,nd,all⟩ := MaskSampler.exact_space sel.field p.late.cosets.domain
  have shift := p.late.conditional honest (secret sel bs) d p.vectors nd all
  apply first.trans
  have obs := shift.flatMap_right (p.kernel rand ask)
  conv at obs => rhs; rw [List.flatMap_map]
  exact obs

theorem joint_of_honest (honest : p.Represents r data)
    {raw : List (List Coin)} (z : List Coin → Data F)
    (valid : ∀ bs ∈ raw, p.Honest r bs (z bs))
    (near : Close 3 sel.field.q (p.openings data raw) p.reference) :
    Close 3 sel.field.q (p.population rand ask raw z data) (p.simulation rand ask) ∧
    Close 3 sel.field.q (p.simulation rand ask) (p.population rand ask raw z data) := by
  have perm := p.replace r rand ask honest valid
  let all := p.vectors.flatMap fun V => rand.masks.flatMap fun m => rand.coins.map fun c => (V,m,c)
  have extra := product near all
    (fun v draw => p.simulate ask draw.2.1 draw.2.2 (p.late.release v draw.1.val))
  simp only [all,List.map_flatMap,List.map_map,Function.comp_def] at extra
  have close := FrameView.permute extra.symm perm.symm
  exact ⟨close.symm,close⟩

def Joint (raw : List (List Coin)) :=
  ∃ data z, p.Represents r data ∧ (∀ bs : List Coin, bs.length = 3 → p.Honest r bs (z bs)) ∧
    Close 3 sel.field.q (p.population rand ask raw z data) (p.simulation rand ask) ∧
    Close 3 sel.field.q (p.simulation rand ask) (p.population rand ask raw z data)

theorem joint (valid : Valid P) (honest : Record.check (Compare.compile P) r.inputs = true)
    {raw : List (List Coin)} (size : ∀ bs ∈ raw, bs.length = 3)
    (near : ∀ data, Close 3 sel.field.q (p.openings data raw) p.reference) :
    p.Joint r rand ask raw := by
  obtain ⟨data,bridge⟩ := p.late.represent (encoding sel.field) r p.order honest
  let z := fun bs : List Coin =>
    if len : bs.length = 3 then (p.witness r rand valid bs len).choose else fun _ _ => 0
  have good (bs : List Coin) (len : bs.length = 3) : p.Honest r bs (z bs) := by
    rw [show z bs = _ from dif_pos len]
    exact (p.witness r rand valid bs len).choose_spec
  exact ⟨data,z,bridge,good,p.joint_of_honest r rand ask bridge z
    (fun bs mem => good bs (size bs mem)) (near data)⟩

theorem fixed (valid : Valid P) (honest : Record.check (Compare.compile P) r.inputs = true) :
    p.Joint r rand ask (LateMask.raw 3) := by
  apply p.joint r rand ask valid honest (fun _ mem => LateMask.draw_length mem)
  exact fun data => (ReserveView.fixed _ _ _ _ _ p.late.layout data).1

-- Bind the one-input selection premise to the very same header,
-- retained bytes and three little-endian 64-byte words as the bit table.
theorem selected (valid : Valid P) (honest : Record.check (Compare.compile P) r.inputs = true)
    (header : Encoding.Bytes) {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint 3 copies (fun bs => header ++ GoldView.body r bs) worlds) :
    p.Joint r rand ask
      (LateMask.branch 3 (fun bs => header ++ GoldView.body r bs) worlds (some sel)) := by
  let head := header ++ encodeFor (Compare.compile P) (CompareWidths.profile P).allow
    (CompareWidths.profile P).bytes (Record.values r.words)
  have input : (fun bs => header ++ GoldView.body r bs) = ReserveView.input head := by
    funext bs
    rw [GoldView.body,ReserveView.input,← List.append_assoc]
  rw [input] at selector ⊢
  apply p.joint r rand ask valid honest
  · intro bs mem
    obtain ⟨pair,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨source,draw,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp inside).1
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact LateMask.draw_length draw
  exact fun data => (ReserveView.selected sel _ _ _ _ _ p.late.layout data head selector).1
end Script

#print axioms answers
#print axioms Script.observed
#print axioms Script.witness
#print axioms Script.replace
#print axioms Script.joint_of_honest
#print axioms Script.fixed
#print axioms Script.selected
end
end No.ScalarView

import EarlyMixedView
import GoldSample
import MaskedView

/- Joint view for one fixed field, outside point, schedule and weights.
   The three replies of the late trace set the statement for the early
   agreement proof. The prior bytes include exactly the X,Y,Z reserves.
   The observation excludes commitments and authentication evidence. -/
namespace No.GoldView
open PrimeField RetainedRecord Encoding
open PaddingMask (Column Schedule)
open WireOpening (Reply)
open LateMask (Coin Close)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {c : Profile P} {h : Nat}
    (r : Rows.Witness (.retained P c))

def body (bs : List Coin) : Bytes :=
  encodeFor P c.allow c.bytes (Record.values r.words) ++ bs.flatMap (fun i => little 64 i.val)

private theorem zeros (m : Nat) :
    (List.replicate m (0 : Coin)).flatMap (fun i => little 64 i.val) =
      List.replicate (m*64) 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.flatMap_cons,ih,
      show little 64 (0 : Coin).val = List.replicate 64 0 by decide,
      List.replicate_append_replicate,Nat.succ_mul,Nat.add_comm]

-- The existing reader appends an internal zero lane. This lane is
-- absent from the actual prior body and from the random experiment.
private theorem parse (valid : Valid P) (header : Bytes) (bs : List Coin)
    (len : bs.length = 3*h) :
    let extra := (SupportOpening.live (.retained P c)).length + 3*h
    GoldOpening.read P c h header (body r bs) =
      some (SupportFrame.witness header r h (bs ++ List.replicate extra 0)) := by
  intro extra
  have size : (bs ++ List.replicate extra (0 : Coin)).length =
      SupportOpening.draws (.retained P c) h := by
    rw [List.length_append,List.length_replicate,len,SupportOpening.draws]
    unfold extra; omega
  rw [GoldOpening.read,SupportBody.read]
  apply Option.map_eq_some_iff.mpr
  refine ⟨(r,bs ++ List.replicate extra 0),PublicMatrix.body_iff.mpr ⟨valid,size,?_⟩,rfl⟩
  rw [List.flatMap_append,zeros,← List.append_assoc]
  rfl

variable {Q : Modulus} (s : Schedule (Residue Q))

private theorem reduced (size : s.reserve.length = h)
    {bs : List Coin} (len : bs.length = 3*h) (rest : List Coin) :
    FrameView.reserve s h (LateMask.reduce Q (bs ++ rest)) =
      FrameView.reserve s h (LateMask.reduce Q bs) := by
  funext x
  rw [FrameView.reserve,FrameView.reserve,LateMask.reduce,List.map_append]
  apply congrArg (fun a : Option (Residue Q) => a.getD 0)
  apply List.getElem?_append_left
  have hi := List.idxOf_lt_length_of_mem x.2.property
  rw [List.length_map,len]
  change PublicMatrix.start h x.1 + s.reserve.idxOf x.2.val < 3*h
  cases x.1 <;> simp only [PublicMatrix.start] <;> omega

theorem answers (valid : Valid P) (ok : s.Valid) (size : s.reserve.length = h)
    (u : Residue Q) (away : u^s.n ≠ 1) (bs : List Coin) (len : bs.length = 3*h) :
    (body r bs).length = GoldOpening.size P c h ∧
    ∀ j, WireOpening.linear (encoding Q).cast
      (GoldOpening.request P c h s (encoding Q).cast u j) (body r bs) =
        (MaskedWire.respond s r (encoding Q).cast
          (FrameView.reserve s h (LateMask.reduce Q bs)) u).get (MaskedAD.slot j) := by
  let rest := List.replicate ((SupportOpening.live (.retained P c)).length + 3*h) (0 : Coin)
  have hit := parse r valid [] bs len
  refine ⟨GoldOpening.length hit,?_⟩
  intro j
  have raw := congrArg Prod.fst (SupportFrame.reduced [] r s size (bs ++ rest))
  have same := (reduced s size len rest).symm.trans raw
  rw [same]
  exact GoldOpening.reply hit (encoding Q) ok size away j

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E]

structure Script (P : Record.Plan) (c : Profile P) (h : Nat) (sel : NativeProjection.Selection)
    (F E : Type) [Lean.Grind.Field F] [Lean.Grind.Field E] where
  schedule : Schedule (Residue sel.field)
  u : Residue sel.field
  xs : List (Residue sel.field)
  weights : List (Residue sel.field)
  base : Air.Encoding F Goldilocks.p
  inclusion : EarlyMixedView.Inclusion F E
  reserve : Nat
  cols : List (EarlyRows.Column Column)
  rules : List (EarlyRows.Rule Column)
  mix : List E
  steps : Nat
  valid : schedule.Valid
  count : schedule.reserve.length = h
  opening : ∃ rest, schedule.points = u :: rest
  order : schedule.active.map schedule.selectors = MaskedWire.selectors (.retained P c)
  domain : Extraction.Domain schedule.n xs
  outside : ∀ x ∈ xs, x ≠ u
  width : weights.length = 16
  limit : GoldOpening.size P c h ≤ 2^20
  room : EarlyMasked.width (GoldOpening.size P c h) reserve < 2^30
  enough : 2048 ≤ reserve
  requests : steps ≤ 512

namespace Script
variable {sel : NativeProjection.Selection} (p : Script P c h sel F E)

abbrev Trace (sel : NativeProjection.Selection) := MaskedView.View (Residue sel.field)

def first (v : Trace sel) := v.wires.2.headD ⟨0,0,0⟩

def claim (v : Trace sel) := Rows.claims (encoding sel.field).cast (.retained P c)
  p.schedule.n p.schedule.active p.u (first v)

def late (coins : p.schedule.Coins) (m : MaskedView.Space p.schedule.n p.xs) : Trace sel :=
  MaskedView.actual p.schedule r (encoding sel.field) p.xs p.u p.weights
    MaskedView.noMore 0 coins m

def reduced (bs : List Coin) := FrameView.reserve p.schedule h (LateMask.reduce sel.field bs)

def reply (bs : List Coin) :=
  MaskedWire.respond p.schedule r (encoding sel.field).cast (p.reduced bs) p.u

theorem head (bs : List Coin) (m : MaskedView.Space p.schedule.n p.xs) :
    first (p.late r (p.reduced bs) m) = p.reply r bs := by
  obtain ⟨rest,op⟩ := p.opening
  simp [first,late,MaskedView.actual,MaskedWire.observe,PaddingMask.Schedule.branch,op,reply]

theorem claims (bs : List Coin) (m : MaskedView.Space p.schedule.n p.xs) :
    p.claim (p.late r (p.reduced bs) m) =
      HonestFri.claims (MaskedView.read p.schedule r (encoding sel.field) (p.reduced bs)) p.u := by
  rw [claim,p.head]
  funext j
  cases j <;> rfl

theorem opening_eq (valid : Valid P) (bs : List Coin) (len : bs.length = 3*h) :
    (body r bs).length = GoldOpening.size P c h ∧
    ∀ j, WireOpening.linear (encoding sel.field).cast
      (GoldSound.weights P c h sel p.schedule p.u j) (body r bs) =
        (p.reply r bs).get (MaskedAD.slot j) := by
  obtain ⟨rest,op⟩ := p.opening
  exact answers r p.schedule valid p.valid p.count p.u
    (p.valid.outside p.u (by rw [op]; simp)) bs len

-- The first disclosed reply supplies both the Goldilocks requests
-- and the five field claims reconstructed by the late verifier.
theorem observed (valid : Valid P) (bs : List Coin) (len : bs.length = 3*h)
    (m : MaskedView.Space p.schedule.n p.xs) :
    let v := p.late r (p.reduced bs) m
    v.wires.2.head? = some (p.reply r bs) ∧
    (∀ j, WireOpening.linear (encoding sel.field).cast
      (GoldSound.weights P c h sel p.schedule p.u j) (body r bs) =
        (first v).get (MaskedAD.slot j)) ∧
    p.claim v = HonestFri.claims
      (MaskedView.read p.schedule r (encoding sel.field) (p.reduced bs)) p.u := by
  intro v
  refine ⟨?_,?_,p.claims r bs m⟩
  · obtain ⟨rest,op⟩ := p.opening
    simp [v,late,MaskedView.actual,MaskedWire.observe,PaddingMask.Schedule.branch,op,reply]
  · unfold v
    rw [p.head]
    exact (p.opening_eq r valid bs len).2

def plan (a : Reply (Residue sel.field)) : EarlyMixedView.Plan F E Column :=
  ⟨p.base,p.inclusion,GoldSample.statement P c h sel p.schedule p.u a,
    p.reserve,p.cols,p.rules,p.mix⟩

-- Only the residual depends on the reply. The two sample spaces and
-- the type of the observer are independent of it.
abbrev shape := p.plan ⟨0,0,0⟩
abbrev Draws := p.shape.Draws
abbrev Masks := p.shape.Masks
abbrev Ask := Trace sel → p.shape.Ask
abbrev Data (F : Type) := EarlyView.Data F Column

structure Randomness where
  coins : List p.Draws
  masks : List p.Masks
  once : coins.Nodup
  full : ∀ u, u ∈ coins
  unique : masks.Nodup
  all : ∀ v, v ∈ masks

def Honest (bs : List Coin) (z : Data F) :=
  let a := p.plan (p.reply r bs)
  ∀ draw : p.Draws,
    (∀ j, (fun x => EarlyView.read p.base a.s.bytes p.reserve z draw x (.bit j)) =
      EarlyMasked.first p.base (EarlyGeometry.depth a.w) (EarlyGeometry.h p.base a.w)
        (body r bs) (fun i j => EarlyView.pad a.s.bytes p.reserve draw i (.bit j)) j) ∧
    EarlyAgreement.Valid a.n (EarlyGeometry.g p.base a.w) a.R
      (fun i x => EarlyView.read p.base a.s.bytes p.reserve z draw x i)

variable (rand : p.Randomness)

include rand in
theorem witness (valid : Valid P) (bs : List Coin) (len : bs.length = 3*h) :
    ∃ z : Data F, p.Honest r bs z := by
  have short := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  have hit := p.opening_eq r valid bs len
  have size (j) : (GoldSound.weights P c h sel p.schedule p.u j).length =
      GoldOpening.size P c h :=
    (GoldOpening.shape P c p.count (encoding sel.field).cast p.u j).1
  obtain ⟨z,good,_⟩ := EarlyView.honest512 p.base (GoldOpening.size P c h) p.reserve
    (fun _ _ => none) p.limit p.room sel.field (GoldSound.weights P c h sel p.schedule p.u)
    (fun j => (p.reply r bs).get (MaskedAD.slot j)) short size (body r bs) hit.1 hit.2
    p.steps p.requests p.enough rand.coins rand.once rand.full
  exact ⟨z,good⟩

variable [DecidableEq E] (ask : p.Ask)
abbrev Observation (sel : NativeProjection.Selection) (F E : Type) :=
  Trace sel × (Extraction.Slot → Residue sel.field) × EarlyMixedView.Plan.View F E Column

def attach (v : Trace sel) (ob : EarlyMixedView.Plan.View F E Column) :
    Observation sel F E := (v,p.claim v,ob)

def actual (z : Data F) (v : Trace sel) :=
  let a := p.plan (first v)
  rand.coins.flatMap fun draw => rand.masks.map fun m =>
    p.attach v (a.actual (ask v) p.steps z draw m)

def simulate (m : p.Masks) (draw : p.Draws) (v : Trace sel) :=
  p.attach v ((p.plan (first v)).simulate (ask v) p.steps m draw)

def kernel (v : Trace sel) :=
  rand.masks.flatMap fun m => rand.coins.map fun draw => p.simulate ask m draw v

theorem conditional {bs : List Coin} {z : Data F} (good : p.Honest r bs z)
    (m : MaskedView.Space p.schedule.n p.xs) :
    let v := p.late r (p.reduced bs) m
    (p.actual rand ask z v).Perm (p.kernel rand ask v) := by
  intro v
  let a := p.plan (first v)
  have valid : ∀ draw : p.Draws, EarlyAgreement.Valid a.n (EarlyGeometry.g p.base a.w) a.R
      (fun i x => EarlyView.read p.base a.s.bytes p.reserve z draw x i) := by
    unfold a v
    rw [p.head]
    exact fun draw => (good draw).2
  have perm := (a.uniform p.room z valid (ask v) p.steps
    (by have := p.requests; have := p.enough; change 4 * p.steps ≤ p.reserve; omega)
    rand.coins rand.once rand.full rand.masks rand.unique rand.all).map (p.attach v)
  simpa only [List.map_flatMap,List.map_map,Function.comp_def,actual,kernel,simulate,a] using perm

-- Add an independent draw to both populations before deterministic
-- processing, reordering products without changing the error budget.
private theorem product {X Y Z : Type} {k q : Nat} {xs ys : List X}
    (near : Close k q xs ys) (ms : List Y) (emit : X → Y → Z) :
    Close k q (xs.flatMap fun x => ms.map (emit x)) (ys.flatMap fun y => ms.map (emit y)) := by
  let f := fun m x => emit x m
  have step := FrameView.product near ms f
  have right := FrameView.permute step (MaskedView.swap ms ys f)
  exact (FrameView.permute right.symm (MaskedView.swap ms xs f)).symm

private theorem groups {X Y : Type} (xs : List X) (a b : X → List Y)
    (each : ∀ x ∈ xs, (a x).Perm (b x)) : (xs.flatMap a).Perm (xs.flatMap b) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp each
    exact head.append (ih tail)

-- The full late mixed vector, all scheduled wires and the opened
-- values of the late polynomial mask.
def traces (raw : List (List Coin)) : List (Trace sel) :=
  (raw.map p.reduced).flatMap fun k =>
    (MaskSampler.coefficients sel.field p.schedule.n).map fun cs =>
      p.late r k (MaskSampler.sample p.domain cs)

def reference : List (Trace sel) :=
  (MaskSampler.coefficients sel.field p.schedule.n).flatMap fun cs =>
    (FrameView.reserves p.schedule h).map
      (MaskedView.simulate p.schedule (encoding sel.field) (.retained P c)
        p.xs p.u p.weights MaskedView.noMore 0 (MaskSampler.sample p.domain cs))

omit [DecidableEq E] in
theorem late_close (honest : Record.check P r.inputs = true)
    {raw : List (List Coin)}
    (near : Close (3*h) sel.field.q (raw.map p.reduced) (FrameView.reserves p.schedule h)) :
    Close (3*h) sel.field.q (p.traces r raw) p.reference := by
  obtain ⟨_,start⟩ := p.opening
  obtain ⟨once,full⟩ := FrameView.reserves_uniform p.schedule p.valid p.count
  have lateUniform := MaskSampler.uniform sel.field p.schedule r p.valid start p.order
    honest p.domain p.outside p.width MaskedView.noMore 0 (FrameView.reserves p.schedule h) once full
  exact FrameView.permute (product near (MaskSampler.coefficients sel.field p.schedule.n)
    (fun k cs => p.late r k (MaskSampler.sample p.domain cs))) lateUniform

def population (raw : List (List Coin)) (z : List Coin → Data F) :=
  raw.flatMap fun bs =>
    (MaskSampler.coefficients sel.field p.schedule.n).flatMap fun cs =>
      p.actual rand ask (z bs) (p.late r (p.reduced bs) (MaskSampler.sample p.domain cs))

def simulation := p.reference.flatMap (p.kernel rand ask)

private theorem replace {raw : List (List Coin)} {z : List Coin → Data F}
    (good : ∀ bs ∈ raw, p.Honest r bs (z bs)) :
    (p.population r rand ask raw z).Perm ((p.traces r raw).flatMap (p.kernel rand ask)) := by
  simp only [population,traces,List.flatMap_assoc,List.flatMap_map]
  apply groups
  intro bs mem
  apply groups
  intro cs _
  exact p.conditional r rand ask (good bs mem) (MaskSampler.sample p.domain cs)

-- Any choice of valid active rows made before both polynomial masks
-- and independently of the free cells admits the same simulator.
theorem joint_of_honest (honest : Record.check P r.inputs = true)
    {raw : List (List Coin)} (z : List Coin → Data F)
    (good : ∀ bs ∈ raw, p.Honest r bs (z bs))
    (near : Close (3*h) sel.field.q (raw.map p.reduced) (FrameView.reserves p.schedule h)) :
    Close (3*h) sel.field.q (p.population r rand ask raw z) (p.simulation rand ask) ∧
    Close (3*h) sel.field.q (p.simulation rand ask) (p.population r rand ask raw z) := by
  have perm := p.replace r rand ask good
  have first := p.late_close r honest near
  have extra := product first (rand.masks.flatMap fun m => rand.coins.map (m,·))
    (fun v draw => p.simulate ask draw.1 draw.2 v)
  simp only [List.map_flatMap,List.map_map,Function.comp_def] at extra
  have close := FrameView.permute extra.symm perm.symm
  exact ⟨close.symm,close⟩

theorem joint (valid : Valid P) (honest : Record.check P r.inputs = true)
    {raw : List (List Coin)} (size : ∀ bs ∈ raw, bs.length = 3*h)
    (near : Close (3*h) sel.field.q (raw.map p.reduced) (FrameView.reserves p.schedule h)) :
    ∃ z : List Coin → Data F, (∀ bs, bs.length = 3*h → p.Honest r bs (z bs)) ∧
      Close (3*h) sel.field.q (p.population r rand ask raw z) (p.simulation rand ask) ∧
      Close (3*h) sel.field.q (p.simulation rand ask) (p.population r rand ask raw z) := by
  let z := fun bs : List Coin =>
    if len : bs.length = 3*h then (p.witness r rand valid bs len).choose else fun _ _ => 0
  have good (bs : List Coin) (len : bs.length = 3*h) : p.Honest r bs (z bs) := by
    rw [show z bs = _ from dif_pos len]
    exact (p.witness r rand valid bs len).choose_spec
  exact ⟨z,good,p.joint_of_honest r rand ask honest z (fun bs mem => good bs (size bs mem)) near⟩

-- First compare raw independent 512-bit words in a fixed field.
theorem fixed (valid : Valid P) (honest : Record.check P r.inputs = true) :
    let raw := LateMask.raw (3*h)
    ∃ z : List Coin → Data F, (∀ bs, bs.length = 3*h → p.Honest r bs (z bs)) ∧
      Close (3*h) sel.field.q (p.population r rand ask raw z) (p.simulation rand ask) ∧
      Close (3*h) sel.field.q (p.simulation rand ask) (p.population r rand ask raw z) := by
  apply p.joint r rand ask valid honest (fun _ mem => LateMask.draw_length mem)
  simpa only [LateMask.actual,FrameView.reserves,List.map_map,Function.comp_def,reduced] using
    (LateMask.bound sel.field (3*h)).map (FrameView.reserve p.schedule h)

-- The same header, payload and three reserve columns determine both
-- the preselection input and the early body. The selection hypothesis
-- does not license disclosing its hash, or conditioning further.
theorem selected (valid : Valid P) (honest : Record.check P r.inputs = true)
    (header : Bytes) {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint (3*h) copies (fun bs => header ++ body r bs) worlds) :
    let raw := LateMask.branch (3*h) (fun bs => header ++ body r bs) worlds (some sel)
    ∃ z : List Coin → Data F, (∀ bs, bs.length = 3*h → p.Honest r bs (z bs)) ∧
      Close (3*h) sel.field.q (p.population r rand ask raw z) (p.simulation rand ask) ∧
      Close (3*h) sel.field.q (p.simulation rand ask) (p.population r rand ask raw z) := by
  intro raw
  obtain ⟨_,near,_⟩ := LateMask.selected selector sel (FrameView.reserve p.schedule h)
  apply p.joint r rand ask valid honest
  · intro bs mem
    obtain ⟨pair,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨source,draw,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp inside).1
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact LateMask.draw_length draw
  · simpa only [List.map_map,Function.comp_def,FrameView.reserves,raw,reduced] using near

end Script

#print axioms answers
#print axioms Script.observed
#print axioms Script.conditional
#print axioms Script.fixed
#print axioms Script.selected
end
end No.GoldView

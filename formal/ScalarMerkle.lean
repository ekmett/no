import ScalarView
import SaltedBatch

/- Select the weights after the commitments. The independent labels
   initialize the same roots as the honest salted trees, even though their
   openings come from the actual correlated arithmetic and mask draws. -/
namespace No.SaltedBatch.Schedule
open LateMask
noncomputable section
set_option exponentiation.threshold 520

variable {X Y V A : Type} {k q n : Nat}

-- Both sides draw from fixed populations before applying the public
-- script. The list lengths may differ across sides, but never by script.
private theorem mixture {C : Type} (cs : List C) (xs : List X) (ys : List Y)
    (f : C → X → V) (g : C → Y → V)
    (law : ∀ c, Close k q (xs.map (f c)) (ys.map (g c))) :
    Close k q (FrameView.withMask cs f xs) (FrameView.withMask cs g ys) := by
  intro event
  have sum :
      B * (ys.length * Distance.count (FrameView.withMask cs f xs) event) ≤
      B * (xs.length * Distance.count (FrameView.withMask cs g ys) event) +
      (k*q*xs.length)*ys.length*cs.length := by
    induction cs with
    | nil => simp [FrameView.withMask,Distance.count,Distance.total]
    | cons c cs ih =>
      have one := law c event
      simp only [List.length_map] at one
      unfold FrameView.withMask at *
      rw [List.flatMap_cons,List.flatMap_cons,Proximity.count_append,Proximity.count_append,
        List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      omega
  have len {T : Type} (h : C → T → V) (ts : List T) :
      (FrameView.withMask cs h ts).length = cs.length * ts.length := by
    simp [FrameView.withMask,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  have scale := Nat.mul_le_mul_left cs.length sum
  rw [Nat.mul_add cs.length] at scale
  rw [len,len]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scale

abbrev Roots := List Word
variable (s : Schedule) (cs : List Coins) (xs : List X) (ys : List Y)
  (commitRows : X → Rows) (view : Roots → X → V) (sim : Roots → Y → V)
  (read : V → Rows) (see : Roots → Observer V A n)

def execution :=
  (FrameView.withMask cs Prod.mk xs).flatMap fun (c,x) =>
    s.independent.map fun hidden =>
      let roots := s.commit c (commitRows x) hidden
      s.actual c (commitRows x) hidden (see roots) (view roots x)

def model :=
  (FrameView.withMask cs Prod.mk ys).map fun (c,y) =>
    let roots := s.roots c.labels c.node
    let v := sim roots y
    s.simulator c (read v) (see roots) v

theorem initialized (near : ∀ r, Close k q (xs.map (view r)) (ys.map (sim r)))
    (cover : ∀ r x, x ∈ xs → s.Covers (commitRows x) (read (view r x))) :
    Close 1 (k*q + 2^256*n) (s.execution cs xs commitRows view see)
      (s.model cs ys sim read see) := by
  let labeled := fun c : Coins => s.roots c.labels c.node
  let showView := fun (c : Coins) x => (c,view (labeled c) x)
  let showSim := fun (c : Coins) y => (c,sim (labeled c) y)
  have prior := mixture cs xs ys showView showSim (k:=k) (q:=q) (by
    intro c
    simpa only [List.map_map,showView,showSim,Function.comp_def] using
      (near (labeled c)).map (c,·))
  let expose := fun p : Coins × X => showView p.1 p.2
  have replace : FrameView.withMask cs showView xs =
      (FrameView.withMask cs Prod.mk xs).map expose := by
    simp [FrameView.withMask,expose,List.map_flatMap,Function.comp_def]
  rw [replace] at prior
  let release := fun z : Coins × V => s.simulator z.1 (read z.2) (see (labeled z.1)) z.2
  have ref : s.model cs ys sim read see = (FrameView.withMask cs showSim ys).map release := by
    simp [model,FrameView.withMask,release,showSim,labeled,List.map_flatMap,Function.comp_def]
  rw [ref]
  unfold execution
  simp only [commit_eq]
  apply lift expose (fun p u => s.actual p.1 (commitRows p.2) u
    (see (labeled p.1)) (view (labeled p.1) p.2)) release prior
  intro p hp
  obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact s.observe c _ _ (cover (labeled c) x hx) s.independent_fresh _ _

#print axioms initialized
end
end No.SaltedBatch.Schedule

namespace No.ScalarView.Script
open PrimeField
open PaddingMask (Column)
open SaltedBatch.Schedule (Roots Observer)
open LateMask (Close Coin)
open GoldView.Script (groups product)
noncomputable section

variable {P : Record.Plan} {sel : NativeProjection.Selection}
  {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E]
  (r : Rows.Witness (MaskedSound.layout P)) (p : Script P sel F E)
  (rand : p.Randomness) [DecidableEq E]

-- The late sampler receives the five entries T(u) and three entries
-- R(u) of this same run. The early sampler can see the late transcript.
structure Weights (sel : NativeProjection.Selection) (E : Type) where
  late : Roots → Air.Row (Residue sel.field) → (Column → Residue sel.field) →
    {ws : List (Residue sel.field) // ws.length = 25}
  early : Roots → Late sel → List E

variable (w : Weights sel E) (ask : Roots → p.Ask)
  (z : List Coin → Data F) (data : PaddingMask.Schedule.Data (Residue sel.field))

def setup (roots : Roots) (o : SplitReserve.View (Residue sel.field)) :=
  let ws := w.late roots o.outside o.atOutside
  { p.late with weights := ws.val, width := ws.property }

def trace (roots : Roots) (d : p.late.s.Coins) (bs : List Coin) (M : p.late.Mask) :=
  let k := secret sel bs
  let a := p.setup w roots (p.late.observed data k d)
  a.actual data k d M

def early (roots : Roots) (v : Late sel) :=
  { (p.plan (p.recover v)) with weights := w.early roots v }

abbrev Input := p.late.s.Coins × List Coin × p.late.Mask × p.Draws × p.Masks
abbrev Reference := SplitReserve.View (Residue sel.field) × p.late.Mask × p.Masks × p.Draws

def inputs (raw : List (List Coin)) : List p.Input :=
  p.draws.flatMap fun d => raw.flatMap fun bs => p.vectors.flatMap fun M =>
    rand.coins.flatMap fun draw => rand.masks.map fun m => (d,bs,M,draw,m)

def referenceInputs : List p.Reference :=
  p.reference.flatMap fun o => p.vectors.flatMap fun V =>
    rand.masks.flatMap fun m => rand.coins.map fun draw => (o,V,m,draw)

def emit (roots : Roots) (x : p.Input) : Observation sel F E :=
  let (d,bs,M,draw,m) := x
  let v := p.trace w data roots d bs M
  p.attach v ((p.early w roots v).actual (ask roots v) p.steps (z bs) draw m)

def render (roots : Roots) (v : Late sel) (m : p.Masks) (draw : p.Draws) :=
  p.attach v ((p.early w roots v).simulate (ask roots v) p.steps m draw)

def referenceView (roots : Roots) (x : p.Reference) : Observation sel F E :=
  let (o,V,m,draw) := x
  let v := (p.setup w roots o).release o V.val
  p.render w ask roots v m draw

def response (roots : Roots) (v : Late sel) :=
  rand.masks.flatMap fun m => rand.coins.map (p.render w ask roots v m)

theorem conditional_weights (roots : Roots) (bs : List Coin)
    (honest : p.Represents r data) (good : p.Honest r bs (z bs))
    (d : p.late.s.Coins) (M : p.late.Mask) :
    (rand.coins.flatMap fun draw => rand.masks.map fun m =>
      p.emit w ask z data roots (d,bs,M,draw,m)).Perm
      (p.response rand w ask roots (p.trace w data roots d bs M)) := by
  let o := p.late.observed data (secret sel bs) d
  let v := p.trace w data roots d bs M
  let q := { p with late := p.setup w roots o, mix := w.early roots v }
  let random : q.Randomness := ⟨rand.coins,rand.masks,rand.once,rand.full,rand.unique,rand.all⟩
  exact q.conditional r random (ask roots) honest good d M

def release (roots : Roots) (o : SplitReserve.View (Residue sel.field)) (V : p.late.Mask) :=
  (p.setup w roots o).release o V.val

theorem chosen_weights {raw : List (List Coin)}
    (honest : p.Represents r data) (good : ∀ bs ∈ raw, p.Honest r bs (z bs))
    (near : Close 3 sel.field.q (p.openings data raw) p.reference) (roots : Roots) :
    Close 3 sel.field.q ((p.inputs rand raw).map (p.emit w ask z data roots))
      ((p.referenceInputs rand).map (p.referenceView w ask roots)) := by
  let all := p.vectors.flatMap fun V => rand.masks.flatMap fun m => rand.coins.map fun c => (V,m,c)
  have extra := product near all (fun o draw =>
    p.render w ask roots (p.release w roots o draw.1) draw.2.1 draw.2.2)
  simp only [all,List.map_flatMap,List.map_map,Function.comp_def] at extra
  apply LateMask.Close.symm
  simp only [referenceInputs,List.map_flatMap,List.map_map,Function.comp_def]
  apply FrameView.permute extra.symm
  apply List.Perm.symm
  simp only [inputs,draws,openings,ReserveView.population,FrameView.withMask,
    List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  apply groups
  intro d _
  apply groups
  intro bs mem
  have first := p.conditional_weights r rand w ask z data roots bs honest (good bs mem) d
  apply List.Perm.trans (l₂:=p.vectors.flatMap fun M =>
    p.response rand w ask roots (p.trace w data roots d bs M))
  · exact groups _ _ _ (fun M _ => first M)
  let k := secret sel bs
  let q := p.setup w roots (p.late.observed data k d)
  obtain ⟨_,nd,full⟩ := MaskSampler.exact_space sel.field p.late.cosets.domain
  have shift := q.conditional honest k d p.vectors nd full
  have obs := shift.flatMap_right (p.response rand w ask roots)
  rw [List.flatMap_map,List.flatMap_map] at obs
  exact obs

-- Public row addressing and serialization. The late auxiliary batch
-- contains M(x) and all three R(λx) entries at the same position.
inductive Cell (Q F : Type) where
  | trace (x : Q)
  | auxiliary (x : Q)
  | bits (x : F)
  | helpers (x : F)
  | mask (x : F)

structure Codec (Q F E : Type) where
  locate : SaltedBatch.Site → Cell Q F
  trace : Air.Row Q → Encoding.Bytes
  auxiliary : Q → (Column → Q) → Encoding.Bytes
  bits : (Fin 8 → F) → Encoding.Bytes
  helpers : (Column → F) → (Column → Fin 8 → F) → Encoding.Bytes
  mask : E → Encoding.Bytes

private def paired : List F → List F
  | x::y::_::_::xs => x :: y :: paired xs
  | _ => []

variable (codec : Codec (Residue sel.field) F E)

def committed (x : p.Input) : SaltedBatch.Rows := fun site =>
  let (d,bs,M,draw,m) := x
  let t := EarlyView.read p.base (GoldSample.bytes P 1) p.reserve (z bs) draw
  match codec.locate site with
  | .trace a => codec.trace (p.late.X data (secret sel bs) d a)
  | .auxiliary a => codec.auxiliary (M.val a) (fun j => p.late.aux d j (p.late.scale*a))
  | .bits a => codec.bits (fun i => t a (.bit i))
  | .helpers a => codec.helpers (fun j => t a (.late j)) (fun j i => t a (.acc j i))
  | .mask a => codec.mask (m.val (p.inclusion.up a))

-- Positions may repeat, but each table is a function of its point.
def reached (o : Observation sel F E) (site : SaltedBatch.Site) :=
  let points := o.2.2.2.2.1.1
  match codec.locate site with
  | .trace a | .auxiliary a => a ∈ p.late.samples
  | .bits a | .helpers a => a ∈ points
  | .mask a => a ∈ paired points

open Classical in
def read (o : Observation sel F E) : SaltedBatch.Rows := fun site =>
  let late := o.1
  let gold := o.2.2.2
  let xs := gold.2.1.1
  let rows := xs.zip gold.2.1.2
  let cell : Option Encoding.Bytes := match codec.locate site with
    | .trace a => (List.lookup a late.1.samples).map fun row => codec.trace row.1
    | .auxiliary a => do
      let row ← List.lookup a late.1.samples
      let mask ← List.lookup a late.2.2
      return codec.auxiliary mask row.2
    | .bits a => (List.lookup a rows).map fun row => codec.bits (fun i => row (.bit i))
    | .helpers a => (List.lookup a rows).map fun row =>
      codec.helpers (fun j => row (.late j)) (fun j i => row (.acc j i))
    | .mask a => ((paired xs).zip gold.2.2).lookup a |>.map codec.mask
  cell.getD []

private theorem found {U V : Type} [DecidableEq U] {a : U} {xs : List U}
    (f : U → V) (mem : a ∈ xs) :
    (xs.map fun x => (x,f x)).lookup a = some (f a) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : a = x
    · simp [eq]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih ((List.mem_cons.mp mem).resolve_left eq)]

private theorem zipped {U V : Type} [DecidableEq U] {a : U} {xs : List U}
    (f : U → V) (mem : a ∈ xs) : (xs.zip (xs.map f)).lookup a = some (f a) := by
  have h : xs.zip (xs.map f) = xs.map (fun x => (x,f x)) := by
    clear mem
    induction xs <;> simp_all
  rw [h]
  exact found f mem

omit [DecidableEq E] in
private theorem masks (a : EarlyMixedView.Plan F E Column) (m : E → E) (xs : List F) :
    a.opened m xs = (paired xs).map (fun x => m (a.ι.up x)) := by
  rcases xs with _|⟨x,_|⟨y,_|⟨y',_|⟨z',xs⟩⟩⟩⟩ <;> try rfl
  rw [EarlyMixedView.Plan.opened,paired,masks a m xs]
  rfl
termination_by xs

open Classical in
theorem point (roots : Roots) (x : p.Input) (a : SaltedBatch.Site)
    (ok : p.reached codec (p.emit w ask z data roots x) a) :
    p.committed z data codec x a = read codec (p.emit w ask z data roots x) a := by
  rcases x with ⟨d,bs,M,draw,m⟩
  let t := EarlyView.read p.base (GoldSample.bytes P 1) p.reserve (z bs) draw
  let late := p.trace w data roots d bs M
  let early := p.early w roots late
  let points := (p.emit w ask z data roots (d,bs,M,draw,m)).2.2.2.2.1.1
  have mask : (p.emit w ask z data roots (d,bs,M,draw,m)).2.2.2.2.2 =
      (paired points).map (fun x => m.val (p.inclusion.up x)) :=
    masks early m.val points
  have trace : (p.emit w ask z data roots (d,bs,M,draw,m)).1.1.samples =
      p.late.samples.map fun a =>
        (a,p.late.X data (secret sel bs) d a,fun j => p.late.aux d j (p.late.scale*a)) :=
    congrArg SplitReserve.View.samples (p.late.observations data (secret sel bs) d)
  have aux : (p.emit w ask z data roots (d,bs,M,draw,m)).1.2.2 =
      p.late.samples.map (fun a => (a,M.val a)) := rfl
  have rows : (p.emit w ask z data roots (d,bs,M,draw,m)).2.2.2.2.1.2 = points.map t := rfl
  cases site : codec.locate a <;> simp only [committed,read,reached,site] at ok ⊢
  · rw [trace,found _ ok]; rfl
  · rw [trace,aux,found _ ok]
    simp [found _ ok]
  · rw [rows,zipped t ok]; rfl
  · rw [rows,zipped t ok]; rfl
  · rw [mask,zipped _ ok]; rfl

variable {A : Type} {n : Nat} (s : SaltedBatch.Schedule)
  (background : SaltedBatch.Key → SaltedBatch.Word) (node : SaltedBatch.Parents)
  (see : Roots → Observer (Observation sel F E) A n)

-- The fixed Merkle indices must request only points actually opened by
-- the script. In particular a rotation does not disclose the mask there.
def Sampled (raw : List (List Coin)) :=
  ∀ roots x, x ∈ p.inputs rand raw →
    ∀ i, s.live i → s.shown i → p.reached codec (p.emit w ask z data roots x) i

def Private (raw : List (List Coin)) :=
  let coins := s.draws background node
  Close 1 (3*sel.field.q + 2^256*n)
    (s.execution coins (p.inputs rand raw) (p.committed z data codec) (p.emit w ask z data) see)
    (s.model coins (p.referenceInputs rand) (p.referenceView w ask) (read codec) see)

theorem salted {raw : List (List Coin)}
    (honest : p.Represents r data) (good : ∀ bs ∈ raw, p.Honest r bs (z bs))
    (near : Close 3 sel.field.q (p.openings data raw) p.reference)
    (sampled : p.Sampled rand w ask z data codec s raw) :
    p.Private rand w ask z data codec s background node see raw := by
  apply s.initialized _ _ _ _ _ _ _ _ (p.chosen_weights r rand w ask z data honest good near)
  intro roots x hx i live shown
  exact p.point w ask z data codec roots x i (sampled roots x hx i live shown)

theorem salted_fixed
    (honest : p.Represents r data) (good : ∀ bs, bs.length = 3 → p.Honest r bs (z bs))
    (sampled : p.Sampled rand w ask z data codec s (LateMask.raw 3)) :
    p.Private rand w ask z data codec s background node see (LateMask.raw 3) :=
  p.salted r rand w ask z data codec s background node see honest
    (fun bs mem => good bs (LateMask.draw_length mem))
    (ReserveView.fixed _ _ _ _ _ p.late.layout data).1 sampled

-- Field selection uses the existing one-input premise. The Merkle
-- labels here are independent of that selection and of the input.
theorem salted_selected
    (honest : p.Represents r data) (good : ∀ bs, bs.length = 3 → p.Honest r bs (z bs))
    (header : Encoding.Bytes) {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint 3 copies (fun bs => header ++ GoldView.body r bs) worlds) :
    let raw := LateMask.branch 3 (fun bs => header ++ GoldView.body r bs) worlds (some sel)
    p.Sampled rand w ask z data codec s raw →
      p.Private rand w ask z data codec s background node see raw := by
  let head := header ++ RetainedRecord.encodeFor (Compare.compile P) (CompareWidths.profile P).allow
    (CompareWidths.profile P).bytes (Record.values r.words)
  have input : (fun bs => header ++ GoldView.body r bs) = ReserveView.input head := by
    funext bs
    rw [GoldView.body,ReserveView.input,← List.append_assoc]
  rw [input] at selector ⊢
  intro raw sampled
  apply p.salted r rand w ask z data codec s background node see honest _
    (ReserveView.selected sel _ _ _ _ _ p.late.layout data head selector).1 sampled
  intro bs mem
  obtain ⟨pair,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨source,draw,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp inside).1
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  exact good _ (LateMask.draw_length draw)

#print axioms point
#print axioms conditional_weights
#print axioms chosen_weights
#print axioms salted_fixed
#print axioms salted_selected
end
end No.ScalarView.Script

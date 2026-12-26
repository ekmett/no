import FoldedScaled
import ScalarMerkle
import AdaptiveBatch

/- For each public root list, choose a policy for the late batch.
   Its released view selects the early weights and the early observer.
   Input distributions are fixed before applying these functions. -/
namespace No.AdaptiveMerkle
open ScalarView ScalarView.Script AdaptiveScaled PrimeField
open GoldView.Script (groups product)
open SaltedBatch.Schedule (Roots Observer)
open LateMask (Close Coin)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {sel : NativeProjection.Selection}
  {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E]
  (r : Rows.Witness (MaskedSound.layout P)) (p : Script P sel F E)
  (rand : p.Randomness) [DecidableEq E]
  (policy : Roots → Policy p.late) (early : Roots → Late sel → List E)
  (ask : Roots → p.Ask) (z : List Coin → Data F)
  (data : PaddingMask.Schedule.Data (Residue sel.field))

def choices : Weights sel E where
  late roots a b := ⟨(policy roots).weights (a,b),(policy roots).width _⟩
  early := early

def emit (roots : Roots) (x : p.Input) : Observation sel F E :=
  let (d,bs,M,draw,m) := x
  let v := (policy roots).actual data (secret sel bs) d M
  let a := p.early (choices p policy early) roots v
  p.attach v (a.actual (ask roots v) p.steps (z bs) draw m)

-- At a fixed late draw the selected sample list is now known, so
-- the early observer may be simulated conditional on the entire view.
theorem conditional (roots : Roots) (bs : List Coin) (honest : p.Represents r data)
    (good : p.Honest r bs (z bs)) (d : p.late.s.Coins) (M : p.late.Mask) :
    (rand.coins.flatMap fun draw => rand.masks.map fun m =>
      emit p policy early ask z data roots (d,bs,M,draw,m)).Perm
      (p.response rand (choices p policy early) ask roots
        ((policy roots).actual data (secret sel bs) d M)) := by
  let v := (policy roots).actual data (secret sel bs) d M
  let q := { p with late := (policy roots).setup (head v.1) v.2.1 }
  let random : q.Randomness := ⟨rand.coins,rand.masks,rand.once,rand.full,rand.unique,rand.all⟩
  exact q.conditional_weights r random (choices p policy early) ask z data roots bs honest good d M

abbrev Reference := p.late.Mask × SplitReserve.Seed (Residue sel.field) ×
  p.late.s.Coins × p.Masks × p.Draws

def samples : List (Reference p) :=
  p.vectors.flatMap fun V => (ReserveView.seeds sel.field).flatMap fun k =>
    p.draws.flatMap fun d => rand.masks.flatMap fun m => rand.coins.map fun c => (V,k,d,m,c)

def simulate (roots : Roots) (x : Reference p) :=
  let (V,k,d,m,c) := x
  let v := (policy roots).translated (fun _ _ => 0) k d V.val
  p.render (choices p policy early) ask roots v m c

theorem arithmetic {raw : List (List Coin)} (honest : p.Represents r data)
    (good : ∀ bs ∈ raw, p.Honest r bs (z bs))
    (near : Close 3 sel.field.q (raw.map (secret sel)) (ReserveView.seeds sel.field))
    (roots : Roots) :
    Close 3 sel.field.q ((p.inputs rand raw).map (emit p policy early ask z data roots))
      ((samples p rand).map (simulate p policy early ask roots)) := by
  let w := choices p policy early
  let respond := p.response rand w ask roots
  let all := rand.masks.flatMap fun m => rand.coins.map fun c => (m,c)
  have step := product ((policy roots).reduced honest near) all
    (fun v draw => p.render w ask roots v draw.1 draw.2)
  simp only [all,Policy.reference,Policy.simulation,Policy.tapes,List.flatMap_assoc,
    List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def] at step
  apply LateMask.Close.symm
  simp only [samples,List.map_flatMap,List.map_map,Function.comp_def]
  apply FrameView.permute step.symm
  apply List.Perm.symm
  let kernel := fun (c : p.late.s.Coins × List Coin) =>
    p.vectors.flatMap fun M => respond ((policy roots).actual data (secret sel c.2) c.1 M)
  have swap := (MaskedView.swap p.draws raw Prod.mk).flatMap_right kernel
  apply List.Perm.trans _ (List.Perm.trans swap _)
  · simp only [inputs,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def]
    apply groups
    intro d _
    apply groups
    intro bs mem
    exact groups _ _ _ (fun M _ => conditional r p rand policy early ask z data roots bs
      honest (good bs mem) d M)
  · simp only [AdaptiveScaled.Policy.population,AdaptiveScaled.Policy.real,
      AdaptiveScaled.Policy.tapes,List.flatMap_assoc,List.flatMap_map,
      Function.comp_def]
    exact .refl _

variable (codec : Codec (Residue sel.field) F E)

def reached (roots : Roots) (o : Observation sel F E) (i : SaltedBatch.Site) :=
  let q := { p with late := (policy roots).setup (head o.1.1) o.1.2.1 }
  q.reached codec o i

theorem point (roots : Roots) (x : p.Input) (i : SaltedBatch.Site)
    (hit : reached p policy codec roots (emit p policy early ask z data roots x) i) :
    p.committed z data codec x i =
      Script.read codec (emit p policy early ask z data roots x) i := by
  rcases x with ⟨d,bs,M,draw,m⟩
  let v := (policy roots).actual data (secret sel bs) d M
  let q := { p with late := (policy roots).setup (head v.1) v.2.1 }
  exact q.point (choices p policy early) ask z data codec roots (d,bs,M,draw,m) i hit

-- A concrete candidate list for each tree consists of exactly the
-- legal addresses whose arithmetic cells occur in this public view.
variable (s : SaltedBatch.Schedule)

open Classical in
def indices (roots : Roots) (v : Observation sel F E) (t : SaltedBatch.Tag) :=
  (List.range (2^s.height t)).filter fun i => decide (reached p policy codec roots v (t,i))

omit [DecidableEq E] in
theorem indices_iff (roots : Roots) (v : Observation sel F E) (t : SaltedBatch.Tag) (i : Nat) :
    i ∈ indices p policy codec s roots v t ↔
      i < 2^s.height t ∧ reached p policy codec roots v (t,i) := by
  simp [indices]

-- Public parameters can determine the weights and the signed sample
-- indices independently for every root list. The late mask and
-- the early coins are still fresh draws in the indicated products.
theorem fixed (honest : p.Represents r data)
    (good : ∀ bs, bs.length = 3 → p.Honest r bs (z bs)) (roots : Roots) :
    Close 3 sel.field.q ((p.inputs rand (LateMask.raw 3)).map (emit p policy early ask z data roots))
      ((samples p rand).map (simulate p policy early ask roots)) := by
  have near := (LateMask.bound sel.field 3).map ReserveView.triple
  rw [LateMask.actual,List.map_map] at near
  exact arithmetic r p rand policy early ask z data honest
    (fun bs mem => good bs (LateMask.draw_length mem)) near roots

theorem selected (honest : p.Represents r data)
    (good : ∀ bs, bs.length = 3 → p.Honest r bs (z bs))
    (header : Encoding.Bytes) {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint 3 copies (fun bs => header ++ GoldView.body r bs) worlds)
    (roots : Roots) :
    let raw := LateMask.branch 3 (fun bs => header ++ GoldView.body r bs) worlds (some sel)
    Close 3 sel.field.q ((p.inputs rand raw).map (emit p policy early ask z data roots))
      ((samples p rand).map (simulate p policy early ask roots)) := by
  obtain ⟨_,near,_⟩ := LateMask.selected selector sel ReserveView.triple
  rw [List.map_map] at near
  apply arithmetic r p rand policy early ask z data honest _ near roots
  intro bs mem
  obtain ⟨pair,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨source,draw,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp inside).1
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  exact good _ (LateMask.draw_length draw)

-- Requests can use the public roots and observations, including the
-- early adaptive responses. They must stay within the disclosed rows.
structure Openings where
  pick : Roots → Observation sel F E → s.Choice
  within : ∀ roots o t, t ∈ s.trees → (pick roots o).ids t ⊆ indices p policy codec s roots o t

def all : Openings p policy codec s where
  pick roots o := ⟨indices p policy codec s roots o,fun t _ i hit =>
    ((indices_iff p policy codec s roots o t i).mp hit).1⟩
  within _ _ _ _ := List.Subset.refl _

variable {A : Type} {n : Nat}
  (background : SaltedBatch.Key → SaltedBatch.Word) (node : SaltedBatch.Parents)
  (see : Roots → Observer (Observation sel F E) A n)
  (openings : Openings p policy codec s)

def Private (raw : List (List Coin)) :=
  let coins := s.draws background node
  Close 1 (3*sel.field.q + 2^256*n)
    (s.adaptive_execution coins (p.inputs rand raw) (p.committed z data codec)
      (emit p policy early ask z data) see openings.pick)
    (s.adaptive_model coins (samples p rand) (simulate p policy early ask)
      (Script.read codec) see openings.pick)

theorem salted {raw : List (List Coin)} (near : ∀ roots,
    Close 3 sel.field.q ((p.inputs rand raw).map (emit p policy early ask z data roots))
      ((samples p rand).map (simulate p policy early ask roots))) :
    Private p rand policy early ask z data codec s background node see openings raw := by
  apply s.adaptive_initialized _ _ _ _ _ _ _ _ _ near
  intro roots x _ i live shown
  apply point p policy early ask z data codec roots x i
  have legal := openings.within roots (emit p policy early ask z data roots x) i.1 live.1 shown
  exact ((indices_iff _ _ _ _ _ _ _ _).mp legal).2

theorem salted_fixed (honest : p.Represents r data)
    (good : ∀ bs, bs.length = 3 → p.Honest r bs (z bs)) :
    Private p rand policy early ask z data codec s background node see openings (LateMask.raw 3) :=
  salted p rand policy early ask z data codec s background node see openings
    (fixed r p rand policy early ask z data honest good)

theorem salted_selected (honest : p.Represents r data)
    (good : ∀ bs, bs.length = 3 → p.Honest r bs (z bs))
    (header : Encoding.Bytes) {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint 3 copies (fun bs => header ++ GoldView.body r bs) worlds) :
    Private p rand policy early ask z data codec s background node see openings
      (LateMask.branch 3 (fun bs => header ++ GoldView.body r bs) worlds (some sel)) :=
  salted p rand policy early ask z data codec s background node see openings
    (selected r p rand policy early ask z data honest good header selector)

-- The representations of the record are chosen before any roots,
-- queries, disclosure policy or external observer. Only the three raw
-- words can influence the choice of early witness.
theorem joint (valid : RetainedRecord.Valid P)
    (checked : Record.check (Compare.compile P) r.inputs = true) :
    ∃ data z, p.Represents r data ∧ (∀ bs, bs.length = 3 → p.Honest r bs (z bs)) ∧
      ∀ policy early ask codec s background node (A : Type) (n : Nat)
        (see : Roots → Observer (Observation sel F E) A n) (ops : Openings p policy codec s),
        Private p rand policy early ask z data codec s background node see ops (LateMask.raw 3) ∧
        ∀ header copies worlds,
          LateMask.Joint 3 copies (fun bs => header ++ GoldView.body r bs) worlds →
          Private p rand policy early ask z data codec s background node see ops
            (LateMask.branch 3 (fun bs => header ++ GoldView.body r bs) worlds (some sel)) := by
  obtain ⟨data,bridge⟩ := p.late.represent (encoding sel.field) r p.order checked
  let z := fun bs : List Coin =>
    if len : bs.length = 3 then (p.witness r rand valid bs len).choose else fun _ _ => 0
  have good (bs : List Coin) (len : bs.length = 3) : p.Honest r bs (z bs) := by
    rw [show z bs = _ from dif_pos len]
    exact (p.witness r rand valid bs len).choose_spec
  refine ⟨data,z,bridge,good,?_⟩
  intro policy early ask codec s background node A n see ops
  exact ⟨salted_fixed r p rand policy early ask z data codec s background node see ops bridge good,
    fun header _ _ selector => salted_selected r p rand policy early ask z data codec s
      background node see ops bridge good header selector⟩

#print axioms conditional
#print axioms arithmetic
#print axioms point
#print axioms indices_iff
#print axioms salted_fixed
#print axioms salted_selected
#print axioms joint
end
end No.AdaptiveMerkle

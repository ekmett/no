import SingleRelease
import GoldPaddedInput
import GoldPaddedPrior
import NativeHeader

/- The writer samples the Goldilocks prefix, then one native block,
   then the Goldilocks suffix. Prepare a table of native blocks before
   reading any labels. Only the selected coordinate is consumed. -/
namespace No.GoldWriterSpace
open Classical Encoding
open NativeProjection (Selection)
open ProtectedPrefix (rows layout)
open ProtectedSetup (Limits Chosen script)
open ProtectedCausal (Tape)
open SingleRelease (Source Space Allocated)
open LinkedComplete (Field)
open Goldilocks (F)
open ProverBytes.Draw (copiesOf)
noncomputable section
set_option exponentiation.threshold 520

abbrev Table := (sel : Selection) → List (Field sel)
abbrev Keys := {xs // xs ∈ LateMask.raw 3}

def native (P : Record.Plan) (sel : Selection) :=
  LateMask.ideal sel.field (2*rows P + 3*GoldRequest.spares P)
def bits (P : Record.Plan) := LateMask.ideal Goldilocks.modulus (ProtectedBytes.firstCount P)
def tail (P : Record.Plan) := LateMask.ideal Goldilocks.modulus (ProtectedBytes.remaining P)

def Relevant (sel : Selection) := ∃ h pin, NativeProjection.First h pin sel

structure Supply (P : Record.Plan) where
  tables : List Table
  live : 0 < tables.length
  projects : ∀ sel, Relevant sel → ∃ m, 0 < m ∧
    (tables.map fun f => f sel).Perm (copiesOf m (native P sel))

variable {P : Record.Plan}

theorem Supply.present (s : Supply P) (sel : Selection) (relevant : Relevant sel)
    (f : Table) (mem : f ∈ s.tables) : f sel ∈ native P sel := by
  obtain ⟨m,_,law⟩ := s.projects sel relevant
  obtain ⟨vs,copies,hit⟩ := List.mem_flatten.mp (law.mem_iff.mp (List.mem_map_of_mem mem))
  rw [(List.mem_replicate.mp copies).2] at hit
  exact hit

private def candidate (i : Nat) (bs : Bytes) : Option Selection :=
  let k := CandidateMask.key (decode (bs.take 16))
  let a := decode (bs.drop 16)
  match ok : PrimeCheck.test k a with
  | none => none
  | some w => some ⟨i,k,a,w,ok⟩

-- Symbolic finite support. It is fixed before any public or private
-- draw and includes every possible successful counter and digest.
private noncomputable def fields : List Selection :=
  (List.range NativeProjection.limit).flatMap fun i =>
    (ProverBytes.tape 32).filterMap (candidate i)

private theorem covered {sel : Selection} (ok : Relevant sel) : sel ∈ fields := by
  obtain ⟨hash,pin,lt,hit,_⟩ := ok
  let b := hash.shake ("No/projection/254/v1".toUTF8.data.toList ++
    (pin ++ little 4 sel.counter)) 32
  obtain ⟨_,size,result⟩ := Option.bind_eq_some_iff.mp hit
  have len : b.length = 32 := by simpa [guard,b] using size
  refine List.mem_flatMap.mpr ⟨sel.counter,List.mem_range.mpr lt,
    List.mem_filterMap.mpr ⟨b,len ▸ ProverBytes.all b,?_⟩⟩
  obtain ⟨i,k,a,w,pass⟩ := sel
  dsimp only at result
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
  dsimp only [candidate,b]
  split
  · rename_i no
    rw [pass] at no
    contradiction
  · rename_i yes
    have same := Option.some.inj (yes.symm.trans pass)
    subst w; rfl

private theorem ideal_live (Q : PrimeField.Modulus) (n : Nat) :
    0 < (LateMask.ideal Q n).length := by
  rw [LateMask.ideal,Sampling.total,List.length_finRange]
  exact Nat.pow_pos (by have := Q.prime.1; omega)

theorem supply (P : Record.Plan) : Nonempty (Supply P) := by
  obtain ⟨ts,live,law⟩ := ProtectedTapes.tables (B:=fun sel : Selection => List (Field sel))
    (native P) (fun sel => ideal_live sel.field _) fields
  exact ⟨ts,live,fun sel h => law sel (covered h)⟩

private theorem uniform_field (q : Nat) : FreshDraw.Fresh (List.finRange q) id q := by
  have nd : (List.finRange q).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp [Fin.ext_iff,Nat.ne_of_lt lt]
  intro a
  rw [List.length_finRange]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Distance.unique nd (by grind)))
  simp

-- Every certified field has at least one legal outside point. This
-- witness supplies a domain proof even on branches where the actual
-- outside sampler refuses. The sampled table does not depend on it.
theorem chosen (lim : Limits P) (sel : Selection) : ∃ u, Chosen P sel u := by
  have pos : 2 ≤ rows P := Nat.le_max_left ..
  have cap := lim.native
  obtain ⟨z,hit⟩ := NativeHeader.shift_exists sel (d:=4*rows P) (by omega) (by omega)
  obtain ⟨nz,apart⟩ := LinkedComplete.shifted (k:=GoldRequest.active P+2049) cap hit
  have shift : ProtectedSetup.shift P sel = z := by simp [ProtectedSetup.shift,layout,hit]
  have short : 2^253 < sel.field.q :=
    (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1
  let all : List (Field sel) := List.finRange sel.field.q
  have len : all.length = sel.field.q := List.length_finRange
  have fresh : FreshDraw.Fresh all id sel.field.q := uniform_field _
  by_cases yes : ∃ u, TwoCoset.eligible (rows P) z (ProtectedSetup.scale P sel) u
  · obtain ⟨u,good⟩ := yes
    exact ⟨u,by rwa [shift],by rwa [shift],by rwa [shift]⟩
  have bound := TwoCoset.excluded z (ProtectedSetup.scale P sel) fresh (by omega : 0 < rows P)
  rw [← Distance.filter_count,List.filter_eq_self.mpr (by
    intro x _
    simp only [decide_eq_true_eq]; exact fun bad => yes ⟨x,bad⟩),len] at bound
  have := Nat.le_of_mul_le_mul_right bound (by omega)
  omega

variable (lim : Limits P) {sel : Selection} {u : Field sel}

-- The script parameter disappears from every early coordinate.
-- Keep the exact bit prefix even if no selection can be constructed.
private def gold (xs : List F) :
    ProtectedSelection.PriorDraw P 2048 × ProtectedCausal.EarlyMask P :=
  if h : Nonempty Selection then
    ProtectedTape.read (script lim (chosen lim (Classical.choice h)).choose_spec) xs
  else
    (fun c i => match c with
      | .bit j => xs[8*(i.val.val-ProtectedTape.body P)+j.val]?.getD 0
      | _ => 0,
      ⟨fun _ => 0,⟨_,Polynomial.const _ 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩)

private theorem gold_eq (ok : Chosen P sel u) (xs : List F) :
    gold lim xs = ProtectedTape.read (script lim ok) xs := by
  rw [gold,dif_pos (show Nonempty Selection from ⟨sel⟩)]
  apply Prod.ext
  · funext j i
    simp only [ProtectedTape.read,ProtectedTape.offset,ProtectedTape.bits,ProtectedTape.helpers,
      ProtectedTape.n,ScalarView.Script.w,ProtectedSetup.script]
  · apply congrArg (MaskSampler.sample (ProtectedRandom.domain (script lim ok)))
    apply Subtype.ext
    apply congrArg List.ofFn
    funext i
    simp only [ProtectedTape.coefficient,ProtectedTape.position,ProtectedTape.free,ProtectedTape.bits,
      ProtectedTape.helpers,ProtectedTape.sums,ProtectedTape.n,ScalarView.Script.w,ProtectedSetup.script]

def build (keys : Keys) (bits tail : List F) (f : Table) : Tape P :=
  let g := gold lim (bits ++ tail)
  let late := fun sel => GoldLateCoins.decode (script lim (chosen lim sel).choose_spec) (f sel)
  ⟨keys.val,keys.property,g.1,fun sel => (late sel).1,fun sel => (late sel).2,g.2⟩

theorem input (keys : Keys) (bits tail : List F) (f : Table) (ok : Chosen P sel u) :
    (build lim keys bits tail f).input lim ok =
      GoldPadded.input lim ok keys.val (f sel) (bits++tail) := by
  rw [build,gold_eq lim ok]
  rfl

def population (s : Supply P) : List (Tape P) :=
  (LateMask.raw 3).attach.flatMap fun keys => (bits P).flatMap fun pre =>
    (tail P).flatMap fun post => s.tables.map (build lim keys pre post)

theorem prior (keys : Keys) (pre post : List F) (f : Table)
    (size : pre.length = ProtectedBytes.firstCount P) :
    ∀ j i, (build lim keys pre post f).prior (.bit j) i =
      pre[8*(i.val.val-ProtectedTape.body P)+j.val]?.getD 0 := by
  intro j i
  have lt : 8*(i.val.val-ProtectedTape.body P)+j.val < pre.length := by
    rw [size,ProtectedBytes.firstCount,ProtectedBytes.earlyRows,← GoldPaddedPrior.depth_eq]
    have hi := i.val.isLt
    change i.val.val < 2^EarlyGeometry.depth (GoldPaddedPrior.width P) at hi
    have low := i.property
    change ProtectedTape.body P ≤ i.val.val at low
    omega
  unfold build
  rw [gold]
  split <;> exact congrArg (fun o : Option F => o.getD 0) (List.getElem?_append_left lt)

private def pads (P : Record.Plan) :=
  (bits P).flatMap fun pre => (tail P).map (pre ++ ·)

private theorem pad_perm (ok : Chosen P sel u) :
    let p := script lim ok
    let rand := ProtectedRandom.draws p
    ((pads P).map (ProtectedTape.read p)).Perm
      (rand.coins.flatMap fun c => rand.masks.map (c,·)) := by
  have h := ProtectedTape.uniform (script lim ok)
  have size : ProtectedTape.count (script lim ok) =
      ProtectedBytes.firstCount P + ProtectedBytes.remaining P := by
    have eq : ProtectedBytes.earlyRows P = ProtectedTape.n (script lim ok) :=
      congrArg (2^·) (GoldPaddedPrior.depth_eq P).symm
    rw [ProtectedTape.count_eq,ProtectedBytes.remaining,ProtectedBytes.firstCount,eq]
    omega
  rw [size,FrameView.split_draws] at h
  exact h

private theorem native_perm (ok : Chosen P sel u) :
    let p := script lim ok
    ((native P sel).map (GoldLateCoins.decode p)).Perm
      (p.draws.flatMap fun d => p.vectors.map (d,·)) := by
  have h := GoldLateCoins.perm (script lim ok)
  have size : GoldLateCoins.count (script lim ok) = 2*rows P + 3*GoldRequest.spares P := by
    change 2*((layout P).late sel).n + 3*((layout P).late sel).reserve.length = _
    rw [ProtectedSetup.count,(ProtectedDraws.Profile.sizes P sel).2]
  rw [size] at h
  exact h

theorem bits_row {p : ProtectedPrefix.Prefix} (d : OrdinaryPrivacy.Setup p P)
    (w : OrdinaryPrivacy.RecordInput P) (keys : Keys) (bits tail : List F)
    (f : Table) (salts labels : SaltedBatch.Salts) (sel : Selection)
    (size : bits.length = ProtectedBytes.firstCount P)
    (i : Nat) (hi : i < 2^(ProtectedPrefix.gold P+2)) :
    (OrdinaryPrivacy.prior d w (build d.plan.limits keys bits tail f) salts).rows labels
        (SaltedMerkle.Tree.bits.tag,i) =
      (GoldEnvelope.geometry p sel d.nonce d.plan.limits).header .bits ++
        GoldMerkle.early.emit
          (GoldPaddedPrior.bits P (GoldPaddedPrior.payload P w.r.words keys.val) bits i) := by
  have hit := GoldPaddedPrior.bits_eq d.plan.limits w
    (LateMask.draw_length keys.property) size
    (build d.plan.limits keys bits tail f).prior (prior d.plan.limits keys bits tail f size)
    i hi
  rw [hit]
  rfl

-- The unused field entries contribute only a common multiplicity.
-- After projecting one entry the writer order agrees with the input
-- law already used by the arithmetic simulation.
theorem projection (s : Supply P) (relevant : Relevant sel) (ok : Chosen P sel u) :
    let p := script lim ok
    ∃ m, 0 < m ∧
      ((population lim s).map (fun t => t.input lim ok)).Perm
        (copiesOf m (p.inputs (ProtectedRandom.draws p) (LateMask.raw 3))) := by
  intro p
  let rand := ProtectedRandom.draws p
  let ms := p.draws.flatMap fun d => p.vectors.map (d,·)
  let gs := (pads P).map (ProtectedTape.read p)
  let ks := (LateMask.raw 3).attach
  let shared := ks.flatMap fun k => gs.map (k,·)
  let select := fun f : Table => GoldLateCoins.decode p (f sel)
  let merge := fun (e : Keys × p.Draws × p.Masks) (a : p.late.s.Coins × p.late.Mask) =>
    (a.1,e.1.val,a.2,e.2.1,e.2.2)
  obtain ⟨m,pos,table⟩ := s.projects sel relevant
  have projected : (s.tables.map select).Perm (copiesOf m ms) := by
    have h := table.map (GoldLateCoins.decode p)
    rw [List.map_map,copiesOf,List.map_flatten,List.map_replicate] at h
    exact h.trans (ProtectedTapes.repeat_same m (native_perm lim ok))
  have order := MaskedView.swap shared (s.tables.map select) merge
  have repeated := ProtectedCounts.lift_copies (fun a => shared.map fun e => merge e a) projected
  have early : shared.Perm (ks.flatMap fun k =>
      rand.coins.flatMap fun c => rand.masks.map fun v => (k,c,v)) := by
    apply GoldView.Script.groups
    intro k _
    have h := (pad_perm lim ok).map (k,·)
    simpa only [gs,p,rand,List.map_flatMap,List.map_map,Function.comp_def] using h
  have ok' := ProtectedTapes.shuffle p.draws (LateMask.raw 3) p.vectors rand.coins rand.masks
  refine ⟨m,pos,?_⟩
  apply List.Perm.trans _ (order.trans (repeated.trans (ProtectedTapes.repeat_same m
    (List.Perm.trans _ ok'))))
  · simp only [population,shared,gs,ks,pads,List.map_flatMap,List.flatMap_assoc,List.flatMap_map,
      List.map_map,Function.comp_def,input,merge,select,GoldPadded.input]
    exact .refl _
  · apply GoldView.Script.groups
    intro a _
    exact early.map (fun e => merge e a)

theorem live (s : Supply P) : 0 < (population lim s).length := by
  have keys : 0 < (LateMask.raw 3).attach.length := by
    rw [List.length_attach,LateMask.raw_size]
    exact Nat.pow_pos (Nat.two_pow_pos _)
  apply SaltedBatch.Schedule.positive_flat keys
  intro _
  apply SaltedBatch.Schedule.positive_flat (ideal_live Goldilocks.modulus _)
  intro _
  apply SaltedBatch.Schedule.positive_flat (ideal_live Goldilocks.modulus _)
  intro _
  rw [List.length_map]
  exact s.live

-- Coverage holds on every possible public branch, even those absent
-- from a particular finite population of hash replies.
def Covered (s : Space P) :=
  ∀ b ∈ SingleRelease.nonces, ∀ (p : ProtectedPrefix.Prefix) (i : ProtectedOracle.Instance p P),
    SaltedOracle.Covers (ProtectedCausal.base P) (s.keys b) i.salts i.rows

theorem allocate {c : Source P} {s : Space P} {extra : NativeRaw.Support} {blocks : Nat}
    {supply : Supply P} (same : s.tapes = population c.limits supply)
    (sub : extra ⊆ s.support) (room : blocks ≤ s.blocks)
    (closed : ∀ b ∈ SingleRelease.nonces, (s.keys b).Nodup ∧ (s.manifest b).Closed)
    (all : Covered s) : Allocated c s extra blocks := by
  refine ⟨sub,room,closed,?_,?_⟩
  · intro j _
    rw [same]
    refine ⟨live c.limits supply,?_⟩
    intro labels _ sel hit u ok
    unfold OrdinaryPrivacy.select ProtectedPrefix.field at hit
    have relevant : Relevant sel := ⟨_,_,NativeProjection.first hit⟩
    exact projection c.limits supply relevant ok
  · intro j mem w t _ salt _
    exact all _ (s.nonce j mem) _ (OrdinaryPrivacy.prior (c.setup j) w t salt)

-- Fix the writer tapes independently of the support and horizon.
theorem prepare_global (c : Source P) (extra : NativeRaw.Support) (blocks : Nat) :
    ∃ (supply : Supply P) (s : Space P), Allocated c s extra blocks ∧
      s.tapes = population c.limits supply ∧ Covered s := by
  obtain ⟨supply⟩ := supply P
  suffices ∀ ts, ts = population c.limits supply →
      ∃ s, Allocated c s extra blocks ∧ s.tapes = ts ∧ Covered s by
    exact ⟨supply,this (population c.limits supply) rfl⟩
  intro ts eq
  obtain ⟨support,keys,sub,complete⟩ := ProtectedXof.ordinary P SingleRelease.nonces extra []
  let s : Space P := ⟨support,blocks,keys,ts⟩
  have all : Covered s := fun b mem => (complete b mem).2.2.2.1
  refine ⟨s,allocate (c:=c) (s:=s) (supply:=supply) eq sub (Nat.le_refl _) ?_ all,rfl,all⟩
  exact fun b mem => ⟨(complete b mem).2.1,(complete b mem).2.2.1⟩

theorem prepare (c : Source P) (extra : NativeRaw.Support) (blocks : Nat) :
    ∃ (supply : Supply P) (s : Space P), Allocated c s extra blocks ∧
      s.tapes = population c.limits supply := by
  obtain ⟨supply,s,ok,same,_⟩ := prepare_global c extra blocks
  exact ⟨supply,s,ok,same⟩

#print axioms allocate
#print axioms prepare_global
#print axioms Supply.present
#print axioms supply
#print axioms chosen
#print axioms input
#print axioms prior
#print axioms bits_row
#print axioms projection
#print axioms prepare
end
end No.GoldWriterSpace

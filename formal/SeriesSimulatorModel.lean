import SeriesSimulatorCoverage
import SeriesSimulatorBytes
import SeriesSimulatorProduct
import SeriesPrivacy
import SeriesCaller

/- At a fixed suite and nonce vector, each slot has a fixed set of
   background keys. Draw those tables after sampling the local states,
   preserving all multiplicities even when a frame is absent. -/
namespace No.SeriesSimulator
set_option autoImplicit false
open NativeCalls (Program)
open NativeWorld (Tape hashes)
open Encoding (Bytes)
open BatchAdaptive (Strategy Output post)
open BatchHybrid (product)
open SaltedOracle (backgrounds)
open Series (Station)
open SimulationBatch (observe)
open LateMask (Close)
noncomputable section
variable {A B : Type} (pre : Program B) (k : Strategy B A) (x : Tape)

abbrev Place := Station × Bytes

def entries (p : Place) : List Entry :=
  (SimulationSlot.law p.1.src (hashes x) p.2).map fun v =>
    (p.1.space.keys p.2,p.1.P,v)

private def fill (e : Entry) : List Series.Slot :=
  (backgrounds e.1).map fun bg =>
    (e.2.1,⟨e.2.2.nonce,e.2.2.oracle bg,fun _ => e.2.2.frame⟩)

private theorem position (p : Place) :
    ((entries x p).flatMap fill).Perm (Series.ideal p x) := by
  let store := fun v : BatchModel.State =>
    (p.1.P,(⟨p.2,v.2,fun _ => v.1⟩ : BatchRows.Slot))
  have h := (SimulationSlot.states_perm p.1.src p.2 x (p.1.space.keys p.2)).map store
  rw [Series.ideal,BatchRows.ideal,List.map_map]
  apply List.Perm.trans _ h
  rw [List.map_flatMap,entries,List.flatMap_map]
  apply GoldView.Script.groups
  intro v mem
  simp only [fill,List.map_map,Function.comp_def,SimulationSlot.nonce mem]
  exact .refl _

private theorem complete (ps : List Place) :
    ((product (ps.map (entries x))).flatMap fun es => product (es.map fill)).Perm
      (product (ps.map (Series.ideal · x))) := by
  apply (SimulationBatch.reorder (entries x) fill ps).symm.trans
  induction ps with
  | nil => simp only [List.map_nil]; exact .refl _
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,product,product]
    apply ((position x p).flatMap_right _).trans
    exact GoldView.Script.groups _ _ _ fun v _ => ih.map (v :: ·)

private theorem grouped (es : List Entry) :
    (product (es.map fill)).map (fun ws => (ws.map Series.layer,ws.map Series.file)) =
      (independently es).map (fun os => (os,es.map (·.2.2.frame))) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,product,fill,independently,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def]
    apply congrArg (fun f => (backgrounds e.1).flatMap f)
    funext o
    let put := fun z : List Series.Layer × List (Option Bytes) =>
      ((e.2.1,e.2.2.layer o)::z.1,e.2.2.frame::z.2)
    have eq := congrArg (List.map put) ih
    rw [List.map_map,List.map_map] at eq
    exact eq

def outputs (es : List Entry) :=
  (independently es).map fun os =>
    observe pre k (es.map (·.2.2.frame)) (Series.install (hashes x) os)

theorem observed (ps : List Place) :
    ((product (ps.map (entries x))).flatMap (outputs pre k x)).Perm
      ((Series.model pre (post k) ps x).map BatchAdaptive.project) := by
  let act := fun v : List Series.Layer × List (Option Bytes) =>
    observe pre k v.2 (Series.install (hashes x) v.1)
  have eq := (complete x ps).map (fun vs => BatchAdaptive.project (Series.view pre (post k) x vs))
  rw [Series.model,List.map_map]
  apply List.Perm.trans _ eq
  rw [List.map_flatMap]
  apply GoldView.Script.groups
  intro es _
  have h := congrArg (List.map act) (grouped es).symm
  rw [List.map_map,List.map_map] at h
  exact List.Perm.of_eq h

variable {support : NativeRaw.Support} {horizon r : Nat} {cs : List LinkedBatch.Link}
  {ss : List Station} {bs : List Bytes} {pre : Program B} {k : Strategy B A}
  {f : BatchManifest.Profile r pre (post k)}

private theorem alignment (fixed : Series.Fitted f support horizon cs ss) (bs : List Bytes) :
    (ss.zip bs).map (fun p => (entries x p).map Prod.snd) =
    (cs.zip bs).map fun p =>
      (SimulationSlot.law p.1.src.val (hashes x) p.2).map (p.1.P,·) := by
  induction fixed generalizing bs with
  | nil => simp
  | cons _ _ _ _ _ _ _ ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      rw [List.zip_cons_cons,List.zip_cons_cons,List.map_cons,List.map_cons,ih]
      simp only [entries,List.map_map]
      rfl

private theorem manifest (fixed : Series.Fitted f support horizon cs ss)
    (len : bs.length = cs.length) (inside : bs ⊆ SingleRelease.nonces) :
    ss.length = cs.length ∧ ∀ p ∈ ss.zip bs, ∀ e ∈ entries x p, Covered support e := by
  induction fixed generalizing bs with
  | nil => simp
  | @cons c cs ss s supply names _ alloc _ _ _ _ ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      obtain ⟨first,rest⟩ := List.cons_subset.mp inside
      obtain ⟨size,tail⟩ := ih (Nat.succ.inj len) rest
      rw [List.zip_cons_cons]
      refine ⟨congrArg Nat.succ size,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | later
      · intro e he
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
        obtain ⟨uniq,closed⟩ := alloc.table b first
        refine ⟨uniq,?_⟩
        change (ProtectedXof.Manifest.mk v.nonce (ProtectedPrefix.height c.P)
          (ProtectedPrefix.gold c.P) support (s.keys b)).Covers
        rw [SimulationSlot.nonce hv,← names]
        exact fun m key hit => (closed m key hit).mp
      · exact tail p later

private def count (ps : List Place) :=
  (ps.map fun p => (backgrounds (p.1.space.keys p.2)).length).foldr (· * ·) 1

private theorem origin {ps : List Place} {es : List Entry}
    (selected : BatchHybrid.Picks (entries x) ps es)
    (law : ∀ p ∈ ps, ∀ e ∈ entries x p, Covered support e) :
    es.length = ps.length ∧ BatchManifest.Short (es.map (·.2.2.frame)) ∧
    (∀ e ∈ es, Covered support e) ∧ (independently es).length = count ps := by
  induction selected with
  | nil =>
    refine ⟨rfl,?_,?_,rfl⟩
    · intro _ h; cases h
    · simp
  | @cons p ps e es hit _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp law
    obtain ⟨len,small,rest,eq⟩ := ih tail
    refine ⟨congrArg Nat.succ len,?_,List.forall_mem_cons.mpr ⟨head e hit,rest⟩,?_⟩
    · intro v h
      rcases List.mem_cons.mp h with rfl | later
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
        exact SimulationSlot.short hu
      · exact small v later
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hit
      simp only [independently,List.length_flatMap,List.length_map,List.map_const',
        List.sum_replicate_nat,eq,count,List.map_cons,List.foldr_cons]

/-- For every nonce vector, the shared background and the independent
    tables induce exactly the same public observation law. -/
theorem conditional (fixed : Series.Fitted f support horizon cs ss)
    (size : cs.length = r) (nonce : bs ∈ BatchNonce.draws r)
    (extra : (BatchManifest.plan r pre (post k)).support ⊆ support) :
    Close 1 0 (samples cs bs (hashes x) (f.Q+f.N) pre k)
      ((Series.model pre (post k) (ss.zip bs) x).map BatchAdaptive.project) := by
  have len := BatchNonce.draws_length nonce
  obtain ⟨same,law⟩ := manifest x fixed (len.trans size.symm) (BatchNonce.inside nonce)
  apply FrameView.permute _ (observed pre k x (ss.zip bs))
  rw [samples,← alignment x fixed bs,← BatchHybrid.map_product,List.flatMap_map]
  apply GoldWriterPool.average (N:=(SimulationBackground.seeds (f.Q+f.N)).length)
    (M:=count (ss.zip bs))
  · intro es _
    exact List.length_map ..
  · intro es h
    rw [outputs,List.length_map]
    exact (origin x (BatchHybrid.mem.mp h) law).2.2.2
  · intro es h
    obtain ⟨l,short,covered,_⟩ := origin x (BatchHybrid.mem.mp h) law
    exact SeriesSimulator.exact f extra covered (l.trans (by simp [same,len,size]))
      short (NativeWorld.xof x)

#print axioms observed
#print axioms conditional
end
end No.SeriesSimulator

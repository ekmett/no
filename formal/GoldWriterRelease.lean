import GoldWriterPool
import ReleaseSupport

/- A single call to the executable writer. The same suite answers
   both programs and all writer requests. The only additional draw
   is one finite list of independent uniform bytes. -/
namespace No.GoldWriterRelease
open Encoding (Bytes)
open NativeCalls (Entry Program)
open NativeFri (Suite)
open NativeWorld (hashes)
open SingleRelease (Source Space Index nonces Observation Allocated Original)
open OrdinaryPrivacy (RecordInput prior)
open ProtectedOracle (Instance)
open ProtectedCausal (base)
open DependentMixture (mix)
open ProverBytes (tape)
open LateMask (Close)
open GoldWriterScan (overhead budget drawsAt laterIdeal)
open GoldWriterHeader (salts Keys)
open GoldWriterSpace (Supply bits tail population build)
open GoldWriterPool (average commute tables)
open GoldView.Script (groups)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {A B : Type} (c : Source P) (s : Space P) (supply : Supply P)
  (pre : Program B) (post : List Entry × B → RawPrivacy.Observer A)
  (xs : List Nat) (m : Nat)


def observe (h : Suite) (out : Option Bytes) : Observation B A :=
  let first := pre.run h
  (first,out,(post first out).run h)

def sample (hash : Suite) (bytes : Bytes) : Observation B A :=
  observe pre post hash ((GoldPaddedWriter.prove hash c.fuel c.text xs bytes).map Prod.fst)

def real (n : Nat) :=
  s.suites.flatMap fun x => (tape n).map (sample c pre post xs (hashes x))

def split (b : Bytes) (hash : Suite) :=
  (LateMask.raw 3).attach.flatMap fun keys => (salts P).flatMap fun ss =>
    (tape m).map fun body => sample c pre post xs hash (GoldWriterHeader.join b keys ss body)

def count (P : Record.Plan) (m : Nat) :=
  (LateMask.raw 3).attach.length * ((salts P).length * (tape m).length)

theorem split_length (b : Bytes) (hash : Suite) :
    (split c pre post xs m b hash).length = count P m := by
  simp only [split,count,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem positive (P : Record.Plan) (m : Nat) : 0 < count P m := by
  rw [count,GoldWriterHeader.salts,List.length_attach,List.length_attach,
    LateMask.raw_size,Sampling.total,List.length_finRange,ProverBytes.size]
  exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
    (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.pow_pos (by decide)))

theorem whole :
    (s.indices.flatMap (GoldWriterPool.plain (split c pre post xs m))).Perm
      (real c s pre post xs (GoldWriterHeader.size P + m)) := by
  rw [SingleRelease.Space.indices,List.flatMap_assoc]
  apply groups
  intro x _
  have eq := (GoldWriterHeader.tape P m).map (sample c pre post xs (hashes x))
  simpa only [List.flatMap_map,GoldWriterPool.plain,split,List.map_flatMap,List.map_map,
    Function.comp_def] using eq

variable {c s supply pre post xs m} {w : RecordInput P} {a : NativeRaw.Support} {n L : Nat}

theorem installed (ok : Allocated c s a n) :
    Close 1 0 (real c s pre post xs (GoldWriterHeader.size P + m))
      (mix s.indices (GoldWriterPool.issue s (split c pre post xs m))) := by
  exact (FrameView.permute (GoldWriterPool.ordinary _ _ ok.uniform
    (split_length c pre post xs m) (positive P m)).symm (whole ..)).symm

def Aligned (c : Source P) (supply : Supply P) : Prop :=
  ∀ i : Index, ∀ w : RecordInput P, ∀ o salt, ∀ keys : Keys,
    ∀ bits ∈ GoldWriterSpace.bits P, ∀ pads ∈ tail P, ∀ f ∈ supply.tables,
    let t : GoldPaddedTape.Prior := ⟨keys.val,NativeMerkle.pin i.2,salt,bits⟩
    GoldPaddedWriter.ideal (Instance.install (c.start i) P o).hash c w.r.words t f pads =
      (prior (c.setup i) w (build c.limits keys bits pads f) salt).ordinary o

def portion (c : Source P) (supply : Supply P) (keys : Keys) :=
  (bits P).flatMap fun prefixBits =>
    (tail P).flatMap fun pads => supply.tables.map (build c.limits keys prefixBits pads)

private theorem flatEq {I X : Type} {l : List I} {f g : I → List X}
    (same : ∀ i ∈ l, f i = g i) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def,List.flatMap_def,List.map_congr_left same]

theorem per_key (align : Aligned c supply) (range : L ≤ 512) (room : budget P L ≤ m)
    (valid : Record.check P xs = true) (orig : Original w xs)
    {i : Index} (size : i.2.length = 32) (o : SaltedOracle.Oracle) (keys : Keys)
    (ss : GoldWriterHeader.Salts P) :
    let hash := (Instance.install (c.start i) P o).hash
    let salt := SimulationStep.table P ss.val
    Close 1 (3*overhead L)
      ((tape m).map fun body => sample c pre post xs hash (GoldWriterHeader.join i.2 keys ss body))
      ((portion c supply keys).map fun t =>
        observe pre post hash ((prior (c.setup i) w t salt).ordinary o)) := by
  intro hash salt
  have same : drawsAt hash c w.r.words supply (NativeMerkle.pin i.2) keys salt =
      (portion c supply keys).map (fun t => (prior (c.setup i) w t salt).ordinary o) := by
    simp only [drawsAt,laterIdeal,portion,List.map_flatMap,List.map_map,Function.comp_def]
    apply flatEq
    intro bits hb
    apply flatEq
    intro pads hp
    apply List.map_congr_left
    intro f hf
    exact align i w o salt keys bits hb pads hp f hf
  have law := (GoldWriterScan.issued hash c supply (NativeMerkle.pin i.2) keys ss
    range valid orig m room).symm.map (observe pre post hash)
  rw [same,List.map_map,List.map_map] at law
  have nonce : (NativeMerkle.pin i.2).val = i.2 := by simp [NativeMerkle.pin,size]
  simp only [GoldWriterScan.issue,nonce,Function.comp_def] at law
  exact law

theorem per_table (align : Aligned c supply) (range : L ≤ 512) (room : budget P L ≤ m)
    (valid : Record.check P xs = true) (orig : Original w xs)
    {i : Index} (size : i.2.length = 32) (o : SaltedOracle.Oracle) :
    let hash := (Instance.install (c.start i) P o).hash
    Close 1 (3*overhead L) (split c pre post xs m i.2 hash)
      ((population c.limits supply).flatMap fun t => (base P).independent.map fun salt =>
        observe pre post hash ((prior (c.setup i) w t salt).ordinary o)) := by
  intro hash
  let see := fun t salt => observe pre post hash ((prior (c.setup i) w t salt).ordinary o)
  have law (keys : Keys) :
      Close 1 (3*overhead L)
        ((salts P).flatMap fun ss => (tape m).map fun body =>
          sample c pre post xs hash (GoldWriterHeader.join i.2 keys ss body))
        ((portion c supply keys).flatMap fun t => (base P).independent.map (see t)) := by
    refine FrameView.permute
      (average (salts P) _ _ (fun _ _ => List.length_map ..) (fun _ _ => List.length_map ..)
        (fun ss _ => per_key align range room valid orig size o keys ss)) ?_
    have mapped := (GoldWriterHeader.table P).flatMap_right
      (fun salt => (portion c supply keys).map fun t => see t salt)
    rw [List.flatMap_map] at mapped
    exact mapped.trans (MaskedView.swap _ _ _)
  change Close 1 _
    ((LateMask.raw 3).attach.flatMap _) (((LateMask.raw 3).attach.flatMap (portion c supply)).flatMap _)
  rw [List.flatMap_assoc]
  apply average _ _ _ (N:=(salts P).length*(tape m).length)
    (M:=(bits P).length*((tail P).length*(supply.tables.length*(base P).independent.length)))
    _ _ (fun keys _ => law keys)
  · intro _ _
    simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
  · intro _ _
    simp only [portion,List.flatMap_assoc,List.flatMap_map,List.length_flatMap,List.length_map,
      List.map_const',List.sum_replicate_nat]

theorem point (align : Aligned c supply) (same : s.tapes = population c.limits supply)
    (range : L ≤ 512) (room : budget P L ≤ m)
    (valid : Record.check P xs = true) (orig : Original w xs)
    {i : Index} (inside : i ∈ s.indices) :
    Close 1 (3*overhead L) (GoldWriterPool.issue s (split c pre post xs m) i)
      (SingleRelease.actual c s i pre post w) := by
  have size : i.2.length = 32 := LateMask.draw_length (s.nonce i inside)
  let obs := fun (o : SaltedOracle.Tape) t salt =>
    observe pre post (Instance.install (c.start i) P o.2).hash ((prior (c.setup i) w t salt).ordinary o.2)
  let left := fun o : SaltedOracle.Tape =>
    split c pre post xs m i.2 ((s.manifest i.2).installed (i.1,o))
  let right := fun o : SaltedOracle.Tape =>
    s.tapes.flatMap fun t => (base P).independent.map (obs o t)
  have step (o : SaltedOracle.Tape) : Close 1 (3*overhead L) (left o) (right o) := by
    have fixed := per_table (pre:=pre) (post:=post) align range room valid orig size o.2
    unfold right
    rw [same]
    have nonce : (c.start i).nonce = i.2 := by simp [SingleRelease.Source.start,NativeMerkle.pin,size]
    unfold left
    have equal : (s.manifest i.2).installed (i.1,o) =
        (Instance.install (c.start i) P o.2).hash := by rw [Instance.install,nonce]; rfl
    rw [equal]
    exact fixed
  have law := average (tables s i.2) left right
    (fun _ _ => split_length c pre post xs m _ _)
    (N:=count P m) (M:=s.tapes.length*(base P).independent.length)
    (by intro _ _; simp only [right,List.length_flatMap,List.length_map,
                                List.map_const',List.sum_replicate_nat]) (fun o _ => step o)
  apply FrameView.permute law
  apply (commute (tables s i.2) s.tapes (fun o t => (base P).independent.map (obs o t))).trans
  apply groups
  intro t _
  exact MaskedView.swap _ _ _

theorem compare (align : Aligned c supply) (ok : Allocated c s a n)
    (same : s.tapes = population c.limits supply) (range : L ≤ 512)
    (room : budget P L ≤ m) (valid : Record.check P xs = true) (orig : Original w xs)
    (history : List Bytes) (f : RawManifest.Profile pre post) :
    Close 1 (3*overhead L) (real c s pre post xs (GoldWriterHeader.size P + m))
      (SingleRelease.real c s pre post w) := by
  let go := GoldWriterPool.issue s (split c pre post xs m)
  have live (i : Index) (mem : i ∈ s.indices) : 0 < (go i).length := by
    apply SaltedBatch.Schedule.positive_flat (ok.uniform i.2 (s.nonce i mem)).1
    intro _
    rw [split_length]
    exact positive ..
  rw [← Nat.zero_add (3*overhead L)]
  apply BatchHybrid.chain (DependentMixture.positive s.live live) (installed ok)
  apply DependentMixture.combine
  · intro i mem
    exact ⟨live i mem,(SingleRelease.conditional c s i history w f ok mem).1⟩
  · intro i mem
    exact point align same range room valid orig mem

#print axioms whole
#print axioms installed
#print axioms per_key
#print axioms per_table
#print axioms point
#print axioms compare
end
end No.GoldWriterRelease

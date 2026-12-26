import SeriesAdaptiveBytes
import SeriesAdaptiveConditional
import SeriesClip

/- Project the whole vector of seeds with its installed suite. This
   alignment is pointwise in the history passed to each writer. Only
   distinct nonce vectors need alignment. On the others both sides
   carry a proof-only outer none. -/
namespace No.Series.Adaptive
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeCalls (Program)
open NativeFri (Suite)
open NativeWorld (Tape pool hashes)
open BatchAdaptive (Strategy Output post)
open BatchPolicy (History)
open SingleRelease (nonces)
open GoldWriterBatch (Seed seeds fiber writer field execute)
open BatchHybrid (product Picks chain)
open LateMask (Close)
open ProverBytes.Draw (copiesOf)
open DependentMixture (mix positive)
noncomputable section

variable {A B : Type} {support : NativeRaw.Support} {horizon : Nat} {ps : List (Position B)}

abbrev Prepared (support : NativeRaw.Support) (horizon : Nat) (ps : List (Position B)) :=
  ∀ p ∈ ps, Writer.Ready support horizon p.1 ∧ p.2 ∈ nonces

private abbrev Draw := GoldWriterBatch.Slot
private def choices (p : Position B) := fiber p.1.space p.1.supply p.2
private def inputs (p : Position B) := seeds p.1.supply p.2
private def pick (x : Tape) (p : Position B) (v : Draw) :=
  select p.1 (writer p.1.src x v)
private def atPlan (p : Position B) (v : Draw) := (p.1.P,GoldWriterBatch.layer v)
private def emit (h : Suite) (p : Position B) (v : Seed) := field p.1.src p.1.assigned h v

private theorem real_eq {p : Position B} (ready : Writer.Ready support horizon p.1) (x : Tape) :
    real x p = (choices p).map (pick x p) := by
  simp only [real,choices,fiber,seeds,pick,writer,GoldWriterPool.tables,List.flatMap_assoc,
    List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,BatchPolicy.actual,
    ready.2.2.2,GoldWriterSpace.population]

private theorem origin {p : Position B} {v : Draw} (hit : v ∈ choices p) :
    v.1 ∈ inputs p := by
  obtain ⟨_,hs,table⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp table
  exact hs

theorem nonces_eq {rows : Position B → List (Ticket B)} {vs : List (Ticket B)}
    (mem : vs ∈ product (ps.map rows))
    (info : ∀ p ∈ ps, ∀ v ∈ rows p, v.layer.2.1 = p.2) :
    names vs = ps.map Prod.snd := by
  replace mem := BatchHybrid.mem.mp mem
  induction mem with
  | nil => rfl
  | cons hit _ ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp info
    rw [names,List.map_cons,List.map_cons,one _ hit,← ih tail]
    rfl

private theorem align (x : Tape) {vs : List Draw} (picked : Picks choices ps vs)
    (nonce : ∀ p ∈ ps, p.2 ∈ nonces)
    (l : List Layer) (nd : ((l ++ ps.zipWith atPlan vs).map (·.2.1)).Nodup) :
    (ps.zipWith (pick x) vs).map Ticket.act =
      ps.zipWith (emit (install (hashes x) (l ++ ps.zipWith atPlan vs))) (vs.map Prod.fst) := by
  induction picked generalizing l with
  | nil => rfl
  | @cons p ps v vs hit _ ih =>
    let a := atPlan p v
    let r := ps.zipWith atPlan vs
    change ((l ++ a::r).map (·.2.1)).Nodup at nd
    rw [List.zipWith_cons_cons,List.map_cons,List.zipWith_cons_cons,List.map_cons,
      List.zipWith_cons_cons,List.cons.injEq]
    constructor
    · rw [Series.focus _ _ _ _ (Series.separate nd)]
      funext past
      exact GoldWriterBatch.issue_over p.1.src x (nonce p List.mem_cons_self)
        (v:=v) (origin hit) (Series.xof _ (l ++ r) (NativeWorld.xof x))
        (Series.agrees ..) v.2 (p.1.assigned past)
    · have eq : l ++ a::r = (l ++ [a]) ++ r := by simp
      rw [eq] at nd
      rw [eq]
      exact ih (fun _ h => nonce _ (List.mem_cons_of_mem _ h)) _ nd

variable (pre : Program B) (k : Strategy B A)

private def result (ps : List (Position B)) (z : List Seed × Suite) :=
  execute pre k z.2 (ps.zipWith (emit z.2) z.1)

theorem projection (ready : Prepared support horizon ps)
    (apart : (ps.map Prod.snd).Nodup) :
    ∃ m, 0 < m ∧ ((pool support horizon).flatMap fun x =>
      (product (ps.map (real x))).map (interact k pre x)).Perm
      (copiesOf m ((pool support horizon).flatMap fun x =>
        (seeded ps (hashes x)).map (execute pre k (hashes x)))) := by
  obtain ⟨u,_⟩ := List.exists_mem_of_length_pos (NativeWorld.live support horizon)
  let past : History B := (pre.run (hashes u),[])
  -- Only the Station fields of this row are used by the table law.
  let atRow := fun p : Position B =>
    ((⟨p.1.toStation,p.1.assigned past,p.1.inputs past,
      p.1.valid past,p.1.original past⟩ : Row),p.2)
  obtain ⟨m,pos,perm⟩ := Series.tables ps atRow (support:=support) (h:=horizon)
    (fun p hit => ready p hit)
  refine ⟨m,pos,?_⟩
  have lifted := perm.map (result pre k ps)
  simp only [copiesOf,List.map_flatten,List.map_replicate,List.map_flatMap,List.map_map,
    Function.comp_def] at lifted
  refine List.Perm.trans ?_ (lifted.trans ?_)
  · let shared := fun x vs => install (hashes x) (ps.zipWith atPlan vs)
    refine List.Perm.trans ?_ (MaskedView.swap (pool support horizon) (product (ps.map choices))
      (fun x vs => result pre k ps (vs.map Prod.fst,shared x vs)))
    apply GoldView.Script.groups
    intro x _
    rw [List.map_congr_left (g:=fun p => (choices p).map (pick x p))
        (fun p hp => real_eq (p:=p) (ready p hp).1 x),← Series.map_rows,List.map_map]
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro vs mem
    have selected : ps.zipWith (pick x) vs ∈ product (ps.map (real x)) := by
      rw [List.map_congr_left (g:=fun p => (choices p).map (pick x p))
        (fun p hp => real_eq (p:=p) (ready p hp).1 x),← Series.map_rows]
      exact List.mem_map_of_mem mem
    have keys := nonces_eq selected (fun p hp _ ht => (real_info (ready p hp).2 ht).1)
    unfold names at keys
    rw [List.map_zipWith] at keys
    have same := align x (BatchHybrid.mem.mp mem) (fun p hp => (ready p hp).2) []
      (by rw [List.nil_append,List.map_zipWith]; exact keys.symm ▸ apart)
    simp only [Function.comp_apply,interact,same,List.map_zipWith]
    rfl
  · apply ProtectedTapes.repeat_same
    refine (MaskedView.swap (product (ps.map inputs)) (pool support horizon)
      (fun ys x => result pre k ps (ys,hashes x))).trans ?_
    apply GoldView.Script.groups
    intro x _
    have eq : seeded ps (hashes x) =
        (product (ps.map inputs)).map (List.zipWith (emit (hashes x)) ps) :=
      (Series.map_rows ps inputs (emit (hashes x))).symm
    rw [eq,List.map_map]
    exact .refl _

-- Convert a uniform suite average at each fixed nonce vector. The
-- number of local tables may vary across vectors, never across suites.
private theorem stable (ps : List (Position B)) (x y : Tape) :
    (product (ps.map (real x))).length = (product (ps.map (real y))).length := by
  induction ps with
  | nil => simp only [List.map_nil]
  | cons p ps ih =>
    have eq : (real x p).length = (real y p).length := by
      simp only [real,List.length_map,BatchPolicy.actual,List.length_flatMap]
    simp only [List.map_cons,product,List.length_flatMap,List.length_map,
      List.map_const',List.sum_replicate_nat,ih,eq]

def observed (rows : Tape → Position B → List (Ticket B)) (rs : List (Writer B))
    (z : BatchRelease.Index) :=
  (product ((rs.zip z.2).map (rows z.1))).map (masked pre k z.1)

theorem prepared {rs : List (Writer B)} {bs : List Bytes}
    (ready : ∀ w ∈ rs, Writer.Ready support horizon w) (hb : bs ∈ BatchNonce.draws rs.length) :
    Prepared support horizon (rs.zip bs) := by
  intro p hp
  obtain ⟨writer,nonce⟩ := List.of_mem_zip hp
  exact ⟨ready _ writer,BatchNonce.inside hb nonce⟩

theorem observed_live {rs : List (Writer B)} {bs : List Bytes} {x : Tape}
    (ready : Prepared support horizon (rs.zip bs)) (hx : x ∈ pool support horizon) :
    0 < (observed pre k real rs (x,bs)).length ∧
    0 < (observed pre k ideal rs (x,bs)).length := by
  have ok (p : Position B) (hp : p ∈ rs.zip bs) :=
    live (pre.run (hashes x)) (ready p hp).1 hx (ready p hp).2
  simp only [observed,List.length_map]
  exact ⟨BatchHybrid.positive_map (fun p hp => (ok p hp).1),
    BatchHybrid.positive_map (fun p hp => (ok p hp).2)⟩

-- Clipping tags the observation, never the proof field. A sampler
-- refusal therefore remains distinguishable from this exceptional case.
theorem marked {rs : List (Writer B)} {bs : List Bytes}
    {rows : Tape → Position B → List (Ticket B)} {x : Tape}
    (len : bs.length = rs.length)
    (info : ∀ p ∈ rs.zip bs, ∀ v ∈ rows x p, v.layer.2.1 = p.2) :
    observed pre k rows rs (x,bs) =
      ((product ((rs.zip bs).map (rows x))).map (interact k pre x)).map (clip bs.Nodup) := by
  simp only [observed,List.map_map]
  apply List.map_congr_left
  intro ts ht
  have eq := (nonces_eq ht info).trans (List.map_snd_zip (by omega))
  by_cases nd : bs.Nodup <;> simp [masked,clip,eq,nd]

private theorem absent {X : Type} (xs ys : List X) {good : Prop} (bad : ¬good) :
    Close 1 0 (xs.map (clip good)) (ys.map (clip good)) := by
  intro P
  simp only [List.length_map,Proximity.count_map,clip,if_neg bad]
  classical
  have eq (s : List X) : Distance.count s (fun _ => P none) = if P none then s.length else 0 := by
    induction s with
    | nil => simp [Distance.count,Distance.total]
    | cons x s ih =>
      rw [Distance.cons,ih]
      split <;> simp [Nat.add_comm]
  rw [eq,eq]
  split <;> simp [Nat.mul_comm]

theorem installed {rs : List (Writer B)} {bs : List Bytes}
    (ready : Prepared support horizon (rs.zip bs)) (len : bs.length = rs.length) :
    let worlds := pool support horizon
    let plain := fun x => (honest pre k rs (x,bs)).map (clip bs.Nodup)
    let tables := fun x => observed pre k real rs (x,bs)
    Close 1 0 (mix worlds plain) (mix worlds tables) := by
  intro worlds plain tables
  have left (x) (_ : x ∈ worlds) : 0 < (plain x).length := by
    unfold plain
    rw [List.length_map]
    exact honest_live ..
  have right (x) (hx : x ∈ worlds) : 0 < (tables x).length :=
    (observed_live pre k ready hx).1
  have casesEq (x) : tables x =
      ((product ((rs.zip bs).map (real x))).map (interact k pre x)).map (clip bs.Nodup) :=
    marked pre k len (fun p hp _ ht => (real_info (ready p hp).2 ht).1)
  by_cases nd : bs.Nodup
  · obtain ⟨m,pos,perm⟩ := projection pre k ready (by rw [List.map_snd_zip (by omega)]; exact nd)
    have agree := (ProtectedCounts.close_copies (k:=1) (q:=0)
      (fun _ => Nat.le_add_right ..) pos perm).map (clip bs.Nodup)
    rw [List.map_flatMap,List.map_flatMap] at agree
    have swap : Close 1 0 (worlds.flatMap tables) (worlds.flatMap plain) := by
      rw [funext casesEq]
      exact agree
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (NativeWorld.live support horizon)
    have lp : 0 < (worlds.flatMap plain).length := by
      obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (left x hx)
      exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨x,hx,hp⟩)
    have rp : 0 < (worlds.flatMap tables).length := by
      obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (right x hx)
      exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨x,hx,hp⟩)
    have ll (y) (_ : y ∈ worlds) : (plain y).length = (plain x).length := by
      simp only [plain,honest,List.length_map,seed_count]
    have rr (y) (_ : y ∈ worlds) : (tables y).length = (tables x).length := by
      simp only [casesEq,List.length_map]
      exact stable ..
    exact chain lp (Series.constant worlds plain left ll).symm
      (chain rp swap.symm (Series.constant worlds tables right rr))
  · apply DependentMixture.combine _ _ _ (fun x hx => ⟨left x hx,right x hx⟩)
    intro x _
    rw [casesEq]
    exact absent _ _ nd

#print axioms projection
#print axioms installed
end
end No.Series.Adaptive

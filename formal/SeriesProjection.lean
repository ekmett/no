import SeriesOverlay
import SeriesBytes

/- Keep all seeds and the common suite together while averaging each
   position's local table. Only the writer alignment needs distinct
   nonces, since each writer then reads its own installed table. -/
namespace No.Series
set_option autoImplicit false
open Encoding (Bytes)
open NativeWorld (Tape pool hashes)
open NativeFri (Suite)
open SingleRelease (nonces)
open GoldWriterBatch (Seed seeds fiber writer issue)
open BatchHybrid (product Picks)
open ProverBytes.Draw (copiesOf)
noncomputable section

variable {support : NativeRaw.Support} {h : Nat} {ps : List Position}

private abbrev Draw := GoldWriterBatch.Slot
private def choices (p : Position) := fiber p.1.space p.1.supply p.2
private def inputs (p : Position) := seeds p.1.supply p.2
private def pick (x : Tape) (p : Position) (v : Draw) : Slot :=
  (p.1.P, (writer p.1.src x v).pick p.1.assigned)
private def atPlan (p : Position) (v : Draw) := (p.1.P,GoldWriterBatch.layer v)
private def emit (f : Suite) (p : Position) (a : Seed) := issue p.1.src f p.1.assigned a

theorem map_rows {I A B : Type} (ps : List I) (rows : I → List A)
    (f : I → A → B) :
    (product (ps.map rows)).map (List.zipWith f ps) =
      product (ps.map fun p => (rows p).map (f p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,product,List.map_flatMap,← ih,List.flatMap_map,List.map_map,
      Function.comp_def,List.zipWith_cons_cons]

private theorem raw_eq {p : Position} (ready : Row.Ready support h p.1) (x : Tape) :
    raw p x = (choices p).map (pick x p) := by
  rw [raw,← BatchPolicy.actual_pick]
  simp only [choices,fiber,seeds,pick,writer,GoldWriterPool.tables,List.flatMap_assoc,
    List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,BatchPolicy.actual,
    ready.2.2.2,GoldWriterSpace.population]

private theorem origin {p : Position} {v : Draw} (hit : v ∈ choices p) : v.1 ∈ inputs p := by
  obtain ⟨_,hs,table⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp table
  exact hs

private theorem names {vs : List Draw} (picked : Picks choices ps vs) :
    (ps.zipWith atPlan vs).map (·.2.1) = ps.map Prod.snd := by
  induction picked with
  | nil => rfl
  | cons hit _ ih =>
    rw [List.zipWith_cons_cons,List.map_cons,List.map_cons,ih]
    exact congrArg (· :: _) (GoldWriterBatch.seeds_nonce (origin hit))

private def shared (ps : List Position) (f : Suite) (vs : List Draw) :=
  install f (ps.zipWith atPlan vs)

-- Use the actual table cardinality at each position. No common
-- plan, nonce-dependent padding or uniform row size is required.
private theorem many
    (ready : ∀ p ∈ ps, Row.Ready support h p.1 ∧ p.2 ∈ nonces) :
    ∃ m, 0 < m ∧ ((product (ps.map choices)).flatMap fun vs =>
      (pool support h).map fun x => (vs.map Prod.fst,shared ps (hashes x) vs)).Perm
      (copiesOf m ((product (ps.map inputs)).flatMap fun ys =>
        (pool support h).map fun x => (ys,hashes x))) := by
  induction ps with
  | nil =>
    refine ⟨1,by decide,?_⟩
    simp [product,shared,install,copiesOf]
  | cons p ps ih =>
    obtain ⟨ok,nonce⟩ := ready p List.mem_cons_self
    obtain ⟨k,pos,perm⟩ := ih fun q hq => ready q (List.mem_cons_of_mem _ hq)
    have suites : p.1.space.suites = pool support h := by
      rw [SingleRelease.Space.suites,ok.1,ok.2.1]
    refine ⟨k * (GoldWriterPool.tables p.1.space p.2).length,
      Nat.mul_pos pos (ok.2.2.1.uniform p.2 nonce).1,?_⟩
    rw [← suites] at perm ⊢
    exact GoldWriterBatch.prepend_projection
      (GoldWriterBatch.at_nonce ok.2.2.1 p.1.supply nonce)
      (shared ps) (shared (p::ps)) (fun _ _ _ => rfl) perm

-- The projection of seeds and suites is independent of every
-- assignment. It also applies to assignments selected after a prelude.
theorem tables {I : Type} (rs : List I) (atRow : I → Position)
    (ready : ∀ i ∈ rs, Row.Ready support h (atRow i).1 ∧ (atRow i).2 ∈ nonces) :
    ∃ m, 0 < m ∧ ((product (rs.map fun i =>
        fiber (atRow i).1.space (atRow i).1.supply (atRow i).2)).flatMap fun vs =>
      (pool support h).map fun x => (vs.map Prod.fst,
        install (hashes x) (rs.zipWith (fun i v => ((atRow i).1.P,GoldWriterBatch.layer v)) vs))).Perm
      (copiesOf m ((product (rs.map fun i => seeds (atRow i).1.supply (atRow i).2)).flatMap
        fun ys => (pool support h).map fun x => (ys,hashes x))) := by
  have law := many (support:=support) (h:=h) (ps:=rs.map atRow) (by
    intro p hp
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hp
    exact ready i hit)
  simpa only [choices,inputs,shared,atPlan,List.map_map,Function.comp_def,List.zipWith_map_left] using law

#print axioms map_rows
#print axioms tables

-- Advance the prefix while keeping the same ordered installation
-- for every component of the output, including a refused attempt.
private theorem align (x : Tape) {vs : List Draw} (picked : Picks choices ps vs)
    (nonce : ∀ p ∈ ps, p.2 ∈ nonces)
    (l : List Layer) (nd : ((l ++ ps.zipWith atPlan vs).map (·.2.1)).Nodup) :
    (ps.zipWith (pick x) vs).map file =
      ps.zipWith (emit (install (hashes x) (l ++ ps.zipWith atPlan vs))) (vs.map Prod.fst) := by
  induction picked generalizing l with
  | nil => rfl
  | @cons p ps v vs hit _ ih =>
    let a := atPlan p v
    let r := ps.zipWith atPlan vs
    change ((l ++ a::r).map (·.2.1)).Nodup at nd
    rw [List.zipWith_cons_cons,List.map_cons,List.zipWith_cons_cons,List.map_cons,
      List.zipWith_cons_cons]
    rw [List.cons.injEq]
    constructor
    · rw [focus _ _ _ _ (separate nd)]
      exact GoldWriterBatch.issue_over p.1.src x (nonce p List.mem_cons_self)
        (v:=v) (origin hit) (xof _ (l ++ r) (NativeWorld.xof x))
        (agrees ..) v.2 p.1.assigned
    · have eq : l ++ a::r = (l ++ [a]) ++ r := by simp
      rw [eq] at nd
      rw [eq]
      exact ih (fun _ h => nonce _ (List.mem_cons_of_mem _ h)) _ nd

private def output (ps : List Position) (v : List Seed × Suite) :=
  (v.2,ps.zipWith (emit v.2) v.1)

theorem projection
    (ready : ∀ p ∈ ps, Row.Ready support h p.1 ∧ p.2 ∈ nonces)
    (apart : (ps.map Prod.snd).Nodup) :
    ∃ m, 0 < m ∧ ((pool support h).flatMap fun x =>
      (product (ps.map fun p => raw p x)).map fun vs =>
        (install (hashes x) (vs.map layer),vs.map file)).Perm
      (copiesOf m ((pool support h).flatMap fun x =>
        (seeded ps (hashes x)).map (hashes x,·))) := by
  obtain ⟨m,pos,perm⟩ := many ready
  refine ⟨m,pos,?_⟩
  have lifted := perm.map (output ps)
  simp only [copiesOf,List.map_flatten,List.map_replicate,List.map_flatMap,List.map_map,
    Function.comp_def] at lifted
  refine List.Perm.trans ?_ (lifted.trans ?_)
  · refine List.Perm.trans ?_ (MaskedView.swap (pool support h) (product (ps.map choices))
      (fun x vs => output ps (vs.map Prod.fst,shared ps (hashes x) vs)))
    apply GoldView.Script.groups
    intro x _
    rw [List.map_congr_left (g:=fun p => (choices p).map (pick x p))
        (fun p hp => raw_eq (p:=p) (ready p hp).1 x),
      ← map_rows,List.map_map]
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro vs mem
    have picked := BatchHybrid.mem.mp mem
    have same := align x picked (fun p hp => (ready p hp).2) []
      (by rw [List.nil_append,names picked]; exact apart)
    simp only [Function.comp_apply,same,List.map_zipWith]
    rfl
  · apply ProtectedTapes.repeat_same
    refine (MaskedView.swap (product (ps.map inputs)) (pool support h)
      (fun ys x => output ps (ys,hashes x))).trans ?_
    apply GoldView.Script.groups
    intro x _
    have eq : seeded ps (hashes x) =
        (product (ps.map inputs)).map (List.zipWith (emit (hashes x)) ps) :=
      (map_rows ps inputs (emit (hashes x))).symm
    rw [eq,List.map_map]
    exact .refl _

#print axioms projection
end
end No.Series

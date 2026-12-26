import SeriesGroup
import SeriesRuns
import SeriesConditional
import SeriesProjection

/- One suite for all releases. Group by the whole nonce vector to
   project the installed oracle. Only then replace individual rows. -/
namespace No.Series
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open BatchRelease (Index bad error)
open BatchManifest (Profile)
open BatchNonce (draws)
open NativeCalls (Program)
open BatchRows (After)
open NativeWorld (Tape pool hashes)
open LateMask (Close)
open BatchHybrid (product chain)
open DependentMixture (mix)
noncomputable section

variable {A B : Type} {support : NativeRaw.Support} {horizon n : Nat}
  {pre : Program B} {post : After B A} {rs ts : List Row}

-- Retain the actual distribution on repeated nonces. These vectors
-- are charged once by the batch bound, never discarded or redrawn.
private def augmented (pre : Program B) (post : After B A) (rs : List Row) (z : Index) := by
  classical
  exact if z.2.Nodup then actual pre post (rs.zip z.2) z.1 else honest pre post rs z

def publicView (pre : Program B) (post : After B A) (ss : List Station) (z : Index) :=
  model pre post (ss.zip z.2) z.1

private theorem zipped {bs : List Bytes}
    (ready : ∀ u ∈ rs, Row.Ready support horizon u) (hb : bs ∈ draws n) :
    Ready support horizon (rs.zip bs) := by
  rintro ⟨u,b⟩ hit
  obtain ⟨l,r⟩ := List.of_mem_zip hit
  exact ⟨ready u l,BatchNonce.inside hb r⟩

private theorem hybrid (old : List Bytes) (f : Profile n pre post)
    (ready : ∀ u ∈ rs, Row.Ready support horizon u) (len : rs.length = n)
    (z : Index) (hz : z ∈ indices support horizon n) :
    0 < (augmented pre post rs z).length ∧
    0 < (publicView pre post (rs.map Row.toStation) z).length ∧
    (¬bad pre old z → Close 1 (n * ProtectedSelection.Protocol.cost f.N)
      (augmented pre post rs z) (publicView pre post (rs.map Row.toStation) z)) := by
  obtain ⟨hx,hb⟩ := index_mem hz
  have size := BatchNonce.draws_length hb
  have snd : (rs.zip z.2).map Prod.snd = z.2 := List.map_snd_zip (by omega)
  have law := point (old:=old) (zipped ready hb) hx f (by simp [size,len])
  rw [snd] at law
  unfold publicView augmented
  rw [List.zip_map_left]
  refine ⟨?_,law.2.1,?_⟩
  · split
    · exact law.1
    · exact honest_positive ..
  intro safe
  have good : BatchNonce.Good (pre.run (hashes z.1)).1 old z.2 := Classical.byContradiction safe
  rw [if_pos good.1]
  exact law.2.2 good

private theorem fixed (ps : List Position) (x y : Tape) :
    (product (ps.map (raw · x))).length = (product (ps.map (raw · y))).length := by
  induction ps with
  | nil => simp only [List.map_nil]
  | cons p ps ih =>
    have eq : (raw p x).length = (raw p y).length := by
      simp only [raw,List.length_map,BatchRows.real,List.length_flatMap]
    simp only [List.map_cons,product,List.length_flatMap,List.length_map,
      List.map_const',List.sum_replicate_nat,ih,eq]

private theorem installed (pre : Program B) (post : After B A)
    (ready : ∀ u ∈ rs, Row.Ready support horizon u) (len : rs.length = n)
    (bs : List Bytes) (hb : bs ∈ draws n) :
    Close 1 0 ((pool support horizon).flatMap fun x => augmented pre post rs (x,bs))
      ((pool support horizon).flatMap fun x => honest pre post rs (x,bs)) := by
  classical
  by_cases nd : bs.Nodup
  · have size := BatchNonce.draws_length hb
    have snd : (rs.zip bs).map Prod.snd = bs := List.map_snd_zip (by omega)
    obtain ⟨m,pos,perm⟩ := projection (zipped ready hb) (snd.symm ▸ nd)
    have law := ProtectedCounts.close_copies (k:=1) (q:=0)
      (ys:=((pool support horizon).flatMap fun x =>
        (seeded (rs.zip bs) (hashes x)).map (hashes x,·)))
      (fun _ => Nat.le_add_right ..) pos perm
    have seen := law.map (Function.uncurry (observe pre post))
    simp only [List.map_flatMap,List.map_map,Function.comp_def] at seen
    simp only [augmented,if_pos nd]
    exact seen
  · simp only [augmented,if_neg nd]
    exact fun _ => Nat.le_add_right ..

private theorem live_indices (support : NativeRaw.Support) (horizon n : Nat) :
    0 < (indices support horizon n).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map]
  exact BatchNonce.positive _

private theorem middle {I T : Type} {is : List I} {f : I → List T} (pos : 0 < is.length)
    (each : ∀ i ∈ is, 0 < (f i).length) : 0 < (is.flatMap f).length := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos (each i hi)
  exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨i,hi,ht⟩)

-- The number of installed tables may depend on the nonce vector.
-- Uniform averaging over suites is justified separately for each vector.
private theorem changeSuite (old : List Bytes) (f : Profile n pre post)
    (ready : ∀ u ∈ rs, Row.Ready support horizon u) (len : rs.length = n) :
    Close 1 0 (mix (indices support horizon n) (augmented pre post rs))
      (mix (indices support horizon n) (honest pre post rs)) := by
  let worlds := pool support horizon
  let left := fun x bs => augmented pre post rs (x,bs)
  let right := fun x bs => honest pre post rs (x,bs)
  have xp := NativeWorld.live support horizon
  have bp := BatchNonce.positive n
  have lp (x) (hx : x ∈ worlds) (bs) (hb : bs ∈ draws n) : 0 < (left x bs).length :=
    (hybrid old f ready len (x,bs)
      (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨bs,hb,rfl⟩⟩)).1
  have rp (x) (_ : x ∈ worlds) (bs) (_ : bs ∈ draws n) : 0 < (right x bs).length :=
    honest_positive ..
  have lm (bs) (hb : bs ∈ draws n) : 0 < (mix worlds (left · bs)).length :=
    DependentMixture.positive xp (fun x hx => lp x hx bs hb)
  have rm (bs) (hb : bs ∈ draws n) : 0 < (mix worlds (right · bs)).length :=
    DependentMixture.positive xp (fun x hx => rp x hx bs hb)
  refine chain (DependentMixture.positive bp lm) (group worlds (draws n) left xp bp lp)
    (chain (q:=0) (DependentMixture.positive bp rm) ?_ (group worlds (draws n) right xp bp rp).symm)
  apply DependentMixture.combine _ _ _ (fun bs hb => ⟨lm bs hb,rm bs hb⟩)
  intro bs hb
  obtain ⟨first,_⟩ := List.exists_mem_of_length_pos xp
  have lc (x) (_ : x ∈ worlds) : (left x bs).length = (left first bs).length := by
    unfold left augmented
    by_cases nd : bs.Nodup
    · simp only [if_pos nd,actual,List.length_map]
      exact fixed _ x first
    · simp only [if_neg nd,honest,List.length_map,seeded_count]
  have rc (x) (_ : x ∈ worlds) : (right x bs).length = (right first bs).length := by
    simp only [right,honest,List.length_map,seeded_count]
  have l := fun x hx => lp x hx bs hb
  have r := fun x hx => rp x hx bs hb
  exact chain (middle xp l) (constant worlds (left · bs) l lc).symm
    (chain (middle xp r) (installed pre post ready len bs hb) (constant worlds (right · bs) r rc))

/-- One side of the comparison with the common witness-free model. -/
theorem privacy (old : List Bytes) (f : Profile n pre post)
    (ready : ∀ u ∈ rs, Row.Ready support horizon u) (len : rs.length = n) :
    let common := mix (indices support horizon n) (publicView pre post (rs.map Row.toStation))
    0 < common.length ∧
    Close 1 (error n f.Q f.N old.length + n*(3*2^256))
      (runs support horizon pre post rs) common := by
  let is := indices support horizon n
  have positive := live_indices support horizon n
  have each := hybrid old f ready len
  refine ⟨DependentMixture.positive positive (fun z hz => (each z hz).2.1),?_⟩
  have estimate : Close 1 (error n f.Q f.N old.length)
      (mix is (augmented pre post rs)) (mix is (publicView pre post (rs.map Row.toStation))) :=
    DependentMixture.except is _ _ (bad pre old)
      (BatchNonce.budget (pool support horizon) (fun x => (pre.run (hashes x)).1) old n
        (fun x _ => (f.before.2 _ (NativeWorld.xof x)).1))
      (fun z hz => ⟨(each z hz).1,(each z hz).2.1⟩) (fun z hz => (each z hz).2.2)
  have plain := expose support horizon pre post rs
  rw [len] at plain
  have eq (z) (hz : z ∈ is) := seeded_length rs z.2
    ((BatchNonce.draws_length (index_mem hz).2).trans len.symm) (hashes z.1)
  have fixed := constant is (honest pre post rs) (fun z _ => honest_positive _ _ _ z)
    (fun z hz => by rw [honest,List.length_map]; exact eq z hz)
  have law := chain (middle positive (fun z _ => honest_positive pre post rs z)) plain
    (chain (DependentMixture.positive positive (fun z _ => honest_positive pre post rs z)) fixed
      (chain (DependentMixture.positive positive (fun z hz => (each z hz).1))
        (changeSuite old f ready len).symm estimate))
  simpa only [Nat.zero_add,Nat.add_comm] using law

/-- Ordered, fixed public stations with arbitrary plan shapes, varied
    private records and independent padded byte tapes. One adaptive
    prelude and continuation read the same suite as every writer. -/
theorem pairwise (old : List Bytes) (f : Profile n pre post)
    (left : ∀ u ∈ rs, Row.Ready support horizon u)
    (right : ∀ v ∈ ts, Row.Ready support horizon v)
    (len : rs.length = n) (same : rs.map Row.toStation = ts.map Row.toStation) :
    Close 1 (2*(error n f.Q f.N old.length + n*(3*2^256)))
      (runs support horizon pre post rs) (runs support horizon pre post ts) := by
  have size := congrArg List.length same
  simp only [List.length_map] at size
  have l := privacy old f left len
  have r := privacy old f right (size.symm.trans len)
  rw [same] at l
  rw [Nat.two_mul]
  exact chain l.1 l.2 r.2.symm

#print axioms privacy
#print axioms pairwise
end
end No.Series

import SeriesAdaptiveProjection
import SeriesIndependent
import SeriesPrivacy

/- Adaptive private choices on the fixed schedule of public plans.
   Repeated nonce vectors contribute their original mass. The public
   endpoint is exactly the model used by the fixed-list byte simulator. -/
namespace No.Series.Adaptive
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeCalls (Program)
open NativeWorld (Tape hashes pool)
open BatchAdaptive (Strategy post Output map_mix)
open BatchManifest (Profile)
open BatchHybrid (product chain)
open LateMask (Close)
open DependentMixture (mix positive combine)
open SingleRelease (nonces)
noncomputable section

variable {A B : Type} (pre : Program B) (k : Strategy B A)

private def publicTicket (v : Series.Slot) : Ticket B :=
  ⟨layer v,fun _ => file v,file v⟩

private def station (p : Position B) := (p.1.toStation,p.2)

private theorem simulate (x : Tape) (ps : List (Position B)) :
    (product (ps.map (ideal x))).map (interact k pre x) =
      (model pre (post k) (ps.map station) x).map BatchAdaptive.project := by
  have rows (p : Position B) :
      ideal x p = (Series.ideal (station p) x).map (publicTicket (B:=B)) := by
    simp only [ideal,Series.ideal,station,BatchPolicy.model,BatchRows.ideal,List.map_map]
    rfl
  have eq := BatchHybrid.map_product (fun p => Series.ideal (station (B:=B) p) x)
    (publicTicket (B:=B)) ps
  rw [funext rows,← eq]
  simp only [List.map_map,model,Function.comp_def]
  apply List.map_congr_left
  intro ts _
  let h := install (hashes x) (ts.map layer)
  have same := GoldWriterBatch.replay h (pre.run h) (k (pre.run h)) [] (ts.map file)
  rw [List.map_map] at same
  simp only [interact,GoldWriterBatch.execute,List.map_map,publicTicket,Function.comp_def,
    BatchAdaptive.project,view,observe,post]
  exact congrArg (pre.run h,·) same.symm

def common (rs : List (Writer B)) (z : BatchRelease.Index) :=
  (publicView pre (post k) (rs.map Writer.toStation) z).map BatchAdaptive.project

theorem public_eq (rs : List (Writer B)) (x : Tape) {bs : List Bytes}
    (len : bs.length = rs.length) :
    observed pre k ideal rs (x,bs) = (common pre k rs (x,bs)).map (clip bs.Nodup) := by
  rw [marked pre k len (fun _ _ _ mem => (ideal_info mem).1),simulate]
  simp only [common,publicView,List.zip_map_left]
  rfl

variable {pre k} {support : NativeRaw.Support} {horizon n : Nat}
    {rs : List (Writer B)} {x : Tape} {bs : List Bytes}
    (ready : ∀ w ∈ rs, Writer.Ready support horizon w)
    (f : Profile n pre (post k)) (old : List Bytes)

include ready in
theorem fixedSuite (len : rs.length = n) (hx : x ∈ pool support horizon) :
    let left := fun bs => observed pre k real rs (x,bs)
    let right := fun bs => observed pre k ideal rs (x,bs)
    Close 1 (n * rate f.Q f.N old.length)
      (mix (BatchNonce.draws n) left) (mix (BatchNonce.draws n) right) := by
  subst n
  intro left right
  have each w hw b hb := live (pre.run (hashes x)) (ready w hw) hx (b:=b) hb
  have l := (independent rs nonces (real x) nonces_live
    (fun w hw b hb => (each w hw b hb).1)).map (masked pre k x)
  have r := (independent rs nonces (ideal x) nonces_live
    (fun w hw b hb => (each w hw b hb).2)).map (masked pre k x)
  rw [map_mix] at l r
  have pos : 0 < ((product (rs.map (draws (real x)))).map (masked pre k x)).length := by
    rw [List.length_map]
    apply BatchHybrid.positive_map
    exact fun w hw => positive nonces_live (fun b hb => (each w hw b hb).1)
  have alive : 0 < ((product (rs.map (draws (ideal x)))).map (masked pre k x)).length := by
    rw [List.length_map]
    apply BatchHybrid.positive_map
    exact fun w hw => positive nonces_live (fun b hb => (each w hw b hb).2)
  have h := chain pos l (chain alive (conditional f old ready rfl hx) r.symm)
  rw [Nat.add_zero,Nat.zero_add] at h
  exact h

def distinctNonces (z : BatchRelease.Index) := z.2.Nodup

private theorem collisions (support : NativeRaw.Support) (horizon n : Nat) :
    let is := indices support horizon n
    2^256 * Distance.count is (fun z => ¬distinctNonces z) ≤ n*(n-1)/2 * is.length := by
  intro is
  have h := BatchNonce.budget (Q:=0) (pool support horizon) (fun _ => []) [] n
    (fun _ _ => Nat.le_refl _)
  simp only [List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.zero_add] at h
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) h
  exact fun _ _ bad good => bad good.1

private theorem clipped_length {X : Type} (p : Prop) {xs : List X} (pos : 0 < xs.length) :
    0 < (xs.map (clip p)).length := by simpa using pos

private theorem mix_congr {I X : Type} {is : List I} {g h : I → List X}
    (same : ∀ i ∈ is, g i = h i) : mix is g = mix is h := by
  have eq : DependentMixture.width is g = DependentMixture.width is h := by
    induction is with
    | nil => rfl
    | cons i tail ih =>
      obtain ⟨head,rest⟩ := List.forall_mem_cons.mp same
      simp only [DependentMixture.width,List.foldr_cons,head] at *
      rw [ih rest]
  rw [mix,mix,eq,List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun i hi => by rw [same i hi])

include ready in
theorem clipped (len : rs.length = n) :
    let is := indices support horizon n
    Close 1 (n * rate f.Q f.N old.length)
      (mix is fun z => (honest pre k rs z).map (clip (distinctNonces z)))
      (mix is fun z => (common pre k rs z).map (clip (distinctNonces z))) := by
  subst n
  intro is
  let worlds := pool support horizon
  let bs := BatchNonce.draws rs.length
  let left := fun x v => (honest pre k rs (x,v)).map (clip v.Nodup)
  let right := fun x v => observed pre k ideal rs (x,v)
  let middle := fun x v => observed pre k real rs (x,v)
  have xp := NativeWorld.live support horizon
  have bp := BatchNonce.positive rs.length
  have lp (x) (_ : x ∈ worlds) (v) (_ : v ∈ bs) : 0 < (left x v).length :=
    clipped_length _ (honest_live ..)
  have mp (x) (hx : x ∈ worlds) (v) (hv : v ∈ bs) : 0 < (middle x v).length :=
    (observed_live pre k (prepared ready hv) hx).1
  have rp (x) (hx : x ∈ worlds) (v) (hv : v ∈ bs) : 0 < (right x v).length :=
    (observed_live pre k (prepared ready hv) hx).2
  have aligned : Close 1 0 (mix is fun z => left z.1 z.2) (mix is fun z => middle z.1 z.2) := by
    have l (v) (hv : v ∈ bs) := positive xp (fun x hx => lp x hx v hv)
    have m (v) (hv : v ∈ bs) := positive xp (fun x hx => mp x hx v hv)
    refine chain (positive bp l) (Series.group worlds bs left xp bp lp)
      (chain (q:=0) (positive bp m) ?_ (Series.group worlds bs middle xp bp mp).symm)
    apply combine _ _ _ (fun v hv => ⟨l v hv,m v hv⟩)
    exact fun v hv => installed pre k (prepared ready hv) (BatchNonce.draws_length hv)
  have replaced : Close 1 (rs.length * rate f.Q f.N old.length)
      (mix is fun z => middle z.1 z.2) (mix is fun z => right z.1 z.2) := by
    have m (x) (hx : x ∈ worlds) := positive bp (mp x hx)
    have r (x) (hx : x ∈ worlds) := positive bp (rp x hx)
    have h := combine worlds (fun x => mix bs (middle x)) (fun x => mix bs (right x))
      (fun x hx => ⟨m x hx,r x hx⟩) (fun _ hx => fixedSuite ready f old rfl hx)
    have result := chain (positive xp m) (Series.groupFirst worlds bs middle xp bp mp)
      (chain (positive xp r) h (Series.groupFirst worlds bs right xp bp rp).symm)
    rw [Nat.add_zero,Nat.zero_add] at result
    exact result
  have eq : (mix is fun z => right z.1 z.2) =
      (mix is fun z => (common pre k rs z).map (clip (distinctNonces z))) := by
    apply mix_congr
    intro z hz
    exact public_eq pre k rs z.1 (BatchNonce.draws_length (index_mem hz).2)
  have mid : 0 < (mix is fun z => middle z.1 z.2).length := by
    have pos : 0 < is.length := SaltedBatch.Schedule.positive_flat xp
      (fun _ => by rw [List.length_map]; exact bp)
    exact positive pos (fun z hz => mp _ (index_mem hz).1 _ (index_mem hz).2)
  rw [eq] at replaced
  have near := chain mid aligned replaced
  rw [Nat.zero_add] at near
  exact near

-- The same simulation target serves every private policy. The second
-- charge for the postlude covers its reads before each private choice.
-- Repeated nonces are charged only once on the entire schedule.
theorem price (n Q N prior : Nat) :
    n*(3*2^256) + (n * rate Q N prior + n*(n-1)/2 * 2^256) = error n Q N prior := by
  unfold rate error BatchRelease.error BatchRelease.collisions ProtectedSelection.Protocol.cost
  generalize (2:Nat)^256 = b
  generalize (2:Nat)^254 = d
  simp only [Nat.two_mul,Nat.mul_add]
  ac_rfl

theorem privacy (old : List Bytes) (f : Profile n pre (post k))
    (ready : ∀ w ∈ rs, Writer.Ready support horizon w) (len : rs.length = n) :
    let target := (mix (indices support horizon n)
      (publicView pre (post k) (rs.map Writer.toStation))).map BatchAdaptive.project
    0 < target.length ∧
      Close 1 (error n f.Q f.N old.length) (runs support horizon pre k rs) target := by
  subst n
  intro target
  let is := indices support horizon rs.length
  have pos : 0 < is.length := SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
    (fun _ => by rw [List.length_map]; exact BatchNonce.positive _)
  have hp (z) (_ : z ∈ is) := honest_live pre k rs z
  have cp (z) (hz : z ∈ is) : 0 < (common pre k rs z).length := by
    obtain ⟨hx,hb⟩ := index_mem hz
    have live := (observed_live pre k (prepared ready hb) hx).2
    rw [public_eq pre k rs z.1 (BatchNonce.draws_length hb),List.length_map] at live
    exact live
  have restore := unclip is distinctNonces (honest pre k rs) (common pre k rs)
    pos (fun z hz => ⟨hp z hz,cp z hz⟩) (collisions ..) (clipped ready f old rfl)
  have constant := Series.constant is (honest pre k rs) hp (fun z hz => by
    rw [honest,List.length_map]
    exact seed_length rs (BatchNonce.draws_length (index_mem hz).2) _)
  have middle : 0 < (is.flatMap (honest pre k rs)).length :=
    SaltedBatch.Schedule.positive_flat pos (fun _ => honest_live ..)
  have whole := chain middle (expose pre k rs support horizon)
    (chain (positive pos hp) constant restore)
  rw [Nat.zero_add,price] at whole
  unfold target
  rw [map_mix]
  exact ⟨positive pos cp,whole⟩

#print axioms public_eq
#print axioms clipped
#print axioms price
#print axioms privacy
end
end No.Series.Adaptive

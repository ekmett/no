import BatchStep

/- A fixed number of attempts over one public plan. Each record may
   differ. The observer chooses any finite prelude, then sees the
   whole ordered list of files and refusals and can continue reading
   the same suite. Nothing is conditioned on successful issuance. -/
namespace No.BatchRelease
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open NativeCalls (Program Entry)
open OrdinaryPrivacy (RecordInput)
open SingleRelease (Source Space Allocated Original nonces)
open BatchHybrid (product)
open BatchRows (After View Slot Item layers full files view)
open BatchManifest (Profile)
open BatchNonce (Good draws)
open DependentMixture (mix)
open ProtectedSelection.Protocol (cost)
noncomputable section
set_option exponentiation.threshold 520

abbrev Index := Tape × List Bytes
variable {P : Record.Plan} {A B : Type} (c : Source P) (s : Space P)
  (pre : Program B) (post : After B A) (r : Nat) (ws : List (RecordInput P))

def indices := s.suites.flatMap fun x => (draws r).map (x,·)

def actual (i : Index) :=
  (product ((i.2.zip ws).map (BatchRows.real c s i.1))).map (view P i.1 pre post)

def model (i : Index) :=
  (product (i.2.map (BatchRows.ideal c s i.1))).map (view P i.1 pre post)

def real := mix (indices s ws.length) (actual c s pre post ws)
def ideal := mix (indices s r) (model c s pre post)

def bad (pre : Program B) (old : List Bytes) (i : Index) :=
  ¬Good (pre.run (hashes i.1)).1 old i.2

def collisions (r q prior : Nat) := r*(q+prior) + r*(r-1)/2
def error (r q n prior : Nat) := r * cost n + 2^256 * collisions r q prior

theorem live : 0 < (indices s r).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map]
  exact BatchNonce.positive _

variable {c s pre post r ws} {support : NativeRaw.Support} {blocks : Nat}
    {i : Index} {bs : List Bytes} {x : Tape} (old : List Bytes) (f : Profile r pre post)

theorem mem (hit : i ∈ indices s r) : i.1 ∈ s.suites ∧ i.2 ∈ draws r := by
  obtain ⟨_,hx,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,hb,rfl⟩ := List.mem_map.mp h
  exact ⟨hx,hb⟩

theorem budget (s : Space P) :
    2^256 * Distance.count (indices s r) (bad pre old) ≤
      collisions r f.Q old.length * (indices s r).length :=
  BatchNonce.budget s.suites (fun x => (pre.run (hashes x)).1) old r
    (fun x _ => (f.before.2 _ (NativeWorld.xof x)).1)

private theorem sizes (len : ws.length = r) (chosen : bs ∈ draws r) :
    (bs.zip ws).length = r ∧ (bs.zip ws).map Prod.fst = bs := by
  have size := BatchNonce.draws_length chosen
  exact ⟨by simp [size,len],List.map_fst_zip (by omega)⟩

theorem point (ok : Allocated c s support blocks)
    (len : ws.length = r) (hit : i ∈ indices s r) :
    0 < (actual c s pre post ws i).length ∧
    0 < (model c s pre post i).length ∧
    (¬bad pre old i → LateMask.Close 1 (r * cost f.N)
      (actual c s pre post ws i) (model c s pre post i)) := by
  obtain ⟨hx,hb⟩ := mem hit
  obtain ⟨size,nonce⟩ := sizes len hb
  have sub : (i.2.zip ws).map Prod.fst ⊆ nonces := nonce.symm ▸ BatchNonce.inside hb
  have each (j : Item P) (mem : j ∈ i.2.zip ws) :=
    BatchRows.positive (i:=j) ok hx (sub (List.mem_map_of_mem mem))
  refine ⟨?_,?_,?_⟩
  · rw [actual,List.length_map]
    exact BatchHybrid.positive_map (fun j hj => (each j hj).1)
  · rw [model,List.length_map,← nonce,List.map_map]
    simp only [Function.comp_def]
    exact BatchHybrid.positive_map (fun j hj => (each j hj).2)
  intro good
  have safe : Good (pre.run (hashes i.1)).1 old i.2 := Classical.byContradiction good
  have result := BatchRows.conditional ok hx f (i.2.zip ws) size sub (nonce.symm ▸ safe)
  rw [nonce] at result
  exact result

theorem privacy (ok : Allocated c s support blocks) (len : ws.length = r) :
    let left := real c s pre post ws
    let right := ideal c s pre post r
    0 < left.length ∧ 0 < right.length ∧
    LateMask.Close 1 (error r f.Q f.N old.length) left right := by
  unfold real ideal
  rw [len]
  have each := fun j hj => point old f ok len (i:=j) hj
  refine ⟨DependentMixture.positive (live s r) (fun j hj => (each j hj).1),
    DependentMixture.positive (live s r) (fun j hj => (each j hj).2.1),?_⟩
  exact DependentMixture.except _ _ _ _ (budget old f s)
    (fun j hj => ⟨(each j hj).1,(each j hj).2.1⟩)
    (fun j hj => (each j hj).2.2)

-- The observer-selected prelude, producers and continuation all
-- use the installed suite. Its law is uniform at each nonce vector.
def coinCount (s : Space P) (bs : List Bytes) :=
  (product (bs.map (BatchSuite.draws s))).length

def Uniform (c : Source P) (s : Space P) (ws : List (RecordInput P)) :=
  ∀ bs ∈ draws ws.length,
    let rows := fun x => product ((bs.zip ws).map (BatchRows.real c s x))
    0 < coinCount s bs ∧
    (∀ x ∈ s.suites, (rows x).length = coinCount s bs) ∧
    (s.suites.flatMap fun x => (rows x).map (full P x)).Perm
      (ProverBytes.Draw.copiesOf (coinCount s bs) (s.suites.map hashes))

theorem uniform (ok : Allocated c s support blocks) (ws : List (RecordInput P)) :
    Uniform c s ws := by
  intro bs mem rows
  obtain ⟨_,nonce⟩ := sizes (ws:=ws) rfl mem
  have sub : (bs.zip ws).map Prod.fst ⊆ nonces := nonce.symm ▸ BatchNonce.inside mem
  have balanced (x) : (rows x).length = coinCount s bs := by
    have h := congrArg List.length (BatchRows.projection c s x (bs.zip ws))
    rw [List.length_map,nonce] at h
    exact h
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s.suites
    (List.ne_nil_of_length_pos (NativeWorld.live ..))
  have perm := BatchRows.uniform ok sub
  rw [nonce] at perm
  refine ⟨?_,fun x _ => balanced x,perm⟩
  rw [← balanced x]
  exact BatchHybrid.positive_map fun i hi =>
    (BatchRows.positive (i:=i) ok hx (sub (List.mem_map_of_mem hi))).1

def Verified (c : Source P) (s : Space P) (pre : Program B) (old : List Bytes)
    (ws : List (RecordInput P)) :=
  ∀ i ∈ indices s ws.length, ∀ vs ∈ product ((i.2.zip ws).map (BatchRows.real c s i.1)),
    let suite := full P i.1 vs
    NativeJoint.Xof suite ∧ (files vs).length = ws.length ∧
    (∀ f ∈ files vs, ∀ b, f = some b →
      GoldCRTReader.verify suite c.fuel .padded c.text b = true) ∧
    (¬bad pre old i →
      pre.run suite = pre.run (hashes i.1) ∧
      ∀ e ∈ (pre.run suite).1, ∀ n,
        NativeJoint.stream suite e.query.engine e.query.input n =
          NativeJoint.stream (hashes i.1) e.query.engine e.query.input n)

theorem verified (c : Source P) (s : Space P) (pre : Program B) (ws : List (RecordInput P)) :
    Verified c s pre old ws := by
  intro i inside vs picked suite
  have hb := (mem inside).2
  obtain ⟨size,nonce⟩ := sizes (ws:=ws) rfl hb
  have names := (BatchRows.names picked (fun _ _ h => BatchRows.real_nonce h)).trans nonce
  refine ⟨BatchSuite.xof _ _ _ (NativeWorld.xof _),?_,
    BatchRows.verified picked (fun _ h => ?_),?_⟩
  · have eq := congrArg List.length names
    rw [List.length_map,BatchNonce.draws_length hb] at eq
    rw [files,List.length_map,eq]
  · apply BatchNonce.inside hb
    rw [← nonce]
    exact List.mem_map_of_mem h
  intro good
  have safe : Good (pre.run (hashes i.1)).1 old (vs.map Slot.nonce) := by
    rw [names]
    exact Classical.byContradiction good
  have same := BatchRows.preserve (P:=P) safe
  refine ⟨same,?_⟩
  rw [show pre.run suite = _ from same]
  intro e seen n
  apply BatchSuite.preserve _ _ _ (old:=old) _ seen n
  intro v hit
  obtain ⟨_,origin,rfl⟩ := List.mem_map.mp hit
  exact safe.2 _ (List.mem_map_of_mem origin)

def Logs (s : Space P) :=
  NativeManifest.Fits pre s.support f.Q s.blocks ∧
  ∀ h, NativeJoint.Xof h → ∀ vs, vs.length = r → BatchManifest.Short vs →
    NativeManifest.Fits (post (pre.run h) vs) s.support f.N s.blocks

-- The record at each position is the comparison expansion of that
-- position's original checked assignment. The nonce and tape draws
-- have no influence on this list.
inductive Records (P : Record.Plan) : List (List Nat) → List (RecordInput P) → Prop where
  | nil : Records P [] []
  | cons {x xs w ws} (record : Original w x) (tail : Records P xs ws) :
      Records P (x::xs) (w::ws)

theorem records (c : Source P) (xs : List (List Nat))
    (valid : ∀ x ∈ xs, Record.check P x = true) :
    ∃ ws, ws.length = xs.length ∧ Records P xs ws := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp valid
    obtain ⟨w,record⟩ := SingleRelease.checked c x h
    obtain ⟨ws,size,rest⟩ := ih hs
    exact ⟨w::ws,by simp [size],.cons record rest⟩

def Conclusion (c : Source P) (s : Space P) :=
  Logs f s ∧
  2^256 * Distance.count (indices s r) (bad pre old) ≤
    collisions r f.Q old.length * (indices s r).length ∧
  ∀ xs, xs.length = r → (∀ x ∈ xs, Record.check P x = true) →
    ∃ ws, Records P xs ws ∧ Uniform c s ws ∧ Verified c s pre old ws ∧
      0 < (real c s pre post ws).length ∧ 0 < (ideal c s pre post r).length ∧
      LateMask.Close 1 (error r f.Q f.N old.length)
        (real c s pre post ws) (ideal c s pre post r)

theorem combine (ok : Allocated c s support blocks)
    (addr : f.support ⊆ support) (width : f.W ≤ blocks) :
    Conclusion old f c s := by
  let g := f.grow s.support f.Q s.blocks f.N (List.Subset.trans addr ok.addresses)
    (Nat.le_refl _) (Nat.le_trans width ok.widths) (Nat.le_refl _)
  refine ⟨⟨g.before,g.after⟩,budget old f s,?_⟩
  intro xs len valid
  obtain ⟨ws,size,correspondence⟩ := records c xs valid
  exact ⟨ws,correspondence,uniform ok ws,verified old c s pre ws,
    privacy old f ok (size.trans len)⟩

def Stable (c : Source P) (s : Space P) :=
  ∀ (p : ProtectedPrefix.Prefix) (other : NativeFri.Suite),
    p.source = c.text → p.fuel = c.fuel →
    ∀ (d : OrdinaryPrivacy.Setup p P) (e : OrdinaryPrivacy.Setup {p with hash:=other} P),
      SingleRelease.Matches s p.hash other → ∀ w t salt table,
        (OrdinaryPrivacy.prior e w t salt).ordinary table =
          (OrdinaryPrivacy.prior d w t salt).ordinary table

/-- Fix the observer, length and public plan first. The same finite
    support works for every list of checked assignments, including
    lists with repetition. Earlier nonce use is included in the error. -/
theorem experiment (c : Source P) (extra : NativeRaw.Support) (blocks : Nat) :
    ∃ L s, Allocated c s (f.support ++ extra ++ PublicSupport.addresses L)
      (max (max f.W blocks) L) ∧ Stable c s ∧ Conclusion old f c s := by
  obtain ⟨L,law⟩ := SingleRelease.threshold c
  obtain ⟨s,ok⟩ := SingleRelease.prepare c
    (f.support ++ extra ++ PublicSupport.addresses L) (max (max f.W blocks) L)
  refine ⟨L,s,ok,?_,combine old f ok
    (fun _ hit => List.mem_append_left _ (List.mem_append_left _ hit))
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))⟩
  intro p other source fuel d e same
  have width : L ≤ 32*s.blocks := by
    have le := Nat.le_trans (Nat.le_max_right ..) ok.widths
    omega
  exact law p other source fuel d e (PublicSupport.of_width d.xof e.xof width
    (fun g m hit => same g m (ok.addresses (List.mem_append_right _ hit))))

/-- The public manifest follows from the two observer programs.
    The continuation sees all prior replies, ordered optional files
    and refusals. Its output and both call traces are observable. -/
theorem batch (c : Source P) (r : Nat) (pre : Program B) (post : After B A)
    (extra : NativeRaw.Support) (blocks : Nat) :
    let profile := BatchManifest.plan r pre post
    ∃ L s, Allocated c s (profile.support ++ extra ++ PublicSupport.addresses L)
      (max (max profile.W blocks) L) ∧ Stable c s ∧ Conclusion old profile c s :=
  experiment old (BatchManifest.plan r pre post) c extra blocks

#print axioms point
#print axioms privacy
#print axioms uniform
#print axioms verified
#print axioms records
#print axioms combine
#print axioms experiment
#print axioms batch
end
end No.BatchRelease

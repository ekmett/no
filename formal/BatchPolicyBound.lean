import BatchPolicyReplay
import BatchUniform

/- Mix over the fresh nonce inside each product coordinate. This
   preserves the nonce law even when the table sizes vary. Replacing
   the simulated positions from left to right leaves an actual prefix
   and a suffix that requires no private inputs. -/
namespace No.BatchPolicy
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open OrdinaryPrivacy (RecordInput)
open SingleRelease (Source Space Allocated nonces)
open BatchAdaptive (Strategy Output Event Prelude compile post)
open BatchRows (Slot)
open BatchSuite (Overlay oracleAt install)
open BatchHybrid (product)
open DependentMixture (mix)
open ProtectedNonce (Safe)
open ProtectedSelection.Protocol (cost)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {A B : Type} {c : Source P} {s : Space P}
  {x : Tape} {b : Bytes} {k : Strategy B A} {policy : Policy B P}
  {pre : Program B} {r : Nat} {a : NativeRaw.Support} {w : Nat}
  {l rest : List (Writer P)} {old : List Bytes}

open BatchAdaptive (map_mix)
open DependentMixture (positive)
open LateMask (Close)

private theorem origin {I X : Type} {is : List I} {xs : I → List X} {y : X}
    (hit : y ∈ mix is xs) : ∃ i ∈ is, y ∈ xs i := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,hy,h⟩ := List.mem_flatten.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hy
  exact ⟨i,hi,h⟩

def rows (r : Nat) (xs : Bytes → List (Writer P)) :=
  product ((List.range r).map fun _ => mix nonces xs)

private theorem picked {I X : Type} {is : List I} {vs : List X} {zs : List X}
    (hit : vs ∈ product (is.map fun _ => zs)) :
    vs.length = is.length ∧ ∀ v ∈ vs, v ∈ zs := by
  induction BatchHybrid.mem.mp hit with
  | nil => simp
  | cons h tail ih =>
    have ih := ih (BatchHybrid.mem.mpr tail)
    exact ⟨congrArg Nat.succ ih.1,List.forall_mem_cons.mpr ⟨h,ih.2⟩⟩

theorem present {vs : List (Writer P)} (hit : vs ∈ rows r (actual c s x)) :
    ∀ v ∈ vs, Real c s x v :=
  fun v hv => origin ((picked hit).2 v hv)

private theorem live (witness : RecordInput P) (ok : Allocated c s a w)
    (hx : x ∈ s.suites) (hb : b ∈ nonces) :
    0 < (actual c s x b).length ∧ 0 < (model c s x b).length := by
  have law := BatchRows.positive (i:=(b,witness)) ok hx hb
  rw [← actual_pick,← model_pick _ _ _ _ witness,List.length_map,List.length_map] at law
  exact law

private theorem nonempty : 0 < nonces.length := by
  rw [SingleRelease.nonces,ProverBytes.size]
  exact Nat.pow_pos (by decide)

def rate (r Q N prior : Nat) := cost N + 2^256 * (Q + N + (prior + (r-1)))

variable (old : List Bytes) (f : BatchManifest.Profile r pre (post k))

theorem change_one (ok : Allocated c s a w) (hx : x ∈ s.suites)
    (left : ∀ v ∈ l, Real c s x v) (right : ∀ v ∈ rest, Sim v)
    (len : l.length + 1 + rest.length = r) (policy : Policy B P) :
    let out := fun v => interact k policy pre x (l ++ v::rest)
    Close 1 (rate r f.Q f.N old.length)
      ((mix nonces (actual c s x)).map out) ((mix nonces (model c s x)).map out) := by
  intro out
  let es := calls k policy pre x l rest
  let previous := names old l rest
  have le : es.length + previous.length ≤ f.Q + f.N + (old.length + (r-1)) := by
    apply Nat.add_le_add (counts x pre k policy f left right len)
    simp only [previous,names,layers,List.length_append,List.length_map]
    omega
  have budget := Nat.le_trans (ProtectedNonce.coarse
    (fun _ hb => LateMask.draw_length hb) ProtectedNonce.uniform es previous)
    (Nat.mul_le_mul_right _ le)
  rw [map_mix,map_mix]
  apply DependentMixture.except _ _ _ _ budget
  · intro b hb
    rw [List.length_map,List.length_map]
    exact live (policy (pre.run (hashes x),[])) ok hx hb
  · intro b hb good
    exact single f ok hx left right len hb (old:=old) (Classical.byContradiction good)

theorem conditional (ok : Allocated c s a w) (hx : x ∈ s.suites) (policy : Policy B P) :
    let left := (rows r (actual c s x)).map (interact k policy pre x)
    let right := (rows r (model c s x)).map (simulate k pre x)
    0 < left.length ∧ 0 < right.length ∧
      Close 1 (r * rate r f.Q f.N old.length) left right := by
  have alive := fun b hb => live (policy (pre.run (hashes x),[])) ok hx (b:=b) hb
  have left := positive (r:=actual c s x) nonempty (fun b h => (alive b h).1)
  have right := positive (r:=model c s x) nonempty (fun b h => (alive b h).2)
  have constant {vs : List (Writer P)} {is : List Nat}
      (hr : vs ∈ product (is.map fun _ => mix nonces (model c s x))) : ∀ v ∈ vs, Sim v := by
    intro v hv
    obtain ⟨_,_,hit⟩ := origin ((picked hr).2 _ hv)
    exact model_sim hit
  refine ⟨?_,?_,?_⟩
  · rw [List.length_map]
    exact BatchHybrid.positive_map (fun _ _ => left)
  · rw [List.length_map]
    exact BatchHybrid.positive_map (fun _ _ => right)
  have eq := List.map_congr_left (l:=rows r (model c s x))
    (fun vs hv => agree (x:=x) k policy pre (constant hv))
  rw [← eq]
  have law := BatchHybrid.hybrid (List.range r) (fun _ => mix nonces (model c s x))
    (fun _ => mix nonces (actual c s x)) (interact k policy pre x)
    (q:=rate r f.Q f.N old.length) (fun _ _ => ⟨right,left⟩)
  rw [List.length_range] at law
  apply LateMask.Close.symm
  apply law
  intro is i js size l hl rest hr
  have n := congrArg List.length size
  rw [List.length_range,List.length_append,List.length_cons] at n
  have len : l.length + 1 + rest.length = r := by
    rw [(picked hl).1,(picked hr).1]
    omega
  exact (change_one old f ok hx (l:=l) (fun v h => origin ((picked hl).2 v h))
    (constant hr) len policy).symm

def real (c : Source P) (s : Space P) (r : Nat) (pre : Program B) (k : Strategy B A)
    (policy : Policy B P) :=
  mix s.suites fun x => (rows r (actual c s x)).map (interact k policy pre x)

def ideal (c : Source P) (s : Space P) (r : Nat) (pre : Program B) (k : Strategy B A) :=
  mix s.suites fun x => (rows r (model c s x)).map (simulate k pre x)

theorem privacy (ok : Allocated c s a w) (policy : Policy B P) :
    let left := real c s r pre k policy
    let right := ideal c s r pre k
    0 < left.length ∧ 0 < right.length ∧
      Close 1 (r * rate r f.Q f.N old.length) left right := by
  have each := fun x hx => conditional old f ok (x:=x) hx policy
  exact ⟨positive (NativeWorld.live ..) (fun x hx => (each x hx).1),
    positive (NativeWorld.live ..) (fun x hx => (each x hx).2.1),
    DependentMixture.combine _ _ _ (fun x hx => ⟨(each x hx).1,(each x hx).2.1⟩)
      (fun x hx => (each x hx).2.2)⟩

theorem projection (c : Source P) (s : Space P) (x : Tape) (r : Nat) :
    (rows r (actual c s x)).map layers =
      product ((List.range r).map fun _ => mix nonces (BatchSuite.draws s)) := by
  unfold rows layers
  rw [BatchHybrid.map_product]
  simp only [map_mix,actual,List.map_flatMap,
    List.map_map,Function.comp_def,Writer.layer]
  rfl

def Uniform (c : Source P) (s : Space P) (r : Nat) :=
  let draws := product ((List.range r).map fun _ => mix nonces (BatchSuite.draws s))
  (∀ x, (rows r (actual c s x)).length = draws.length) ∧
    (s.suites.flatMap fun x =>
      (rows r (actual c s x)).map fun vs => install P (hashes x) (layers vs)).Perm
      (ProverBytes.Draw.copiesOf draws.length (s.suites.map hashes))

theorem uniform (ok : Allocated c s a w) (r : Nat) : Uniform c s r := by
  unfold Uniform
  intro draws
  refine ⟨?_,?_⟩
  · intro x
    have size := congrArg List.length (projection c s x r)
    rwa [List.length_map] at size
  · have eq (x : Tape) :
        ((rows r (actual c s x)).map fun vs => install P (hashes x) (layers vs)) =
          draws.map (install P (hashes x)) := by
      rw [← show _ = draws from projection c s x r,List.map_map]
      rfl
    simp only [eq]
    exact (MaskedView.swap s.suites draws (fun x => install P (hashes x))).trans
      (BatchSuite.random ok r)

-- A choice of original assignments suffices. Comparison expansion
-- is internal and is performed at each history separately.
theorem checked (c : Source P) (inputs : History B → List Nat)
    (valid : ∀ t, Record.check P (inputs t) = true) :
    ∃ policy : Policy B P, ∀ t, SingleRelease.Original (policy t) (inputs t) :=
  Classical.axiomOfChoice fun t => SingleRelease.checked c _ (valid t)

def Verified (c : Source P) (s : Space P) (r : Nat) :=
  ∀ x ∈ s.suites, ∀ vs ∈ rows r (actual c s x),
    let h := install P (hashes x) (layers vs)
    NativeJoint.Xof h ∧
    ∀ policy : Policy B P, ∀ out ∈ produce k policy h (pre.run h) (layers vs) [] vs,
      ∀ bs, out = some bs → GoldCRTReader.verify h c.fuel .padded c.text bs = true

theorem verifies (c : Source P) (s : Space P) (r : Nat) :
    Verified (k:=k) (pre:=pre) c s r := by
  intro x _ vs hit h
  exact ⟨BatchSuite.xof _ _ _ (NativeWorld.xof _),fun policy =>
    verified k policy h (pre.run h) (present hit) [] (List.Subset.refl _)⟩

/-- One public source and cap. The same model applies to every
    policy based on the prelude and chronological public transcript.
    Oracle reads can be interleaved with attempts and refusals. -/
theorem adaptive (c : Source P) (r : Nat) (pre : Program B) (k : Strategy B A)
    (extra : NativeRaw.Support) (blocks : Nat) :
    let profile := BatchManifest.plan r pre (post k)
    ∃ L s, Allocated c s (profile.support ++ extra ++ PublicSupport.addresses L)
      (max (max profile.W blocks) L) ∧ BatchRelease.Stable c s ∧
      BatchRelease.Logs profile s ∧ Uniform c s r ∧ Verified (k:=k) (pre:=pre) c s r ∧
      ∀ policy : Policy B P, 0 < (real c s r pre k policy).length ∧
        0 < (ideal c s r pre k).length ∧
        Close 1 (r * rate r profile.Q profile.N old.length)
          (real c s r pre k policy) (ideal c s r pre k) := by
  obtain ⟨L,s,ok,stable,log,_⟩ := BatchRelease.batch old c r pre (post k) extra blocks
  exact ⟨L,s,ok,stable,log,uniform ok r,verifies c s r,
    fun policy => privacy old (BatchManifest.plan r pre (post k)) ok policy⟩

#print axioms change_one
#print axioms conditional
#print axioms privacy
#print axioms uniform
#print axioms checked
#print axioms verifies
#print axioms adaptive
end
end No.BatchPolicy

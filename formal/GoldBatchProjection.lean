import GoldBatchSource

/- A single suite is drawn for the whole batch. Keep the ordered
   seeds together with that suite while averaging out the independent
   leaf tables. The same argument covers repeated nonces. -/
namespace No.GoldWriterBatch
open Encoding (Bytes)
open NativeWorld (hashes)
open SingleRelease (Source Space Allocated nonces)
open GoldWriterSpace (Supply)
open GoldWriterPool (tables commute)
open DependentMixture (mix width pad)
open ProverBytes.Draw (copiesOf)
open ProtectedTapes (repeat_same)
open BatchSuite (install)
noncomputable section

variable {P : Record.Plan} {s : Space P} {c : Source P}
  {extra : NativeRaw.Support} {blocks m : Nat} {A B : Type}

private theorem nested {xs ys : List A} (n : Nat) (h : xs.Perm (copiesOf m ys)) :
    (copiesOf n xs).Perm (copiesOf (n*m) ys) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact .refl _
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*m) m,copiesOf,List.replicate_succ,List.flatten_cons,
      copiesOf,← List.replicate_append_replicate,List.flatten_append]
    exact h.append ih

private theorem collect (is : List A) (f g : A → List B)
    (law : ∀ i ∈ is, (f i).Perm (copiesOf m (g i))) :
    (is.flatMap f).Perm (copiesOf m (is.flatMap g)) := by
  apply (GoldView.Script.groups is f _ law).trans
  have swap := commute is (List.range m) (fun i _ => g i)
  simpa only [List.flatMap_def,List.map_const',List.length_range,copiesOf] using swap

private theorem label {xs ys : List A} (h : xs.Perm (copiesOf m ys)) (f : A → B) :
    (xs.map f).Perm (copiesOf m (ys.map f)) := by
  simpa only [copiesOf,List.map_flatten,List.map_replicate] using h.map f

def withSlot (s : Space P) (v : Slot) :=
  s.suites.map fun x => (v.1,install P (hashes x) [layer v])

def withSeed (s : Space P) (a : Seed) :=
  s.suites.map fun x => (a,hashes x)

def fiber (s : Space P) (supply : Supply P) (b : Bytes) :=
  (seeds supply b).flatMap fun a => (tables s b).map fun t => (a,t.2)

theorem at_nonce (ok : Allocated c s extra blocks) (supply : Supply P)
    {b : Bytes} (hb : b ∈ nonces) :
    ((fiber s supply b).flatMap (withSlot s)).Perm
      (copiesOf (tables s b).length ((seeds supply b).flatMap (withSeed s))) := by
  rw [fiber,List.flatMap_assoc]
  apply collect
  intro a hit
  rw [List.flatMap_map]
  have tagged := label (ok.uniform b hb).2 (fun h => (a,h))
  simp only [ProtectedXof.Manifest.pool,List.map_flatMap,List.map_map,Function.comp_def] at tagged
  apply (MaskedView.swap (tables s b) s.suites
    (fun t x => (a,install P (hashes x) [layer (a,t.2)]))).trans
  simp only [layer,seeds_nonce hit]
  exact tagged

private theorem padded (ok : Allocated c s extra blocks) (supply : Supply P)
    {b : Bytes} (hb : b ∈ nonces) :
    let w := width nonces (fiber s supply)
    ((pad w (fiber s supply b)).flatMap (withSlot s)).Perm
      (copiesOf (w / count supply) ((seeds supply b).flatMap (withSeed s))) := by
  intro w
  let k := w / (fiber s supply b).length
  have size : (fiber s supply b).length = (tables s b).length * count supply := by
    simp [fiber,List.length_flatMap,List.map_const',List.sum_replicate_nat,seeds_length,
      Nat.mul_comm]
  have len : k * ((tables s b).length * count supply) = w := by
    have h := (DependentMixture.fiber (fiber s supply) hb).1
    rw [← size]
    exact (ProtectedCounts.length_copies _ _).symm.trans h
  have ratio : k * (tables s b).length = w / count supply := by
    rw [← len,← Nat.mul_assoc,Nat.mul_div_cancel _ (count_pos supply)]
  rw [← ratio]
  apply (ProtectedCounts.lift_copies (withSlot s)
    (List.Perm.refl (copiesOf k (fiber s supply b)))).trans
  exact nested k (at_nonce ok supply hb)

-- Every nonce contributes the same number of copies of its seed
-- population, even when the number of leaf replies depends on it.
private theorem coordinate (ok : Allocated c s extra blocks) (supply : Supply P) :
    ∃ m, 0 < m ∧ ((slots s supply).flatMap (withSlot s)).Perm
      (copiesOf m ((population supply).flatMap (withSeed s))) := by
  let m := width nonces (fiber s supply) / count supply
  have h : ((slots s supply).flatMap (withSlot s)).Perm
      (copiesOf m ((population supply).flatMap (withSeed s))) := by
    unfold slots mix population
    rw [List.flatMap_assoc,List.flatMap_assoc]
    exact collect _ _ _ (fun _ hb => padded ok supply hb)
  refine ⟨m,?_,h⟩
  have live : 0 < (slots s supply).length := by
    apply DependentMixture.positive
    · rw [nonces,ProverBytes.size]
      exact Nat.pow_pos (by decide)
    intro b hb
    apply SaltedBatch.Schedule.positive_flat
    · rw [seeds_length]; exact count_pos _
    intro _
    rw [List.length_map]
    exact (ok.uniform b hb).1
  have pos : 0 < ((slots s supply).flatMap (withSlot s)).length := by
    apply SaltedBatch.Schedule.positive_flat live
    intro _
    rw [withSlot,List.length_map]
    exact NativeWorld.live ..
  rw [h.length_eq,ProtectedCounts.length_copies] at pos
  exact Nat.pos_of_mul_pos_right pos

private def shared (s : Space P) (vs : List Slot) :=
  s.suites.map fun x => (vs.map Prod.fst, install P (hashes x) (vs.map layer))

private def given (s : Space P) (ys : List Seed) :=
  s.suites.map fun x => (ys,hashes x)

private theorem successive (xs : List A) (r : Nat) :
    times (r+1) xs = xs.flatMap fun a => (times r xs).map (a::·) := by
  rw [times,List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

-- First average the tail with the head fixed. Then average the head
-- with the exact tail seeds fixed. Only the order of sampling changes.
theorem prepend_projection {xs : List Slot} {ys : List Seed}
    (one : (xs.flatMap (withSlot s)).Perm (copiesOf m (ys.flatMap (withSeed s))))
    {us : List (List Slot)} {vs : List (List Seed)} {k : Nat}
    (full next : NativeFri.Suite → List Slot → NativeFri.Suite)
    (cons : ∀ h t ts, next h (t::ts) = install P (full h ts) [layer t])
    (ih : (us.flatMap fun ts => s.suites.map fun x =>
      (ts.map Prod.fst,full (hashes x) ts)).Perm
      (copiesOf k (vs.flatMap fun as => s.suites.map fun x => (as,hashes x)))) :
    ((xs.flatMap fun t => us.map (t::·)).flatMap fun ts =>
      s.suites.map fun x => (ts.map Prod.fst,next (hashes x) ts)).Perm
      (copiesOf (k*m) ((ys.flatMap fun a => vs.map (a::·)).flatMap fun as =>
        s.suites.map fun x => (as,hashes x))) := by
  let joint := fun v : Slot => fun as : List Seed =>
    s.suites.map fun x => (v.1::as,install P (hashes x) [layer v])
  let plain := fun a : Seed => fun as : List Seed => given s (a::as)
  rw [List.flatMap_assoc,List.flatMap_assoc]
  apply (collect xs _ (fun v => vs.flatMap (joint v)) (m:=k) ?_).trans
  · apply nested
    apply (commute xs vs joint).trans
    refine List.Perm.trans ?_ (repeat_same m (List.Perm.trans (commute ys vs plain).symm ?_))
    · apply collect
      intro as _
      have h := label one (fun a => (a.1::as,a.2))
      simpa only [joint,plain,given,withSlot,withSeed,List.map_flatMap,List.map_map,
        Function.comp_def] using h
    · simp only [List.flatMap_map,plain]
      exact .refl _
  · intro v _
    have h := label ih (fun a => (v.1::a.1,install P a.2 [layer v]))
    simpa only [joint,cons,given,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,List.map_cons] using h

private theorem many {xs : List Slot} {ys : List Seed}
    (one : (xs.flatMap (withSlot s)).Perm (copiesOf m (ys.flatMap (withSeed s))))
    (r : Nat) :
    ((times r xs).flatMap (shared s)).Perm (copiesOf (m^r) ((times r ys).flatMap (given s))) := by
  induction r with
  | zero =>
    simp [times,BatchHybrid.product,shared,given,install,copiesOf]
  | succ r ih =>
    rw [successive,successive,Nat.pow_succ]
    exact prepend_projection one (fun h ts => install P h (ts.map layer))
      (fun h ts => install P h (ts.map layer)) (fun _ _ _ => rfl) ih

theorem projection (ok : Allocated c s extra blocks) (supply : Supply P) (r : Nat) :
    ∃ m, 0 < m ∧ (s.suites.flatMap fun x =>
      (times r (slots s supply)).map fun vs =>
        (vs.map Prod.fst,install P (hashes x) (vs.map layer))).Perm
      (copiesOf m (s.suites.flatMap fun x =>
        (times r (population supply)).map fun ys => (ys,hashes x))) := by
  obtain ⟨m,pos,one⟩ := coordinate ok supply
  refine ⟨m^r,Nat.pow_pos pos,?_⟩
  apply (MaskedView.swap s.suites (times r (slots s supply))
    (fun x vs => (vs.map Prod.fst,install P (hashes x) (vs.map layer)))).trans
  apply (many one r).trans
  exact repeat_same _ (MaskedView.swap (times r (population supply)) s.suites
    (fun ys x => (ys,hashes x)))

#print axioms at_nonce
#print axioms prepend_projection
#print axioms projection
end
end No.GoldWriterBatch

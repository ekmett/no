import GoldWriterLaw
import BatchHybrid

/- A finite product of one suite and one random byte tape. Swapping
   block zero with typed leaf replies preserves the full suite law.
   The typed table size may depend on the nonce. -/
namespace No.GoldWriterPool
open Encoding (Bytes)
open SingleRelease (Source Space Index nonces Allocated)
open NativeFri (Suite)
open ProtectedCausal (base)
open DependentMixture (mix pad width)
open ProverBytes.Draw (copiesOf)
open LateMask (Close)
open GoldWriterScan (weighted flat)
open GoldView.Script (groups)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {A I Y Z : Type} {N M e : Nat}

theorem average (is : List I) (f g : I → List A)
    (left : ∀ i ∈ is, (f i).length = N) (right : ∀ i ∈ is, (g i).length = M)
    (step : ∀ i ∈ is, Close 1 e (f i) (g i)) :
    Close 1 e (is.flatMap f) (is.flatMap g) := by
  intro event
  rw [List.length_flatMap,List.length_flatMap,List.map_congr_left (g:=fun _ => N) left,
    List.map_congr_left (g:=fun _ => M) right,List.map_const',List.map_const',
    List.sum_replicate_nat,List.sum_replicate_nat,flat,flat,Nat.one_mul]
  have bound := weighted (xs:=is) (s:=LateMask.B) (T:=M) (D:=N) (e:=e)
    (g:=fun i => Distance.count (f i) event) (f:=fun i => Distance.count (g i) event)
    (by
      intro i hit
      have law := step i hit event
      rw [left i hit,right i hit,Nat.one_mul] at law
      grind)
  have h := Nat.mul_le_mul_left is.length bound
  grind

theorem commute (xs : List Y) (ys : List Z) (run : Y → Z → List A) :
    (xs.flatMap fun x => ys.flatMap (run x)).Perm
      (ys.flatMap fun y => xs.flatMap fun x => run x y) := by
  simpa only [List.flatMap_def,List.flatten_flatten,List.map_map,Function.comp_def] using
    (MaskedView.swap xs ys run).flatten

variable (s : Space P) (run : Bytes → Suite → List A)

def tables (b : Bytes) := SaltedOracle.population (base P) (s.keys b)

def issue (i : Index) := (tables s i.2).flatMap fun t =>
  run i.2 ((s.manifest i.2).installed (i.1,t))

def plain (i : Index) := run i.2 (NativeWorld.hashes i.1)
def repeated (i : Index) := copiesOf (tables s i.2).length (plain run i)

theorem switch (ok : SingleRelease.UniformSuite s) {b : Bytes} (mem : b ∈ nonces) :
    (s.suites.flatMap fun x => issue s run (x,b)).Perm
      (s.suites.flatMap fun x => repeated s run (x,b)) := by
  have h := ProtectedCounts.lift_copies (run b) (ok b mem).2
  simp only [ProtectedXof.Manifest.pool,List.map_flatMap,List.map_map,List.flatMap_map,
    List.flatMap_assoc,Function.comp_def] at h
  apply h.trans
  have swap := commute (List.range (tables s b).length) s.suites
    (fun _ x => run b (NativeWorld.hashes x))
  simpa only [List.flatMap_def,List.map_const',List.length_range,copiesOf,tables,repeated,plain,
    SingleRelease.Space.suites] using swap

private theorem packed (xs : List Y) (f : Y → List A) (len : ∀ i, (f i).length = N) (n : Nat) :
    (xs.flatMap fun x => pad n (f x)).Perm (copiesOf (n/N) (xs.flatMap f)) := by
  have law := commute xs (List.range (n/N)) (fun x _ => f x)
  simpa only [List.flatMap_def,List.map_const',List.length_range,copiesOf,pad,len] using law

private theorem width_eq (f g : Y → List A) (same : ∀ i, (f i).length = (g i).length)
    (is : List Y) : width is f = width is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change Nat.lcm (f i).length (width is f) = Nat.lcm (g i).length (width is g)
    rw [same,ih]

private theorem copies {xs ys : List A} (n : Nat) (same : xs.Perm ys) :
    (copiesOf n xs).Perm (copiesOf n ys) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [copiesOf,copiesOf,List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact same.append ih

theorem pooled (ok : SingleRelease.UniformSuite s) (len : ∀ b h, (run b h).length = N) :
    (mix s.indices (issue s run)).Perm (mix s.indices (repeated s run)) := by
  have left (i : Index) : (issue s run i).length = (tables s i.2).length * N := by
    simp only [issue,List.length_flatMap,len,
      List.map_const',List.sum_replicate_nat]
  have right (i : Index) : (repeated s run i).length = (tables s i.2).length * N := by
    rw [repeated,ProtectedCounts.length_copies,plain,len]
  have equal := width_eq (issue s run) (repeated s run)
    (fun i => (left i).trans (right i).symm) s.indices
  rw [mix,mix,equal]
  let n := width s.indices (repeated s run)
  simp only [SingleRelease.Space.indices,List.flatMap_assoc,List.flatMap_map]
  apply (commute s.suites nonces (fun x b => pad n (issue s run (x,b)))).trans
  apply List.Perm.trans _ (commute s.suites nonces (fun x b => pad n (repeated s run (x,b)))).symm
  apply groups
  intro b mem
  apply (packed (N:=(tables s b).length*N) s.suites _ (fun x => left (x,b)) n).trans
  apply List.Perm.trans _ (packed (N:=(tables s b).length*N) s.suites _ (fun x => right (x,b)) n).symm
  let count := n / ((tables s b).length * N)
  exact copies count (switch s run ok mem)

theorem ordinary (ok : SingleRelease.UniformSuite s) (len : ∀ b h, (run b h).length = N)
    (pos : 0 < N) :
    Close 1 0 (s.indices.flatMap (plain run)) (mix s.indices (issue s run)) := by
  apply FrameView.permute _ (pooled s run ok len).symm
  apply ProtectedCounts.uniform_mix _ _ _ _ (fun i _ => len i.2 _)
  · intro i hit
    have start : Close 1 0 (plain run i) (plain run i) := fun _ => Nat.le_add_right ..
    have live : 0 < (tables s i.2).length := (ok i.2 (s.nonce i hit)).1
    exact (ProtectedCounts.close_copies start live (.refl _)).symm
  · intro i hit
    rw [repeated,ProtectedCounts.length_copies,plain,len]
    exact ⟨pos,Nat.mul_pos (ok i.2 (s.nonce i hit)).1 pos⟩

#print axioms average
#print axioms switch
#print axioms pooled
#print axioms ordinary
end
end No.GoldWriterPool

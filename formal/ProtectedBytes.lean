import ProverBytes
import ProtectedTape
import GoldLateCoins
import ProtectedSamples

/- One padded proof under independent ideal byte sources. The prefix
   lengths are public. None of the equalities conditions on successful
   field selection, an eligible point or a completed proof. -/
namespace No.ProtectedBytes
open Encoding ProverBytes Sampling ProtectedPrefix
open NativeProjection (Selection)
open Goldilocks (F)
open GoldCubic (E)
open SaltedBatch (Schedule Word)
open ProverBytes.Draw (product copiesOf)
noncomputable section
set_option exponentiation.threshold 520

def encode (w : Nat) (xs : List (Fin (256^w))) :=
  xs.flatMap fun x => little w x.val

private theorem chunk (w : Nat) :
    ((List.finRange (256^w)).map (fun x => little w x.val)).Perm (tape w) := by
  have eq : (List.finRange (256^w)).map Fin.val = List.range (256^w) := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  have h := ((words w).symm.map (little w))
  rw [← eq,List.map_map,List.map_map] at h
  refine h.trans (List.Perm.of_eq ?_)
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro b mem
  have len := LateMask.draw_length mem
  have hit := little_decode b
  rw [len] at hit
  exact hit

theorem encoded (w n : Nat) :
    ((draws (List.finRange (256^w)) n).map (encode w)).Perm (tape (w*n)) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact .refl _
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (w*n) w,tape,FrameView.split_draws alphabet w,draws,List.map_flatMap]
    apply List.Perm.trans _ ((chunk w).flatMap_right _)
    rw [List.flatMap_map]
    apply GoldView.Script.groups
    intro x _
    simpa only [List.map_map,Function.comp_def,encode,List.flatMap_cons] using
      ih.map (little w x.val ++ ·)

-- The three 64-byte keys come from the same handle as the fresh
-- 32-byte nonce. The field and row-salt sources are separate.
theorem keys_nonce :
    ((LateMask.raw 3).flatMap fun keys => (tape 32).map (encode 64 keys ++ ·)).Perm
      (tape (3*64+32)) := by
  rw [tape,FrameView.split_draws]
  have h := (encoded 64 3).flatMap_right (fun xs => (tape 32).map (xs ++ ·))
  rw [List.flatMap_map] at h
  exact h

def salts (s : Schedule) (bs : Bytes) : SaltedBatch.Salts :=
  fun a => Fin.ofNat (2^256) (decode ((bs.drop (32*s.sites.idxOf a)).take 32))

private theorem at_word (xs : List Word) (i : Nat) :
    Fin.ofNat (2^256) (decode (((encode 32 xs).drop (32*i)).take 32)) = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [encode,decode]
  | cons x xs ih =>
    have len := little_length 32 x.val
    rw [encode,List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,List.drop_zero,List.take_left' len]
      have lt : x.val < 256^32 := x.isLt
      rw [roundtrip lt]
      exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm,← List.drop_drop,List.drop_left' len]
      exact ih i

theorem salt_tape (s : Schedule) :
    ((tape (32*s.sites.length)).map (salts s)).Perm s.independent := by
  apply List.Perm.trans ((encoded 32 _).symm.map _)
  rw [List.map_map,Schedule.independent]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro xs _
  funext a
  exact at_word xs _

def trees (P : Record.Plan) := ProtectedBatch.schedule (height P) (ProtectedPrefix.gold P)
def saltBytes (P : Record.Plan) := 32*(trees P).sites.length
def earlyRows (P : Record.Plan) := 2^ProtectedPrefix.gold P
def firstCount (P : Record.Plan) := 8*(earlyRows P - ProtectedTape.body P)

theorem length (P : Record.Plan) (cap : rows P ≤ 2^15) :
    saltBytes P = 32*(4*earlyRows P + 4*rows P + 4*rows P + 4*earlyRows P + 4*earlyRows P) := by
  have pow := (LinkedComplete.dimensions _ cap).1
  have size : 2^height P = rows P := by
    unfold height rows
    rw [pow,← Nat.pow_succ',Nat.log2_two_pow]
  rw [saltBytes,trees,ProtectedBatch.salt_count,Nat.pow_add,Nat.pow_add,size]
  unfold earlyRows
  omega

variable {A : Type} {P : Record.Plan} {sel : Selection} {u : LinkedComplete.Field sel} {n : Nat}
  (a : ProtectedPrefix.Script P A n sel u)

abbrev G := ProverBytes.gold

def read {Y : Type} (P : Record.Plan) (m k tail : Nat) (f : List F → Y) :=
  ((tape (saltBytes P + (8*m+tail))).filterMap (G.read (saltBytes P) m k f)).map
    fun z => (salts (trees P) z.1,z.2)

private theorem parsed {Y : Type} {P : Record.Plan} {tail r : Nat} {ys : List Y}
    {raw : List (Bytes × Y × Bytes)}
    (order : raw.Perm (copiesOf r (product (saltBytes P) tail ys))) :
    (raw.map fun z => (salts (trees P) z.1,z.2)).Perm
      (copiesOf r ((trees P).independent.flatMap fun s => ys.flatMap fun y =>
        (tape tail).map fun t => (s,y,t))) := by
  apply List.Perm.trans (order.map fun z => (salts (trees P) z.1,z.2))
  have perm := (salt_tape (trees P)).flatMap_right
    (fun s => ys.flatMap fun y => (tape tail).map fun t => (s,y,t))
  rw [List.flatMap_map] at perm
  simp only [product,copiesOf,List.map_flatten,List.map_replicate,List.map_flatMap,
    List.map_map,Function.comp_def,saltBytes]
  clear order
  induction r with
  | zero => exact .nil
  | succ r ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact perm.append ih

-- No selected field, outside point or post-selection script is an
-- input here. The remaining bytes are independent of the entire prior.
theorem prior (P : Record.Plan) (m tail : Nat) :
    (read P m (firstCount P) tail id).Perm
      (copiesOf (G.ways m (firstCount P)) ((trees P).independent.flatMap fun s =>
        (LateMask.ideal Goldilocks.modulus (firstCount P)).flatMap fun bits =>
          (tape tail).map fun t => (s,bits,t))) :=
  parsed (G.uniform _ _ _ _ _ _ (List.Perm.of_eq (List.map_id _)))

theorem bits : ProtectedTape.bits a.c.p = firstCount P := by
  exact congrArg (fun k => 8*(2^k - ProtectedTape.body P)) (ProtectedDraws.Profile.depth a).symm

theorem prior_read (xs ys : List F) (len : xs.length = firstCount P)
    (j : Fin 8) (i : {i : Fin (ProtectedTape.n a.c.p) // ProtectedTape.body P ≤ i.val}) :
    (ProtectedTape.read a.c.p (xs++ys)).1 (.bit j) i =
      xs[8*(i.val.val-ProtectedTape.body P)+j.val]?.getD 0 := by
  have lt : 8*(i.val.val-ProtectedTape.body P)+j.val < xs.length := by
    rw [len,← bits a,ProtectedTape.bits]
    have := i.val.isLt
    have := i.property
    omega
  exact congrArg (fun x : Option F => x.getD 0) (List.getElem?_append_left lt)

def remaining (P : Record.Plan) :=
  let N := earlyRows P
  3*(N-231) + 24*(N-max (ProtectedTape.body P) 231) + (2*N)*3

theorem early_count :
    firstCount P + remaining P = ProtectedTape.count a.c.p := by
  have eq : earlyRows P = ProtectedTape.n a.c.p :=
    congrArg (2^·) (ProtectedDraws.Profile.depth a)
  rw [ProtectedTape.count_eq,remaining,firstCount,eq]
  omega

-- The first stop precedes the first commitment. The remaining words
-- are read after the native prover finishes on its independent handle.
theorem full (m r tail : Nat) :
    let p := a.c.p
    let rand := ProtectedRandom.draws p
    let scan := G.paused m (firstCount P) r (remaining P)
    let out := (tape (saltBytes P + (8*(m+r)+tail))).filterMap
      (Draw.capture (saltBytes P) scan (ProtectedTape.read p))
    (out.map fun z => (salts (trees P) z.1,z.2)).Perm
      (copiesOf (G.ways m (firstCount P) * G.ways r (remaining P))
        ((trees P).independent.flatMap fun s =>
          (rand.coins.flatMap fun c => rand.masks.map (c,·)).flatMap fun y =>
            (tape tail).map fun t => (s,y,t))) := by
  apply parsed
  apply G.two_stops
  rw [early_count a]
  exact ProtectedTape.uniform _

def native (sel : Selection) := ProverBytes.late sel.field
  (Nat.le_of_lt (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1)

theorem late_count :
    GoldLateCoins.count a.c.p = 2*rows P + 3*GoldRequest.spares P := by
  have sz := ProtectedDraws.Profile.sizes P sel
  have eq : rows P = GoldRequest.active P + GoldRequest.spares P := by
    have := (GoldRequest.spares_spec P).1
    unfold GoldRequest.spares rows at *
    omega
  rw [GoldLateCoins.count,a.late,sz.2]
  change 2*NativeProjection.size ((layout P).used sel) + _ = _
  rw [sz.1,eq,(GoldRequest.spares_spec P).2]

-- This handle is opened only after the field has been selected.
-- Its table is uniform for each selected field separately.
theorem native_draws (m tail : Nat) :
    let p := a.c.p
    let k := GoldLateCoins.count p
    ((tape (32*m+tail)).filterMap ((native sel).read 0 m k (GoldLateCoins.decode p))).Perm
      (copiesOf ((native sel).ways m k)
        (product 0 tail (p.draws.flatMap fun d => p.vectors.map fun M => (d,M)))) := by
  have hit := (native sel).uniform 0 m (GoldLateCoins.count a.c.p) tail
    (GoldLateCoins.decode a.c.p) _ (GoldLateCoins.perm a.c.p)
  rw [Nat.zero_add] at hit
  exact hit

#print axioms encoded
#print axioms keys_nonce
#print axioms salt_tape
#print axioms length
#print axioms prior
#print axioms prior_read
#print axioms early_count
#print axioms full
#print axioms late_count
#print axioms native_draws
end
end No.ProtectedBytes

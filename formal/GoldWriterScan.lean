import GoldPaddedTape

/- Continuation law for a finite byte tape. The bound holds at every
   sufficient residual length. It counts the full population, including
   exhaustion. No failed draw is replaced and no length is disclosed. -/
namespace No.GoldWriterScan
open Encoding (Bytes decode)
open Distance (count total)
open ProverBytes (Draw tape)
open Sampling (draws)
open LateMask (B)
open GoldPaddedTape (scan)
noncomputable section
set_option exponentiation.threshold 520

variable {A X : Type} {q : Nat}

theorem flat (xs : List A) (f : A → List X) (p : X → Prop) :
    count (xs.flatMap f) p = total xs (fun a => count (f a) p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,Proximity.count_append,ih,total]

theorem total_flat (xs : List A) (f : A → List X) (g : X → Nat) :
    total (xs.flatMap f) g = total xs (fun a => total (f a) g) := by
  have add (u v : List X) : total (u ++ v) g = total u g + total v g := by
    induction u with
    | nil => simp [total]
    | cons x u ih => rw [List.cons_append,total,ih,total,Nat.add_assoc]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,add,ih,total]

theorem total_map (xs : List A) (f : A → X) (g : X → Nat) :
    total (xs.map f) g = total xs (fun a => g (f a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,ih,total]

theorem total_sum (xs : List A) (f : A → Nat) :
    total xs f = ProverBytes.sum xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [ProverBytes.sum,total,List.map_cons,List.sum_cons] at *
    exact congrArg _ ih

theorem total_mono {xs : List A} {f g : A → Nat} (h : ∀ a ∈ xs, f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    exact Nat.add_le_add head (ih tail)

theorem weighted {xs : List A} {s T e D : Nat} {g f : A → Nat}
    (step : ∀ a ∈ xs, s * g a * T ≤ s * D * f a + e * D * T) :
    s * total xs g * T ≤ s * D * total xs f + e * (xs.length * D) * T := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp step
    have both := Nat.add_le_add head (ih tail)
    rw [total,total,List.length_cons]
    grind

def Law (n e target den : Nat) (p : Bytes → Prop) :=
  ∀ m, n ≤ m → B * target * (tape m).length ≤
    B * den * count (tape m) p + e * den * (tape m).length

def Pass (d : Draw q) (k : Nat) (p : List (Fin q) → Bytes → Prop) (bs : Bytes) :=
  ∃ xs rest, scan d k bs = some (xs,rest) ∧ p xs rest

private theorem first (d : Draw q) (pos : 0 < d.width) (k : Nat)
    (p : List (Fin q) → Bytes → Prop) (m : Nat) :
    let accept := total (List.finRange q) fun i =>
      count (tape m) (Pass d k (fun xs => p (i::xs)))
    let reject := count (tape m) (Pass d (k+1) p)
    d.copies * (accept + (d.span-q)*reject) ≤
      count (tape (d.width + m)) (Pass d (k+1) p) := by
  intro accept reject
  let test := fun x => match x with
    | none => Pass d (k+1) p
    | some i => Pass d k (fun xs => p (i::xs))
  have eq := d.letter (fun x => count (tape m) (test x))
  rw [← total_sum,← total_sum] at eq
  apply Nat.le_trans (Nat.le_of_eq eq.symm)
  rw [tape,FrameView.split_draws,flat]
  apply total_mono
  intro a mem
  have len := LateMask.draw_length mem
  rw [Proximity.count_map]
  apply Distance.mono
  intro b _ good
  have room : d.width ≤ (a ++ b).length := by rw [List.length_append,len]; omega
  cases hit : d.sample (decode a) with
  | none =>
    rw [hit] at good
    obtain ⟨xs,rest,seen,yes⟩ := good
    obtain ⟨n,h⟩ := (GoldPaddedTape.scan_iff pos).mp seen
    refine ⟨xs,rest,(GoldPaddedTape.scan_iff pos).mpr ⟨n+1,?_⟩,yes⟩
    rw [Draw.stop,if_pos room]
    simp only [List.take_left' len,List.drop_left' len,hit,h]
  | some i =>
    rw [hit] at good
    obtain ⟨xs,rest,seen,yes⟩ := good
    obtain ⟨n,h⟩ := (GoldPaddedTape.scan_iff pos).mp seen
    refine ⟨i::xs,rest,(GoldPaddedTape.scan_iff pos).mpr ⟨n+1,?_⟩,yes⟩
    rw [Draw.stop,if_pos room]
    simp only [List.take_left' len,List.drop_left' len,hit,h,Option.map_some]

-- If at least half the words are accepted, 2^required times
-- (3/4)^attempts bounds the residual shortage probability.
private theorem combine {q r S E V X T D F R c J : Nat}
    (half : r ≤ q)
    (accepted : S*X*T ≤ S*D*F + (E+V)*(q*D)*T)
    (rejected : S*X*T ≤ S*(q*D)*R + (E+2*V)*(q*D)*T)
    (lower : c*(F+r*R) ≤ J) :
    4*S*X*((q+r)*c*T) ≤ 4*S*(q*D)*J + (4*E+6*V)*(q*D)*((q+r)*c*T) := by
  have adjust : 4*(q*(E+V) + r*(E+2*V)) ≤ (4*E+6*V)*(q+r) := by
    have h := Nat.mul_le_mul_right V half
    grind
  have step := Nat.add_le_add (Nat.mul_le_mul_left (4*c*q) accepted)
    (Nat.mul_le_mul_left (4*c*r) rejected)
  have pay := Nat.add_le_add (Nat.mul_le_mul_left (4*S*(q*D)) lower)
    (Nat.mul_le_mul_right (c*(q*D)*T) adjust)
  calc
    _ = _ := by exact Eq.symm (show 4*c*q*(S*X*T)+4*c*r*(S*X*T) = _ from by grind)
    _ ≤ _ := step
    _ = _ := by exact Eq.symm (show 4*S*(q*D)*(c*(F+r*R)) +
        4*(q*(E+V) + r*(E+2*V))*(c*(q*D)*T) = _ from by grind)
    _ ≤ _ := pay
    _ = _ := by grind

private def scale (m : Nat) := 4^m * B
private def loss (e m k : Nat) := 4^m * e + B * 2^k * 3^m

private theorem recurse (d : Draw q) (pos : 0 < d.width) (half : d.span ≤ q+q)
    (k n e D : Nat) (p : List (Fin q) → Bytes → Prop) (g : List (Fin q) → Nat)
    (continuation : ∀ xs ∈ draws (List.finRange q) k, g xs ≤ D ∧ Law n e (g xs) D (p xs))
    (j m : Nat) (room : d.width*j + n ≤ m) :
    scale j * total (draws (List.finRange q) k) g * (tape m).length ≤
      scale j * (q^k*D) * count (tape m) (Pass d k p) + loss e j k * (q^k*D) * (tape m).length := by
  induction j generalizing k m p g with
  | zero =>
    have h := Distance.sum_upper (fun a ha => (continuation a ha).1)
    rw [Sampling.total,List.length_finRange] at h
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by
      simp only [scale,loss,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (Nat.le_add_left ..)) h)
  | succ j ih =>
    cases k with
    | zero =>
      have pay := (continuation [] List.mem_cons_self).2 m (by omega)
      have inc : count (tape m) (p []) ≤ count (tape m) (Pass d 0 p) := by
        apply Distance.mono
        intro b _ hb
        exact ⟨[],b,(GoldPaddedTape.scan_iff pos).mpr ⟨0,rfl⟩,hb⟩
      have h := Nat.le_trans pay (Nat.add_le_add_right (Nat.mul_le_mul_left _ inc) _)
      have more : 4^(j+1)*e ≤ loss e (j+1) 0 := Nat.le_add_right ..
      simp only [draws,total,Nat.add_zero,Nat.pow_zero,Nat.one_mul,scale]
      have a := Nat.mul_le_mul_left (4^(j+1)) h
      have b := Nat.mul_le_mul_right (D*(tape m).length) more
      grind
    | succ k =>
      rw [Nat.mul_succ] at room
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show d.width ≤ m by omega)
      have fits : d.width*j+n ≤ m := by omega
      let G := fun i => total (draws (List.finRange q) k) (fun xs => g (i::xs))
      let F := fun i => count (tape m) (Pass d k (fun xs => p (i::xs)))
      have accept : scale j * total (List.finRange q) G * (tape m).length ≤
          scale j * (q^k*D) * total (List.finRange q) F +
          loss e j k * ((List.finRange q).length * (q^k*D)) * (tape m).length := by
        apply weighted
        intro i h
        exact ih k _ _ (fun xs mem => continuation _ (List.mem_flatMap.mpr
          ⟨i,h,List.mem_map.mpr ⟨xs,mem,rfl⟩⟩)) m fits
      rw [List.length_finRange] at accept
      have reject := ih (k+1) p g continuation m fits
      have expand : total (draws (List.finRange q) (k+1)) g = total (List.finRange q) G := by
        simp only [draws,total_flat,total_map,G]
      have size : q^(k+1)*D = q*(q^k*D) := by rw [Nat.pow_succ']; ac_rfl
      have loss1 : loss e j (k+1) = 4^j*e + 2*(B*2^k*3^j) := by
        unfold loss; rw [Nat.pow_succ]; congr 1; ac_rfl
      have loss2 : loss e (j+1) (k+1) = 4*(4^j*e) + 6*(B*2^k*3^j) := by
        unfold loss; rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]; grind
      have next : scale (j+1) = 4*scale j := by rw [scale,scale,Nat.pow_succ']; ac_rfl
      rw [size,loss1,expand] at reject
      rw [size,loss2,next,expand]
      have span : q+(d.span-q) = d.span := Nat.add_sub_of_le d.fit
      have length : (tape (d.width+m)).length = (q+(d.span-q))*d.copies*(tape m).length := by
        rw [ProverBytes.size,ProverBytes.size,Nat.pow_add,d.full,span]
      rw [length]
      exact combine (by omega) accept reject (first d pos k p m)

def words (k L : Nat) := 3*(k+L)
def overhead (L : Nat) := 2^(512-L)

private theorem payoff (e k L : Nat) (range : L ≤ 512) :
    loss e (words k L) k ≤ 4^(words k L)*(e+overhead L) := by
  have bound := Nat.pow_le_pow_left (show 2*3^3 ≤ 4^3 by decide) (k+L)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.pow_add] at bound
  rw [loss,Nat.mul_add]
  apply Nat.add_le_add_left
  have low := Nat.mul_le_mul_right (overhead L) bound
  apply Nat.le_trans _ low
  have eq : B = 2^L * overhead L := by
    rw [B,overhead,← Nat.pow_add,Nat.add_sub_of_le range]
  rw [eq,words]
  exact Nat.le_of_eq (by ac_rfl)

theorem through (d : Draw q) (pos : 0 < d.width) (half : d.span ≤ q+q)
    {L : Nat} (range : L ≤ 512) (k n e D : Nat)
    (p : List (Fin q) → Bytes → Prop) (g : List (Fin q) → Nat)
    (continuation : ∀ xs ∈ draws (List.finRange q) k, g xs ≤ D ∧ Law n e (g xs) D (p xs))
    {goal : Bytes → Prop} (step : ∀ bs xs rest, scan d k bs = some (xs,rest) → p xs rest → goal bs) :
    Law (d.width*words k L+n) (e+overhead L)
      (total (draws (List.finRange q) k) g) ((draws (List.finRange q) k).length * D) goal := by
  rw [Sampling.total,List.length_finRange]
  intro m room
  have safe : count (tape m) (Pass d k p) ≤ count (tape m) goal := by
    apply Distance.mono
    rintro bs _ ⟨xs,rest,h,v⟩
    exact step bs xs rest h v
  have result := recurse d pos half k n e D p g continuation _ m room
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 4) (n:=words k L))
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  apply Nat.le_trans result
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · simp only [scale,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ safe
  · simp only [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (payoff e k L range)))

#print axioms through
end
end No.GoldWriterScan

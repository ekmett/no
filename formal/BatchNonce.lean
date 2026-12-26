import SingleRelease

/- Sample a nonce at each attempt, including attempts that will return
   no proof. The exceptional mass is counted on the full ordered product,
   without filtering prior addresses, duplicate nonces, or refusals. -/
namespace No.BatchNonce
open Encoding NativeCalls
open SingleRelease (nonces)
open ProtectedNonce (Safe)
open Distance (count)
open Classical
noncomputable section

def draws (r : Nat) := Sampling.draws nonces r

variable {r : Nat} {bs : List Bytes}

theorem draws_length (mem : bs ∈ draws r) : bs.length = r :=
  LateMask.draw_length mem

theorem inside (mem : bs ∈ draws r) : bs ⊆ nonces := by
  induction r generalizing bs with
  | zero =>
    have same : bs = [] := List.mem_singleton.mp mem
    simp [same]
  | succ r ih =>
    obtain ⟨b,inb,rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨ys,iny,rfl⟩ := List.mem_map.mp rest
    exact List.cons_subset.mpr ⟨inb,ih iny⟩

theorem positive (r : Nat) : 0 < (draws r).length := by
  rw [draws,Sampling.total,nonces,ProverBytes.size]
  exact Nat.pow_pos (Nat.pow_pos (by decide))

def Good (es : List Entry) (old bs : List Bytes) :=
  bs.Nodup ∧ ∀ b ∈ bs, Safe b es old

private theorem cons {es : List Entry} {old : List Bytes} {b : Bytes}
    (safe : Safe b es old) (tail : Good es (b::old) bs) : Good es old (b::bs) := by
  have free : b ∉ bs := fun mem => (tail.2 b mem).unused List.mem_cons_self
  refine ⟨List.nodup_cons.mpr ⟨free,tail.1⟩,List.forall_mem_cons.mpr ⟨safe,?_⟩⟩
  intro x hx
  obtain ⟨size,unused⟩ := tail.2 x hx
  refine ⟨size,fun hit => unused ?_⟩
  exact List.mem_append.mpr ((List.mem_append.mp hit).imp_right (List.mem_cons_of_mem _))

-- A bad prefix pays for its entire continuation. On all other prefixes,
-- charge only the bad suffixes, with their original multiplicity.
private theorem extend {A B C : Type} {xs : List A} {ys : List B} {f : A → B → C}
    {S G D : Nat} {P : A → Prop} {bad : C → Prop}
    (head : S * count xs P ≤ G * xs.length)
    (tail : ∀ x ∈ xs, ¬P x → S * count ys (fun y => bad (f x y)) ≤ D * ys.length) :
    let all := xs.flatMap fun x => ys.map (f x)
    S * count all bad ≤ (G + D) * all.length := by
  let rows := fun us : List A => us.flatMap fun x => ys.map (f x)
  have aux (us : List A) (sub : us ⊆ xs) :
      S * count (rows us) bad ≤ S * count us P * ys.length + D * (rows us).length := by
    induction us with
    | nil => simp [rows,Distance.count,Distance.total]
    | cons a us ih =>
      obtain ⟨ha,hu⟩ := List.cons_subset.mp sub
      have part : S * count ys (fun y => bad (f a y)) ≤
          S * (if P a then 1 else 0) * ys.length + D * ys.length := by
        split
        · rw [Nat.mul_one]
          have upper : count ys (fun y => bad (f a y)) ≤ ys.length := by
            rw [← Distance.filter_count]
            exact List.length_filter_le ..
          exact Nat.le_trans (Nat.mul_le_mul_left _ upper) (Nat.le_add_right ..)
        · rw [Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
          exact tail a ha (by assumption)
      rw [show rows (a::us) = ys.map (f a) ++ rows us by rfl,
        Proximity.count_append,Proximity.count_map,Distance.cons,List.length_append,List.length_map,
        Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.mul_add]
      have := ih hu
      omega
  have len : (rows xs).length = xs.length * ys.length := by
    simp [rows,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  refine Nat.le_trans (aux xs (List.Subset.refl _)) ?_
  rw [Nat.add_mul]
  apply Nat.add_le_add_right
  rw [len,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ head

private theorem step (r g : Nat) :
    (r+1)*g + (r+1)*(r+1-1)/2 = g + (r*(g+1) + r*(r-1)/2) := by
  rw [Nat.add_sub_cancel,Nat.succ_mul,Nat.succ_mul,Nat.mul_succ,
    Nat.mul_sub_left_distrib,Nat.mul_one]
  have le : r ≤ r*r := by
    cases r with
    | zero => exact Nat.zero_le _
    | succ n => rw [Nat.mul_succ]; omega
  omega

theorem fixed (es : List Entry) (old : List Bytes) (r : Nat) :
    2^256 * count (draws r) (fun bs => ¬Good es old bs) ≤
      (r*(es.length+old.length) + r*(r-1)/2)*(draws r).length := by
  induction r generalizing old with
  | zero =>
    rw [Distance.count_zero (by
      intro bs mem
      have same : bs = [] := List.mem_singleton.mp mem
      simp [same,Good])]
    simp
  | succ r ih =>
    rw [step]
    have head := ProtectedNonce.coarse (fun _ mem => LateMask.draw_length mem)
      ProtectedNonce.uniform es old
    apply extend (xs:=nonces) (ys:=draws r) (f:=List.cons) head
    intro b _ hb
    have bound := ih (b::old)
    rw [List.length_cons,← Nat.add_assoc es.length] at bound
    apply Nat.le_trans _ bound
    apply Nat.mul_le_mul_left
    apply Distance.mono
    intro tail _ fail good
    exact fail (cons (Classical.byContradiction hb) good)

-- The history is allowed to depend on every outcome of the prior
-- experiment. Each attempted release contributes one nonce even if its
-- public draws later refuse, and each pair of attempts is charged once.
theorem budget {I : Type} {Q : Nat} (base : List I) (history : I → List Entry)
    (old : List Bytes) (r : Nat) (calls : ∀ i ∈ base, (history i).length ≤ Q) :
    let indices := base.flatMap fun i => (draws r).map (i,·)
    2^256 * count indices (fun z => ¬Good (history z.1) old z.2) ≤
      (r*(Q+old.length)+r*(r-1)/2)*indices.length := by
  intro indices
  rw [← Nat.zero_add (r*(Q+old.length)+r*(r-1)/2)]
  apply extend (xs:=base) (ys:=draws r) (f:=Prod.mk) (P:=fun _ => False)
  · rw [Distance.count_zero (by simp),Nat.mul_zero,Nat.zero_mul]
    exact Nat.le_refl _
  · intro i mem _
    apply Nat.le_trans (fixed (history i) old r)
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left r (Nat.add_le_add_right (calls i mem) _)) _)

#print axioms draws_length
#print axioms inside
#print axioms positive
#print axioms fixed
#print axioms budget
end
end No.BatchNonce

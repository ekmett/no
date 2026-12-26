import NativeWorld

/- A prospective one-commitment experiment. Integers are sampled before
   the field is selected. The comparison concerns deterministic functions
   of the reduced coins and selected field. It excludes disclosures
   of the original integers. There is no change to the verifier. -/
namespace No.LateMask
open Encoding PrimeField Sampling Distance
noncomputable section
set_option exponentiation.threshold 520

abbrev B : Nat := 2^512
abbrev Coin := Fin B

-- All lists below describe finite populations symbolically.
-- Exclude the two symbolic populations from code generation. Hoisting
-- their closed alphabets would enumerate them at module initialization.
noncomputable def raw (k : Nat) := draws (List.finRange B) k
def reduce (p : Modulus) (xs : List Coin) := xs.map (fun x => (encoding p).cast x.val)
def actual (p : Modulus) (k : Nat) := (raw k).map (reduce p)
def ideal (p : Modulus) (k : Nat) : List (List (Residue p)) := draws (List.finRange p.q) k

variable {A C : Type} {p : Modulus} {k : Nat}

private theorem draw_map (f : A → C) (xs : List A) (k : Nat) :
    (draws xs k).map (List.map f) = draws (xs.map f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [draws,List.map_flatMap,List.flatMap_map,← ih,List.map_map,Function.comp_def,
      List.map_cons]

private def alphabet (p : Modulus) (n : Nat) := (List.range n).map (encoding p).cast

private theorem project (p : Modulus) (n : Nat) :
    (List.finRange n).map (fun i => (encoding p).cast i.val) = alphabet p n := by
  apply List.ext_getElem (by simp [alphabet])
  intro i hi hj
  simp [alphabet]

private theorem real_eq (p : Modulus) (k : Nat) :
    actual p k = draws (alphabet p B) k := by
  unfold actual reduce raw
  rw [draw_map,project]

private theorem ideal_eq (p : Modulus) (k : Nat) :
    ideal p k = draws (alphabet p p.q) k := by
  have h : alphabet p p.q = (List.finRange p.q : List (Residue p)) := by
    rw [← project]
    exact (List.map_congr_left (fun i _ => cast_val p i)).trans (List.map_id _)
  rw [h]
  rfl

private theorem cycle (p : Modulus) (n : Nat) :
    alphabet p ((n+1)*p.q) = alphabet p (n*p.q) ++ alphabet p p.q := by
  rw [Nat.succ_mul,alphabet,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  apply ((encoding p).eq _ _).mpr
  rw [Nat.mul_comm n,Nat.mul_add_mod_self_left]

private theorem cycles (p : Modulus) (n : Nat) (f : Residue p → List A) (P : A → Prop) :
    count ((alphabet p (n*p.q)).flatMap f) P = n * count ((alphabet p p.q).flatMap f) P := by
  induction n with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; rfl
  | succ n ih =>
    rw [cycle,List.flatMap_append,Proximity.count_append,ih,Nat.succ_mul]

private theorem lift_count (xs : List A) (us vs : List (List A)) (n : Nat)
    (scale : ∀ P, count us P = n * count vs P) (P : List A → Prop) :
    count (xs.flatMap fun x => us.map (x :: ·)) P =
      n * count (xs.flatMap fun x => vs.map (x :: ·)) P := by
  induction xs with
  | nil => exact (Nat.mul_zero n).symm
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,Proximity.count_append,Proximity.count_append,
      Proximity.count_map,Proximity.count_map,scale,ih,Nat.mul_add]

-- On the largest whole number of cycles, all vectors have exactly
-- the same number of representatives, with joint multiplicities.
private theorem complete (p : Modulus) (n k : Nat) (P : List (Residue p) → Prop) :
    count (draws (alphabet p (n*p.q)) k) P = n^k * count (ideal p k) P := by
  rw [ideal_eq]
  induction k generalizing P with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; rfl
  | succ k ih =>
    rw [draws,draws,cycles,lift_count _ _ _ _ ih,Nat.pow_succ',Nat.mul_assoc]

private theorem subset {xs ys : List A} (sub : xs.Sublist ys) (k : Nat) :
    (draws xs k).Sublist (draws ys k) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [draws,draws]
    generalize draws xs k = us at *
    generalize draws ys k = vs at *
    induction sub with
    | slnil => exact .refl _
    | cons x _ rest => exact rest.trans (List.sublist_append_right _ _)
    | cons₂ x _ rest => exact (ih.map (x :: ·)).append rest

private theorem loss {b d q : Nat} (le : d ≤ b) (small : b-d ≤ q) (k : Nat) :
    b * (b^k-d^k) ≤ k*q*b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have fit := Nat.pow_le_pow_left le k
    have eq : b^(k+1)-d^(k+1) = (b^k-d^k)*b + (b-d)*d^k := by
      rw [Nat.pow_succ,Nat.pow_succ,Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b (d^k),
        Nat.mul_comm d (d^k)]
      have := Nat.mul_le_mul_right b fit
      have := Nat.mul_le_mul_left (d^k) le
      omega
    rw [eq,Nat.mul_add,← Nat.mul_assoc b _ b,Nat.succ_mul,Nat.add_mul,Nat.pow_succ,
      ← Nat.mul_assoc (k*q)]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ ih)
    rw [Nat.mul_comm b, Nat.mul_assoc]
    exact Nat.mul_le_mul small (Nat.mul_le_mul_right _ fit)

/-- There is a single exceptional subpopulation, independent of the
    observation. Removing it leaves exactly the scaled uniform counts. -/
theorem split (p : Modulus) (k : Nat) :
    ∃ extra : List (List (Residue p)),
      B*extra.length ≤ k*p.q*B^k ∧
      ∀ P, count (actual p k) P = (B/p.q)^k * count (ideal p k) P + count extra P := by
  let d := B/p.q*p.q
  have rem : B%p.q + d = B := by
    unfold d
    rw [Nat.mul_comm, Nat.mod_add_div]
  have le : d ≤ B := by omega
  have small : B-d ≤ p.q := by
    have pos : 0 < p.q := Nat.lt_trans (by decide) p.prime.1
    have := Nat.mod_lt B pos
    omega
  have part : (draws (alphabet p d) k).Sublist (actual p k) := by
    rw [real_eq]
    exact subset ((List.range_sublist.mpr le).map _) k
  obtain ⟨extra,perm⟩ := part.exists_perm_append
  have len := perm.length_eq
  simp only [real_eq,Sampling.total,alphabet,List.length_map,List.length_range,List.length_append] at len
  refine ⟨extra,?_,?_⟩
  · rw [show extra.length = B^k-d^k by omega]
    exact loss le small k
  intro P
  have eq : count (actual p k) P = count (draws (alphabet p d) k ++ extra) P := by
    rw [← Distance.filter_count,← Distance.filter_count]
    exact (perm.filter _).length_eq
  rw [eq,Proximity.count_append,complete]

-- A denominator-cleared event inequality. Complementary events
-- give the reverse direction with the same error budget.
def Close (k q : Nat) (left right : List A) :=
  ∀ P, B * (right.length * count left P) ≤ B * (left.length * count right P) +
    (k*q*left.length) * right.length

private theorem small_count (s : List A) (P : A → Prop) : count s P ≤ s.length := by
  have := Distance.complement s P
  omega

theorem bound (p : Modulus) (k : Nat) : Close k p.q (actual p k) (ideal p k) := by
  obtain ⟨extra,low,eq⟩ := split p k
  have all (s : List (List (Residue p))) : count s (fun _ => True) = s.length := by
    rw [← Distance.filter_count,List.filter_eq_self.mpr (by simp)]
  have len := eq (fun _ => True)
  rw [all,all,all] at len
  have size : (actual p k).length = B^k := by
    rw [real_eq,Sampling.total,alphabet,List.length_map,List.length_range]
  intro P
  rw [eq,Nat.mul_add,Nat.mul_add B]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.mul_comm (ideal p k).length,← Nat.mul_assoc,size]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _ (small_count extra P)) low)

theorem Close.symm {q : Nat} {xs ys : List A} (h : Close k q xs ys) : Close k q ys xs := by
  intro P
  have opp := h (fun x => ¬ P x)
  have flip (xs ys : List A) :
      B*(ys.length * count xs (fun x => ¬P x)) + B*(ys.length * count xs P) =
          B*(ys.length*xs.length) := by
    rw [← Nat.mul_add,← Nat.mul_add,Nat.add_comm (count xs _),Distance.complement]
  have l := flip xs ys
  have r := flip ys xs
  rw [Nat.mul_comm ys.length xs.length] at l
  rw [Nat.mul_right_comm (k*q)]
  omega

theorem Close.map {q : Nat} {xs ys : List A} (h : Close k q xs ys) (observe : A → C) :
    Close k q (xs.map observe) (ys.map observe) := by
  intro P
  rw [List.length_map,List.length_map,Proximity.count_map,Proximity.count_map]
  exact h _

-- Commit once to the preimage fixed by the prior vector. Include
-- every prospective counter in the ideal exposure, whether used or
-- not. Engine separation is explicit in the two Suite projections.
def expose (h : NativeFri.Suite) (input : Bytes) :=
  let pin := h.b3 input 32
  pin :: (List.range NativeProjection.limit).map fun i =>
    h.shake ("No/projection/254/v1".toUTF8.data.toList ++ (pin ++ little 4 i)) 32

def inspect (replies : List Bytes) (i : Nat) : Option (Nat × Nat) := do
  let bs ← replies[i+1]?
  guard (bs.length = 32)
  return (CandidateMask.key (decode (bs.take 16)),decode (bs.drop 16))

def choose (replies : List Bytes) :=
  NativeProjection.search (inspect replies) NativeProjection.limit 0

private theorem search_agrees {f g : Nat → Option (Nat × Nat)} {i n : Nat}
    (same : ∀ j, i ≤ j → j < i+n → f j = g j) :
    NativeProjection.search f n i = NativeProjection.search g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [NativeProjection.search,NativeProjection.search,same i (by omega) (by omega)]
    have tail := ih (i:=i+1) (fun j lo hi => same j (by omega) (by omega))
    rw [tail]

theorem select (h : NativeFri.Suite) (input : Bytes) :
    NativeProjection.select h (h.b3 input 32) = choose (expose h input) := by
  apply search_agrees
  intro i _ hi
  rw [Nat.zero_add] at hi
  simp only [inspect,expose,List.getElem?_cons_succ,List.getElem?_map,
    List.getElem?_range hi,Option.map_some]
  rfl

-- A fixed positive multiplicity allows tapes with additional unused
-- randomness. The entire exposure must have the product law of
-- independent 32-byte blocks for each possible prior preimage.
private noncomputable def packets (copies : Nat) :=
  let letters := List.finRange (2^256)
  (List.replicate copies (draws letters (NativeProjection.limit+1))).flatten

private def block (x : NativeWorld.Block) := little 32 x.val

def responses (copies : Nat) := (packets copies).map (List.map block)

abbrev Worlds := Bytes → List NativeFri.Suite
abbrev Input := List Coin → Bytes

structure Joint (k copies : Nat) (input : Input) (worlds : Worlds) : Prop where
  positive : 0 < copies
  fresh : ∀ xs ∈ raw k, ((worlds (input xs)).map (fun h => expose h (input xs))).Perm
    (responses copies)

-- This is the actual selector including its refusal branch. Nothing
-- is filtered out of the population on which independence is proved.
def outcomes (k : Nat) (input : Input) (worlds : Worlds) :=
  (raw k).flatMap fun xs =>
    (worlds (input xs)).map fun h => (xs,NativeProjection.select h (h.b3 (input xs) 32))

def selectors (copies : Nat) := (responses copies).map choose

variable {copies : Nat} {input : Input} {worlds : Worlds}

theorem factor (h : Joint k copies input worlds) :
    (outcomes k input worlds).Perm
      ((raw k).flatMap fun xs => (selectors copies).map (xs,·)) := by
  unfold outcomes
  have all := h.fresh
  generalize raw k = us at all ⊢
  induction us with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    apply List.Perm.append _ (ih (fun y hy => all y (List.mem_cons_of_mem _ hy)))
    have row := (all x List.mem_cons_self).map fun bs => (x,choose bs)
    simpa only [selectors,List.map_map,Function.comp_def,select] using row


theorem selector_size (copies : Nat) :
    (selectors copies).length = copies * (2^256)^(NativeProjection.limit+1) := by
  simp only [selectors,List.length_map,responses,packets,List.length_flatten,
    List.map_replicate,List.sum_replicate_nat,Sampling.total,List.length_finRange]

theorem raw_size (k : Nat) : (raw k).length = B^k := by
  rw [raw,Sampling.total,List.length_finRange]

theorem live (h : Joint k copies input worlds) : 0 < (outcomes k input worlds).length := by
  rw [(factor h).length_eq,List.length_flatMap]
  simp only [List.length_map,List.map_const',List.sum_replicate_nat,raw_size,selector_size]
  exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _))
    (Nat.mul_pos h.positive (Nat.pow_pos (Nat.two_pow_pos _)))

open Classical in
def branch (k : Nat) (input : Input) (worlds : Worlds) (chosen : Option NativeProjection.Selection) :=
  ((outcomes k input worlds).filter fun pair => decide (pair.2 = chosen)).map Prod.fst

open Classical in
private theorem cartesian (xs : List A) (ys : List C) (chosen : C) (P : A → Prop) :
    count (((xs.flatMap fun x => ys.map (x,·)).filter fun pair =>
      decide (pair.2 = chosen)).map Prod.fst) P =
    count ys (· = chosen) * count xs P := by
  induction xs with
  | nil => exact (Nat.mul_zero _).symm
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.map_append,Proximity.count_append,
      ih,Distance.cons x,Nat.mul_add]
    congr 1
    rw [List.filter_map,List.map_map,Proximity.count_map]
    simp only [Function.comp_def]
    by_cases yes : P x
    · rw [if_pos yes,Nat.mul_one,← Distance.filter_count,← Distance.filter_count,
        List.filter_eq_self.mpr (by simp [yes])]
    · rw [if_neg yes,Nat.mul_zero,Distance.count_zero (by simp [yes])]

-- The count identity includes zero-mass choices. Setting chosen
-- to none covers the full candidate-exhaustion event.
theorem independent (h : Joint k copies input worlds)
    (chosen : Option NativeProjection.Selection) (P : List Coin → Prop) :
    count (branch k input worlds chosen) P =
      count (selectors copies) (· = chosen) * count (raw k) P := by
  classical
  rw [← cartesian]
  unfold branch
  rw [← Distance.filter_count,← Distance.filter_count]
  apply List.Perm.length_eq
  apply List.Perm.filter
  apply List.Perm.map
  refine ((factor h).filter (fun pair => decide (pair.snd = chosen))).trans ?_
  apply List.Perm.of_eq
  apply List.filter_congr
  intro x _
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem scale {q c : Nat} {xs ys zs : List A}
    (h : Close k q xs ys) (same : ∀ P, count zs P = c * count xs P) : Close k q zs ys := by
  have all (us : List A) : count us (fun _ => True) = us.length := by
    rw [← Distance.filter_count,List.filter_eq_self.mpr (by simp)]
  have len := same (fun _ => True)
  rw [all,all] at len
  intro P
  rw [same,len,Nat.mul_left_comm ys.length c,Nat.mul_left_comm B,
      Nat.mul_assoc c xs.length,Nat.mul_left_comm B c,
      Nat.mul_left_comm (k*q) c,Nat.mul_assoc c,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (h P)

/-- For one honest prior commitment, condition on a particular selected
    field, including its counter and witness. For each event after
    deterministic processing the two probabilities differ by at most
    k*q/B. The inequality uses counts and needs no division by the
    probability of the branch. Adaptive searches over commitments
    and adversarial fixation require separate arguments. -/
theorem selected (h : Joint k copies input worlds) (s : NativeProjection.Selection)
    (observe : List (Residue s.field) → A) :
    let real := ((branch k input worlds (some s)).map (reduce s.field)).map observe
    let reference := (ideal s.field k).map observe
    s.field.q < 2^254 ∧ Close k s.field.q real reference ∧ Close k s.field.q reference real := by
  have short : s.field.q < 2^254 := (PrimeCheck.range (PrimeCheck.test_iff.mp s.passed).1).2.1
  have close : Close k s.field.q ((branch k input worlds (some s)).map (reduce s.field))
      (ideal s.field k) := by
    apply scale (c:=count (selectors copies) (· = some s)) (bound s.field k)
    intro P
    rw [actual,Proximity.count_map,Proximity.count_map]
    exact independent h (some s) _
  exact ⟨short,close.map observe,close.symm.map observe⟩

-- Realize the raw hypothesis by a finite table for the one chosen
-- preimage. Only its commitment address and the corresponding counter
-- addresses are populated. Other addresses are outside this experiment.
private def tag := "No/projection/254/v1".toUTF8.data.toList

private def table (input : Bytes) (digest : NativeWorld.Block) (xs : List NativeWorld.Block) :
    NativeWorld.Tape
  | (.blake,m,0) => if input = m then digest else 0
  | (.shake,m,0) =>
    let i := decode (m.drop (tag.length+32))
    if m = tag ++ (block digest ++ little 4 i) then xs[i]?.getD 0 else 0
  | _ => 0

private def load (input : Bytes) : List NativeWorld.Block → NativeFri.Suite
  | [] => NativeWorld.hashes (fun _ => 0)
  | d::ds => NativeWorld.hashes (table input d ds)

private theorem lookup (input : Bytes) (d : NativeWorld.Block) (ds : List NativeWorld.Block)
    (i : Nat) (le : i < NativeProjection.limit) :
    (load input (d::ds)).shake (tag ++ (block d ++ little 4 i)) 32 =
      block (ds[i]?.getD 0) := by
  let addr := tag ++ (block d ++ little 4 i)
  have eq : decode (addr.drop (tag.length+32)) = i := by
    rw [show addr = (tag ++ block d) ++ little 4 i by simp [addr],
      show tag.length+32 = (tag ++ block d).length by simp [block,little_length],
      List.drop_left,roundtrip (by exact Nat.lt_trans le (by decide))]
  have read : table input d ds (.shake,addr,0) = ds[i]?.getD 0 := by
    rw [table]
    rw [eq,if_pos rfl]
  exact (NativeWorld.word (table input d ds) .shake addr 0).trans (congrArg block read)

private theorem replay (input : Bytes) (xs : List NativeWorld.Block)
    (len : xs.length = NativeProjection.limit+1) :
    expose (load input xs) input = xs.map block := by
  cases xs with
  | nil => contradiction
  | cons d ds =>
    have count := Nat.succ.inj len
    have pin : (load input (d::ds)).b3 input 32 = block d := by
      have read : table input d ds (.blake,input,0) = d := by simp [table]
      exact (NativeWorld.word (table input d ds) .blake input 0).trans (congrArg block read)
    rw [expose,pin,List.map_cons]
    apply congrArg (List.cons (block d))
    rw [← count]
    apply List.ext_getElem (by simp)
    intro i hi hj
    have small : i < NativeProjection.limit := by rw [← count]; simpa using hi
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    apply (lookup input d ds i small).trans
    rw [List.getElem?_eq_getElem (by omega : i < ds.length)]
    rfl

theorem draw_length {xs : List C} {n : Nat} {ys : List C} (hit : ys ∈ draws xs n) :
    ys.length = n := by
  induction n generalizing ys with
  | zero => simp [draws] at hit; rw [hit]; rfl
  | succ n ih =>
    obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,h,rfl⟩ := List.mem_map.mp mem
    rw [List.length_cons,ih h]

private theorem packet_length (letters : List C) (n copies : Nat) {ys : List C}
    (hit : ys ∈ (List.replicate copies (draws letters n)).flatten) : ys.length = n := by
  obtain ⟨ds,inside,mem⟩ := List.mem_flatten.mp hit
  rw [(List.mem_replicate.mp inside).2] at mem
  exact draw_length mem

def experiment (input : Bytes) := (packets 1).map (load input)

theorem realization (k : Nat) (input : Input) : Joint k 1 input experiment := by
  refine ⟨Nat.zero_lt_succ _,?_⟩
  intro xs _
  unfold experiment responses
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro ys mem
  exact replay _ _ (packet_length (List.finRange (2^256)) _ 1 mem)

#print axioms realization
#print axioms split
#print axioms bound
#print axioms factor
#print axioms live
#print axioms independent
#print axioms selected
end
end No.LateMask
